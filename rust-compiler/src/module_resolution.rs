//! Compilation-local source loading and import discovery. Parsed source is
//! cached by canonical path, never conflated with a checked compiled unit.
use crate::{
    name::FreshCounter,
    surface_ast::{ClassDecl, ImportAe, InstanceDecl, Program},
    surface_transform::{SurfaceError, parse_program},
};
use std::{
    collections::{BTreeSet, HashMap, HashSet, VecDeque},
    ffi::OsString,
    fs, io,
    path::{Component, Path, PathBuf},
    sync::Arc,
};

#[derive(Debug)]
pub enum ResolveError {
    Io {
        path: PathBuf,
        error: io::Error,
    },
    SymlinkLoop(PathBuf),
    UnavailablePackage,
    EscapesPackage(String),
    MissingModule {
        import: Box<ImportAe>,
        containers: Vec<PathBuf>,
    },
    Parse {
        path: PathBuf,
        source: String,
        error: SurfaceError,
    },
}
fn io_error(path: &Path, error: io::Error) -> ResolveError {
    ResolveError::Io {
        path: path.to_path_buf(),
        error,
    }
}
fn path_repr(path: &Path) -> String {
    let s = path.to_string_lossy();
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut repr = String::new();
    repr.push(quote);
    for c in s.chars() {
        match c {
            '\\' => repr.push_str("\\\\"),
            '\n' => repr.push_str("\\n"),
            '\r' => repr.push_str("\\r"),
            '\t' => repr.push_str("\\t"),
            c if c == quote => {
                repr.push('\\');
                repr.push(c);
            }
            c if crate::surface_parser::python_nonprintable(c) => {
                let v = c as u32;
                if v <= 0xff {
                    repr.push_str(&format!("\\x{v:02x}"));
                } else if v <= 0xffff {
                    repr.push_str(&format!("\\u{v:04x}"));
                } else {
                    repr.push_str(&format!("\\U{v:08x}"));
                }
            }
            _ => repr.push(c),
        }
    }
    repr.push(quote);
    format!(
        "{}({repr})",
        if cfg!(windows) {
            "WindowsPath"
        } else {
            "PosixPath"
        }
    )
}
impl std::fmt::Display for ResolveError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io { path, error } => write!(f, "{}: {error}", path.display()),
            Self::SymlinkLoop(path) => write!(f, "Symlink loop from {}", path.display()),
            Self::UnavailablePackage => f.write_str("packaged standard library is unavailable"),
            Self::EscapesPackage(module) => {
                write!(f, "stdlib import escapes the package: {module}")
            }
            Self::MissingModule { import, containers } => write!(
                f,
                "Could not find module '{}' (file: {}) in the following list of container folders: [{}]",
                import.module_path,
                module_file_path(&import.module_path),
                containers
                    .iter()
                    .map(|p| path_repr(p))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::Parse { error, .. } => error.fmt(f),
        }
    }
}
impl std::error::Error for ResolveError {}
type Result<T> = std::result::Result<T, ResolveError>;

#[derive(Clone, Debug)]
pub struct CompilationOptions {
    pub smt_timeout_ms: u64,
    pub cache_limit: usize,
    pub package_only_imports: bool,
    pub smt_rlimit: Option<u64>,
}
impl Default for CompilationOptions {
    fn default() -> Self {
        Self {
            smt_timeout_ms: 200,
            cache_limit: 1024,
            package_only_imports: false,
            smt_rlimit: None,
        }
    }
}
impl CompilationOptions {
    pub fn validate(&self) -> std::result::Result<(), &'static str> {
        if self.smt_timeout_ms == 0 || self.cache_limit == 0 {
            return Err("SMT timeout and cache limit must be positive");
        }
        if self.smt_rlimit == Some(0) {
            return Err("SMT resource limit must be positive");
        }
        Ok(())
    }
}
pub fn module_file_path(module: &str) -> String {
    format!("{}.ae", module.replace('.', "/"))
}
pub fn split_aeonpath(raw: &std::ffi::OsStr) -> Vec<PathBuf> {
    std::env::split_paths(raw)
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| lexical_path(&p))
        .collect()
}
fn absolute(cwd: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        cwd.join(path)
    }
}
/// pathlib Path construction collapses repeated separators and dot components
/// but does not collapse parent components (which may cross symlinks).
fn lexical_path(path: &Path) -> PathBuf {
    let result: PathBuf = path
        .components()
        .filter(|c| !matches!(c, Component::CurDir))
        .collect();
    if result.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        result
    }
}
/// Pick the first installed stdlib directory, as in get_package_libraries_dir.
pub fn package_libraries_dir(package: &Path) -> Option<PathBuf> {
    [
        package.join("libraries"),
        package.parent().unwrap_or(package).join("libraries"),
    ]
    .into_iter()
    .find(|p| p.is_dir())
}

#[derive(Clone)]
enum Part {
    Prefix(OsString),
    Root,
    Current,
    Parent,
    Normal(OsString),
    Unwind(PathBuf),
}
fn parts(path: &Path) -> VecDeque<Part> {
    path.components()
        .map(|c| match c {
            Component::Prefix(p) => Part::Prefix(p.as_os_str().to_owned()),
            Component::RootDir => Part::Root,
            Component::CurDir => Part::Current,
            Component::ParentDir => Part::Parent,
            Component::Normal(n) => Part::Normal(n.to_owned()),
        })
        .collect()
}
/// Path.resolve-compatible walking on the host filesystem: follow symlinks
/// before applying parent components and preserve unresolved missing suffixes.
/// Explicitly detect link cycles instead of recursing indefinitely.
pub fn canonical_source_path(cwd: &Path, path: &Path, strict: bool) -> Result<PathBuf> {
    let original = absolute(cwd, path);
    if strict {
        // std canonicalize includes strict missing-component and OS loop
        // checks; on Unix produces the same absolute resolved path.
        return fs::canonicalize(&original).map_err(|e| io_error(&original, e));
    }
    let mut pending = parts(&original);
    let mut out = PathBuf::new();
    let mut active = HashSet::new();
    while let Some(part) = pending.pop_front() {
        match part {
            Part::Prefix(p) => {
                out = PathBuf::from(p);
            }
            Part::Root => out.push(Path::new(std::path::MAIN_SEPARATOR_STR)),
            Part::Current => (),
            Part::Parent => {
                out.pop();
            }
            Part::Unwind(p) => {
                active.remove(&p);
            }
            Part::Normal(n) => {
                let candidate = out.join(n);
                match fs::symlink_metadata(&candidate) {
                    Ok(meta) if meta.file_type().is_symlink() => {
                        if !active.insert(candidate.clone()) {
                            return Err(ResolveError::SymlinkLoop(candidate));
                        }
                        let target =
                            fs::read_link(&candidate).map_err(|e| io_error(&candidate, e))?;
                        let mut target_parts = parts(&target);
                        target_parts.push_back(Part::Unwind(candidate));
                        if target.is_absolute() {
                            out.clear();
                        }
                        target_parts.append(&mut pending);
                        pending = target_parts;
                    }
                    Ok(_) => out = candidate,
                    Err(e)
                        if matches!(
                            e.kind(),
                            io::ErrorKind::NotFound
                                | io::ErrorKind::NotADirectory
                                | io::ErrorKind::PermissionDenied
                        ) =>
                    {
                        out = candidate
                    }
                    Err(e) => return Err(io_error(&candidate, e)),
                }
            }
        }
    }
    Ok(out)
}

#[derive(Debug)]
pub struct SourceSession {
    pub options: CompilationOptions,
    pub cwd: PathBuf,
    pub package_libraries: Option<PathBuf>,
    pub aeonpath: Vec<PathBuf>,
    pub source_overrides: HashMap<PathBuf, String>,
    pub source_paths: BTreeSet<PathBuf>,
    parsed: HashMap<PathBuf, Arc<Program>>,
    importing: HashSet<PathBuf>,
}
impl SourceSession {
    pub fn new(
        cwd: PathBuf,
        package_libraries: Option<PathBuf>,
        aeonpath: Vec<PathBuf>,
        options: CompilationOptions,
    ) -> Self {
        Self {
            cwd,
            package_libraries,
            aeonpath,
            options,
            source_overrides: HashMap::new(),
            source_paths: BTreeSet::new(),
            parsed: HashMap::new(),
            importing: HashSet::new(),
        }
    }
    pub fn clear_import_cache(&mut self) {
        self.parsed.clear();
        self.importing.clear();
    }
    pub fn parsed_paths(&self) -> impl Iterator<Item = &PathBuf> {
        self.parsed.keys()
    }
    pub fn search_containers(&self) -> Result<Vec<PathBuf>> {
        let package = self
            .package_libraries
            .as_ref()
            .filter(|p| absolute(&self.cwd, p).is_dir());
        if self.options.package_only_imports {
            let root = package.ok_or(ResolveError::UnavailablePackage)?;
            return Ok(vec![canonical_source_path(&self.cwd, root, true)?]);
        }
        let mut seen = HashSet::new();
        let mut containers = Vec::new();
        let cwd_libs = self.cwd.join("libraries");
        for p in std::iter::once(&self.cwd)
            .chain(std::iter::once(&cwd_libs))
            .chain(package)
            .chain(&self.aeonpath)
        {
            let path = lexical_path(p);
            if seen.insert(canonical_source_path(&self.cwd, &path, false)?) {
                containers.push(path);
            }
        }
        Ok(containers)
    }
    pub fn resolve_module_source(&mut self, module: &str) -> Result<Option<PathBuf>> {
        let rel = module_file_path(module);
        for container in self.search_containers()? {
            let candidate = absolute(&self.cwd, &container).join(&rel);
            let resolved = canonical_source_path(&self.cwd, &candidate, false)?;
            self.source_paths.insert(resolved.clone());
            if candidate.exists() || self.source_overrides.contains_key(&resolved) {
                if self.options.package_only_imports {
                    let strict = canonical_source_path(&self.cwd, &candidate, true)?;
                    let root = canonical_source_path(&self.cwd, &container, true)?;
                    if !strict.starts_with(root) {
                        return Err(ResolveError::EscapesPackage(module.into()));
                    }
                }
                return Ok(Some(resolved));
            }
        }
        Ok(None)
    }
    pub fn resolve_import_path(&mut self, imp: &ImportAe) -> Result<Option<PathBuf>> {
        self.resolve_module_source(&imp.module_path)
    }
    pub fn read_source(&mut self, filename: &Path) -> Result<String> {
        let path = canonical_source_path(&self.cwd, filename, false)?;
        self.source_paths.insert(path.clone());
        if let Some(source) = self.source_overrides.get(&path) {
            return Ok(source.clone());
        }
        // Python Path.read_text performs universal-newline translation.
        fs::read_to_string(&path)
            .map(|s| s.replace("\r\n", "\n").replace('\r', "\n"))
            .map_err(|e| io_error(&path, e))
    }
    pub fn resolve_import(
        &mut self,
        imp: &ImportAe,
        fresh: &mut FreshCounter,
    ) -> Result<Arc<Program>> {
        let Some(path) = self.resolve_import_path(imp)? else {
            return Err(ResolveError::MissingModule {
                import: Box::new(imp.clone()),
                containers: self.search_containers()?,
            });
        };
        if self.importing.contains(&path) {
            return Err(ResolveError::MissingModule {
                import: Box::new(imp.clone()),
                containers: vec![self.cwd.clone()],
            });
        }
        if let Some(p) = self.parsed.get(&path) {
            return Ok(p.clone());
        }
        self.importing.insert(path.clone());
        let result = (|| {
            let text = self.read_source(&path)?;
            let filename = path.to_str().ok_or_else(|| {
                io_error(
                    &path,
                    io::Error::new(io::ErrorKind::InvalidData, "non-UTF-8 source path"),
                )
            })?;
            parse_program(&text, filename, fresh)
                .map(Arc::new)
                .map_err(|error| ResolveError::Parse {
                    path: path.clone(),
                    source: text,
                    error,
                })
        })();
        self.importing.remove(&path);
        if let Ok(p) = &result {
            self.parsed.insert(path, p.clone());
        }
        result
    }
}
/// Source compile._file_imports excludes an open of a local datatype.
pub fn file_imports(p: &Program) -> Vec<&ImportAe> {
    let inductive_names: HashSet<_> = p.inductive_decls.iter().map(|d| d.name.pretty()).collect();
    p.imports
        .iter()
        .filter(|i| !(i.is_open && inductive_names.contains(i.module_path.as_str())))
        .collect()
}
/// The source link-order algorithm on a *supplied* dependency cache. A module
/// appearing in a cycle is visited once, and a missing cache entry is skipped.
/// This is ordering, not acceptance of cyclic or missing source imports.
pub fn dependency_order<'a>(
    roots: impl IntoIterator<Item = &'a str>,
    dependencies: &HashMap<String, Vec<String>>,
) -> Vec<String> {
    let mut pending: Vec<_> = roots.into_iter().map(|s| (s.to_owned(), false)).collect();
    pending.reverse();
    let mut seen = HashSet::new();
    let mut ordered = Vec::new();
    while let Some((module, exit)) = pending.pop() {
        if exit {
            ordered.push(module);
            continue;
        }
        if !seen.insert(module.clone()) {
            continue;
        }
        if let Some(subs) = dependencies.get(&module) {
            pending.push((module, true));
            pending.extend(subs.iter().rev().map(|s| (s.clone(), false)));
        }
    }
    ordered
}
/// Gather imported class metadata in source DFS order, skipping duplicate
/// module spellings and local datatype opens. This mirrors the metadata-only
/// source helper's skipped errors; it does not mark those imports successful.
pub fn collect_imported_typeclasses(
    p: &Program,
    session: &mut SourceSession,
    fresh: &mut FreshCounter,
) -> (Vec<ClassDecl>, Vec<InstanceDecl>) {
    let mut pending: Vec<ImportTask> = file_imports(p)
        .into_iter()
        .rev()
        .cloned()
        .map(ImportTask::Enter)
        .collect();
    let mut seen = HashSet::new();
    let mut classes = Vec::new();
    let mut instances = Vec::new();
    while let Some(task) = pending.pop() {
        match task {
            ImportTask::Enter(i) => {
                if !seen.insert(i.module_path.clone()) {
                    continue;
                }
                let Ok(p) = session.resolve_import(&i, fresh) else {
                    continue;
                };
                pending.push(ImportTask::Exit(p.clone()));
                pending.extend(
                    file_imports(&p)
                        .into_iter()
                        .rev()
                        .cloned()
                        .map(ImportTask::Enter),
                );
            }
            ImportTask::Exit(p) => {
                classes.extend(p.class_decls.iter().cloned());
                instances.extend(p.instance_decls.iter().cloned());
            }
        }
    }
    (classes, instances)
}
enum ImportTask {
    Enter(ImportAe),
    Exit(Arc<Program>),
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::default_location;
    struct Fixture(PathBuf);
    impl Fixture {
        fn new() -> Self {
            let path = std::env::temp_dir().join(format!(
                "aeon-module-test-{}-{}",
                std::process::id(),
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap()
                    .as_nanos()
            ));
            fs::create_dir(&path).unwrap();
            Self(path)
        }
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    fn imp(module: &str) -> ImportAe {
        ImportAe {
            module_path: module.into(),
            selected_names: vec![],
            is_open: false,
            alias: None,
            loc: default_location(),
        }
    }
    #[test]
    fn overlays_and_cache_identity_are_compilation_local() {
        let f = Fixture::new();
        let path = f.0.join("A.ae");
        fs::write(&path, "def a:Int:=1;\r\n").unwrap();
        let mut s = SourceSession::new(f.0.clone(), None, vec![], CompilationOptions::default());
        let mut fresh = FreshCounter::default();
        assert_eq!(s.read_source(&path).unwrap(), "def a:Int:=1;\n");
        let p = s.resolve_import(&imp("A"), &mut fresh).unwrap();
        s.source_overrides
            .insert(path.clone(), "def b:Int:=2;".into());
        assert!(Arc::ptr_eq(
            &p,
            &s.resolve_import(&imp("A"), &mut fresh).unwrap()
        ));
        s.clear_import_cache();
        assert_eq!(
            s.resolve_import(&imp("A"), &mut fresh).unwrap().definitions[0]
                .name
                .pretty(),
            "b"
        );
        let mut other =
            SourceSession::new(f.0.clone(), None, vec![], CompilationOptions::default());
        assert_eq!(
            other
                .resolve_import(&imp("A"), &mut fresh)
                .unwrap()
                .definitions[0]
                .name
                .pretty(),
            "a"
        );
        let missing = f.0.join("Virtual.ae");
        other
            .source_overrides
            .insert(missing.clone(), "def v:Int:=1;".into());
        assert_eq!(
            other.resolve_module_source("Virtual").unwrap(),
            Some(missing)
        );
    }
    #[cfg(unix)]
    #[test]
    fn symlink_parent_and_package_containment() {
        use std::os::unix::fs::symlink;
        let f = Fixture::new();
        fs::create_dir_all(f.0.join("package/sub")).unwrap();
        fs::write(f.0.join("Outside.ae"), "def outside:Int:=1;").unwrap();
        symlink("../Outside.ae", f.0.join("package/Escape.ae")).unwrap();
        symlink("package/sub", f.0.join("alias")).unwrap();
        assert_eq!(
            canonical_source_path(&f.0, Path::new("alias/../missing.ae"), false).unwrap(),
            f.0.join("package/missing.ae")
        );
        let mut s = SourceSession::new(
            f.0.clone(),
            Some(f.0.join("package")),
            vec![],
            CompilationOptions {
                package_only_imports: true,
                ..CompilationOptions::default()
            },
        );
        assert!(matches!(
            s.resolve_module_source("Escape"),
            Err(ResolveError::EscapesPackage(_))
        ));
        assert_eq!(s.resolve_module_source("Outside").unwrap(), None);
        symlink("loop2", f.0.join("loop1")).unwrap();
        symlink("loop1", f.0.join("loop2")).unwrap();
        assert!(matches!(
            canonical_source_path(&f.0, Path::new("loop1"), false),
            Err(ResolveError::SymlinkLoop(_))
        ));
    }
    #[test]
    fn shared_dependencies_precede_each_consumer() {
        let deps = HashMap::from([
            ("Consumer".into(), vec!["Shared".into()]),
            ("Shared".into(), vec![]),
            ("Other".into(), vec!["Shared".into()]),
        ]);
        assert_eq!(
            dependency_order(["Consumer", "Shared", "Other"], &deps),
            ["Shared", "Consumer", "Other"]
        );
        assert_eq!(
            dependency_order(["Other", "Consumer"], &deps),
            ["Shared", "Other", "Consumer"]
        );
    }
}
