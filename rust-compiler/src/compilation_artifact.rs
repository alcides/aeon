//! Opt-in persistent native compilation artifacts. Never deserialize Python
//! pickles or an untrusted project-side compiled object. Only authenticated
//! output of this exact compiler build revision, from explicitly selected private
//! local cache storage, can replace an ordinary library's
//! compiler stages. Main/theorem checking never trusts cached bodies.
#![cfg_attr(not(unix), allow(dead_code, unused_imports))]
use crate::{
    ast::{DecimalInt, Liquid, Term, Type},
    bindings::{Binder, BinderData, Scope, SharedName},
    compilation::{CompiledUnit, SourceIdentity},
    core_typing::TypingContext,
    decorators::Metadata,
    inductives::ConstructorRegistry,
    kind::Kind,
    module_interface::Exports,
    name::Name,
    name_resolution::{QualifiedScope, UnqualifiedScope},
    surface_ast::{ClassDecl, InductiveDecl, InstanceDecl, TypeDecl},
    typeclasses::Registry,
};
use serde::{Deserialize, Serialize};
use std::{io, path::Path};

const FORMAT_VERSION: u32 = 2;

/// These statistics are diagnostic only. A miss or inability to store a
/// cache file is never a successful proof, nor a compilation failure.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CacheStats {
    pub hits: usize,
    pub misses: usize,
    pub writes: usize,
}

/// Exact allocation interval start and compilation inputs. There is no
/// cross-session id remapping: a fresh-counter or registry mismatch is a miss.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ArtifactKey {
    pub source: SourceIdentity,
    pub module: String,
    pub fresh_before: DecimalInt,
    pub constructors_before: ConstructorRegistry,
    pub dependencies: Vec<DependencyInput>,
    pub main_hole: bool,
    pub timeout_ms: u32,
    pub session_smt_timeout_ms: u64,
    pub session_smt_rlimit: Option<u64>,
    pub session_cache_limit: usize,
}

/// Ordered actuality of the dependency dictionary produced by the source
/// compiler before importer elaboration. The digest includes the full
/// bound core, scope graph, exports, declarations, registries and identities.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct DependencyInput {
    pub module: String,
    pub source: SourceIdentity,
    pub unit_digest: String,
}
impl DependencyInput {
    pub(crate) fn from_unit(module: &str, unit: &CompiledUnit) -> Option<Self> {
        if module != unit.module_path || !UnitWire::eligible(unit) {
            return None;
        }
        let wire = UnitWire::capture(unit);
        // Use the same bounded canonical native encoding as on disk.
        // Object ordering is structural: source-order Vecs and BTreeMaps.
        let unit_digest = private_digest(&wire)?;
        Some(Self {
            module: module.into(),
            source: unit.source.clone(),
            unit_digest,
        })
    }
}
#[cfg(unix)]
fn private_digest(wire: &UnitWire) -> Option<String> {
    private::fingerprint(wire)
}
#[cfg(not(unix))]
fn private_digest(_: &UnitWire) -> Option<String> {
    None
}

// A wire context preserves shared mutable name cells and repeated binder
// handles as graphs, without serializing an Rc/RefCell or a proof/trust set.
// Immutable Name values retain exact ids/text; their allocation addresses
// aren't a cross-process property. No trusted-name field exists in the wire.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ScopeWire {
    names: Vec<Name>,
    binders: Vec<BinderWire>,
    entries: Vec<usize>,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct BinderWire {
    name: usize,
    data: BinderWireData,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum BinderWireData {
    Variable(Type),
    Uninterpreted(Type),
    Refinement(Type),
    Reflected {
        ty: Type,
        params: Vec<usize>,
        body: Liquid,
    },
    TypeVariable(Kind),
    TypeConstructor {
        args: Vec<usize>,
        rforalls: Vec<(usize, Type)>,
        linear: bool,
        arg_kinds: Vec<Kind>,
        is_typeclass: bool,
    },
}
impl ScopeWire {
    fn capture(scope: &Scope<Type>) -> Self {
        let mut names: Vec<SharedName> = vec![];
        let mut binders: Vec<Binder<Type>> = vec![];
        let mut records = vec![];
        let mut entries = vec![];
        let mut name = |n: SharedName| {
            if let Some(i) = names.iter().position(|old| old.same_identity(&n)) {
                i
            } else {
                names.push(n);
                names.len() - 1
            }
        };
        for binder in scope.entries() {
            if let Some(i) = binders.iter().position(|old| old.same_identity(&binder)) {
                entries.push(i);
                continue;
            }
            let n = name(binder.name());
            let data = match binder.data() {
                BinderData::Variable(t) => BinderWireData::Variable(t),
                BinderData::Uninterpreted(t) => BinderWireData::Uninterpreted(t),
                BinderData::Refinement(t) => BinderWireData::Refinement(t),
                BinderData::Reflected { ty, params, body } => BinderWireData::Reflected {
                    ty,
                    params: params.into_iter().map(&mut name).collect(),
                    body,
                },
                BinderData::TypeVariable(k) => BinderWireData::TypeVariable(k),
                BinderData::TypeConstructor {
                    args,
                    rforalls,
                    linear,
                    arg_kinds,
                    is_typeclass,
                } => BinderWireData::TypeConstructor {
                    args: args.into_iter().map(&mut name).collect(),
                    rforalls: rforalls.into_iter().map(|(n, t)| (name(n), t)).collect(),
                    linear,
                    arg_kinds,
                    is_typeclass,
                },
            };
            entries.push(binders.len());
            binders.push(binder);
            records.push(BinderWire { name: n, data });
        }
        Self {
            names: names.iter().map(SharedName::value).collect(),
            binders: records,
            entries,
        }
    }
    fn restore(self) -> Option<Scope<Type>> {
        let names: Vec<_> = self.names.into_iter().map(SharedName::new).collect();
        let get = |i: usize| names.get(i).cloned();
        let mut binders = vec![];
        for b in self.binders {
            let data = match b.data {
                BinderWireData::Variable(t) => BinderData::Variable(t),
                BinderWireData::Uninterpreted(t) => BinderData::Uninterpreted(t),
                BinderWireData::Refinement(t) => BinderData::Refinement(t),
                BinderWireData::Reflected { ty, params, body } => BinderData::Reflected {
                    ty,
                    params: params.into_iter().map(get).collect::<Option<_>>()?,
                    body,
                },
                BinderWireData::TypeVariable(k) => BinderData::TypeVariable(k),
                BinderWireData::TypeConstructor {
                    args,
                    rforalls,
                    linear,
                    arg_kinds,
                    is_typeclass,
                } => BinderData::TypeConstructor {
                    args: args.into_iter().map(get).collect::<Option<_>>()?,
                    rforalls: rforalls
                        .into_iter()
                        .map(|(i, t)| Some((get(i)?, t)))
                        .collect::<Option<_>>()?,
                    linear,
                    arg_kinds,
                    is_typeclass,
                },
            };
            binders.push(Binder::new(get(b.name)?, data));
        }
        Some(Scope::new(
            self.entries
                .into_iter()
                .map(|i| binders.get(i).cloned())
                .collect::<Option<_>>()?,
        ))
    }
}

/// A serialized ordinary library payload, not a proof or trust record.
/// The identity/actual dependency fingerprint is validated separately.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct UnitWire {
    core_spine: Term,
    typing_ctx: ScopeWire,
    source_metadata: Metadata,
    metadata: Metadata,
    type_decls: Vec<TypeDecl>,
    inductive_decls: Vec<InductiveDecl>,
    class_decls: Vec<ClassDecl>,
    instance_decls: Vec<InstanceDecl>,
    constructor_to_type: UnqualifiedScope,
    constructor_defs: UnqualifiedScope,
    exports: Exports,
    qualified_scope: QualifiedScope,
    dependencies: Vec<String>,
    dependency_sources: Vec<(String, SourceIdentity)>,
    registry: ConstructorRegistry,
    output: String,
}
impl UnitWire {
    fn eligible(unit: &CompiledUnit) -> bool {
        unit.artifact_eligible
            && !unit.is_main
            && !unit.body_checked
            && unit.remaining_holes.is_empty()
            && unit.deferred.is_empty()
    }
    fn capture(unit: &CompiledUnit) -> Self {
        Self {
            core_spine: unit.core_spine.clone(),
            typing_ctx: ScopeWire::capture(&unit.typing_ctx.scope),
            source_metadata: unit.source_metadata.clone(),
            metadata: unit.metadata.clone(),
            type_decls: unit.type_decls.clone(),
            inductive_decls: unit.inductive_decls.clone(),
            class_decls: unit.class_decls.clone(),
            instance_decls: unit.instance_decls.clone(),
            constructor_to_type: unit.constructor_to_type.clone(),
            constructor_defs: unit.constructor_defs.clone(),
            exports: unit.exports.clone(),
            qualified_scope: unit.qualified_scope.clone(),
            dependencies: unit.dependencies.clone(),
            dependency_sources: unit.dependency_sources.clone(),
            registry: unit.registry.clone(),
            output: unit.output.clone(),
        }
    }
    fn matches_dependencies(&self, inputs: &[DependencyInput]) -> bool {
        // Inputs are in the actual traversal/interface order. The unit
        // manifest is in source direct+transitive order, so compare exact
        // membership and keep the original unit order intact.
        self.dependency_sources.len() == inputs.len()
            && self.dependency_sources.iter().all(|(module, identity)| {
                inputs
                    .iter()
                    .any(|d| d.module == *module && d.source == *identity)
            })
            && inputs.iter().all(|d| {
                self.dependency_sources
                    .iter()
                    .any(|(m, s)| *m == d.module && *s == d.source)
            })
            && self
                .dependencies
                .iter()
                .all(|m| inputs.iter().any(|d| d.module == *m))
    }
    fn restore(self, key: ArtifactKey) -> Option<CompiledUnit> {
        if !self.matches_dependencies(&key.dependencies) {
            return None;
        }
        Some(CompiledUnit {
            module_path: key.module,
            source: key.source,
            core_spine: self.core_spine,
            typing_ctx: TypingContext::from_initialized_scope(self.typing_ctx.restore()?),
            source_metadata: self.source_metadata,
            metadata: self.metadata,
            type_decls: self.type_decls,
            inductive_decls: self.inductive_decls,
            class_decls: self.class_decls,
            instance_decls: self.instance_decls,
            constructor_to_type: self.constructor_to_type,
            constructor_defs: self.constructor_defs,
            exports: self.exports,
            qualified_scope: self.qualified_scope,
            dependencies: self.dependencies,
            dependency_sources: self.dependency_sources,
            registry: self.registry,
            is_main: false,
            body_checked: false,
            remaining_holes: vec![],
            deferred: vec![],
            artifact_eligible: true,
            output: self.output,
        })
    }
}

/// Only ordinary, closed libraries with no decorator/theorem anywhere in
/// the actual compiled dependency graph are eligible. No proof result or
/// trusted-name field can be read from an artifact.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Artifact {
    version: u32,
    compiler: String,
    key: ArtifactKey,
    fresh_after: DecimalInt,
    unit: UnitWire,
    classes: Registry,
}
impl Artifact {
    fn capture(
        unit: &CompiledUnit,
        key: ArtifactKey,
        compiler: String,
        fresh_after: DecimalInt,
        classes: &Registry,
    ) -> Option<Self> {
        if !UnitWire::eligible(unit)
            || unit.source != key.source
            || unit.module_path != key.module
            || fresh_after.0 < key.fresh_before.0
        {
            return None;
        }
        let wire = UnitWire::capture(unit);
        if !wire.matches_dependencies(&key.dependencies) {
            return None;
        }
        Some(Self {
            version: FORMAT_VERSION,
            compiler,
            key,
            fresh_after,
            unit: wire,
            classes: classes.clone(),
        })
    }
    fn matches(&self, key: &ArtifactKey) -> bool {
        &self.key == key
            && self.fresh_after.0 >= key.fresh_before.0
            && self.unit.matches_dependencies(&key.dependencies)
    }
    fn restore(self, key: &ArtifactKey) -> Option<Restored> {
        if !self.matches(key) {
            return None;
        }
        let unit = self.unit.restore(self.key)?;
        Some(Restored {
            unit,
            fresh_after: self.fresh_after,
            classes: self.classes,
        })
    }
}
/// An authenticated, typed local compiler object. Authentication alone does
/// not make it reusable: exact current inputs (including dependencies) must
/// still be matched. Keeping it opaque avoids exposing unvalidated metadata.
pub(crate) struct Candidate(Artifact);
impl Candidate {
    pub(crate) fn matches(&self, key: &ArtifactKey) -> bool {
        self.0.matches(key)
    }
    pub(crate) fn restore(self, key: &ArtifactKey) -> Option<Restored> {
        self.0.restore(key)
    }
}
pub(crate) struct Restored {
    pub unit: CompiledUnit,
    pub fresh_after: DecimalInt,
    pub classes: Registry,
}

/// A private cache is an explicit trust boundary, not a way to import a
/// compiled object from a repository. The directory must be under the
/// invoking user's control (not supplied by an untrusted project).
pub struct ArtifactStore {
    #[cfg(unix)]
    inner: private::Store,
    stats: CacheStats,
}
impl ArtifactStore {
    pub fn open(path: &Path) -> io::Result<Self> {
        #[cfg(unix)]
        {
            Ok(Self {
                inner: private::Store::open(path)?,
                stats: CacheStats::default(),
            })
        }
        #[cfg(not(unix))]
        {
            let _ = path;
            Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "private native artifacts are not available on this platform",
            ))
        }
    }
    pub fn stats(&self) -> CacheStats {
        self.stats
    }
    pub(crate) fn candidate(&self, key: &ArtifactKey) -> Option<Candidate> {
        #[cfg(unix)]
        {
            self.inner.read_candidate(key)
        }
        #[cfg(not(unix))]
        {
            let _ = key;
            None
        }
    }
    pub(crate) fn record_lookup(&mut self, hit: bool) {
        if hit {
            self.stats.hits += 1;
        } else {
            self.stats.misses += 1;
        }
    }
    pub(crate) fn write(
        &mut self,
        key: ArtifactKey,
        unit: &CompiledUnit,
        fresh_after: DecimalInt,
        classes: &Registry,
    ) {
        #[cfg(unix)]
        if self.inner.write(key, unit, fresh_after, classes).is_ok() {
            self.stats.writes += 1;
        }
        #[cfg(not(unix))]
        let _ = (key, unit, fresh_after, classes);
    }
}

#[cfg(unix)]
mod private {
    use super::*;
    use hmac::{Hmac, KeyInit, Mac};
    use sha2::{Digest, Sha256};
    use std::{
        ffi::CString,
        fs::{self, File, Metadata as FileMetadata, OpenOptions},
        io::{Read, Write},
        os::{
            fd::{AsRawFd, FromRawFd},
            unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
        },
    };

    const MAGIC: &[u8] = b"AEON-NATIVE-ARTIFACT\0\x02";
    const KEY_NAME: &str = "local-authentication.key";
    const MAX_PAYLOAD: usize = 16 * 1024 * 1024;
    const TAG_SIZE: usize = 32;
    const MAX_FILE: usize = MAGIC.len() + TAG_SIZE + MAX_PAYLOAD;
    type Auth = Hmac<Sha256>;
    fn invalid(reason: &str) -> io::Error {
        io::Error::new(io::ErrorKind::InvalidData, reason)
    }
    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }
    fn private_owner(meta: &FileMetadata) -> bool {
        // SAFETY: geteuid has no arguments, memory access, or side effects.
        meta.uid() == unsafe { libc::geteuid() } && meta.mode() & 0o077 == 0
    }

    fn compiler_identity() -> String {
        // Embedded build fingerprint covers the complete native source
        // tree (including generated tables), lockfile and target/toolchain
        // configuration. No costly executable hash on every invocation.
        format!(
            "{}:{}",
            env!("AEON_NATIVE_BUILD_ID"),
            crate::smt_solver::solver_version()
        )
    }

    /// Keep a private directory fd for all subsequent operations. Every name
    /// is internally constructed, never a path from an artifact or Aeon
    /// source. No symlink following or check-then-open race on cache entries.
    pub(super) struct Store {
        dir: File,
        secret: [u8; 32],
        compiler: String,
    }
    impl Store {
        pub(super) fn open(path: &Path) -> io::Result<Self> {
            // Non-recursive creation is intentional: the caller designates
            // an existing trusted parent. Do not chmod arbitrary directories.
            match fs::DirBuilder::new().mode(0o700).create(path) {
                Ok(()) => (),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => (),
                Err(e) => return Err(e),
            }
            let dir = OpenOptions::new()
                .read(true)
                .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
                .open(path)?;
            let meta = dir.metadata()?;
            if !meta.is_dir() || !private_owner(&meta) {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    "cache directory must be owned by the current user with no group/other access",
                ));
            }
            let mut store = Self {
                dir,
                secret: [0; 32],
                compiler: compiler_identity(),
            };
            store.secret = match store.read_secret() {
                Ok(key) => key,
                Err(e) if e.kind() == io::ErrorKind::NotFound => {
                    let mut key = [0; 32];
                    getrandom::fill(&mut key).map_err(|e| io::Error::other(e.to_string()))?;
                    let (name, mut file) = store.tempfile()?;
                    let result = (|| {
                        file.write_all(&key)?;
                        file.sync_all()?;
                        match store.publish_new(&name, KEY_NAME) {
                            Ok(()) => Ok(()),
                            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => Ok(()),
                            Err(e) => Err(e),
                        }
                    })();
                    store.remove(&name);
                    result?;
                    let _ = store.dir.sync_all();
                    // Another compiler may have concurrently installed the
                    // key. Always read the actual winner, never overwrite it.
                    store.read_secret()?
                }
                Err(e) => return Err(e),
            };
            Ok(store)
        }
        fn open_name(&self, name: &str, flags: i32) -> io::Result<File> {
            let name = CString::new(name).map_err(|_| invalid("cache name"))?;
            // SAFETY: dir is held open, name is a live NUL-terminated
            // internally generated basename, and ownership of a successful
            // fd is transferred exactly once to File.
            let fd = unsafe {
                libc::openat(
                    self.dir.as_raw_fd(),
                    name.as_ptr(),
                    flags | libc::O_CLOEXEC | libc::O_NOFOLLOW | libc::O_NONBLOCK,
                    0o600,
                )
            };
            if fd < 0 {
                return Err(io::Error::last_os_error());
            }
            // SAFETY: successful openat returned a new owned descriptor.
            Ok(unsafe { File::from_raw_fd(fd) })
        }
        fn read_file(&self, name: &str, max: usize) -> io::Result<Vec<u8>> {
            let file = self.open_name(name, libc::O_RDONLY)?;
            let m = file.metadata()?;
            if !m.is_file() || !private_owner(&m) || m.len() > max as u64 {
                return Err(invalid("non-private, non-regular or oversized cache entry"));
            }
            let mut bytes = vec![];
            file.take(max as u64 + 1).read_to_end(&mut bytes)?;
            if bytes.len() > max {
                return Err(invalid("oversized cache entry"));
            }
            Ok(bytes)
        }
        fn read_secret(&self) -> io::Result<[u8; 32]> {
            self.read_file(KEY_NAME, 32)?
                .try_into()
                .map_err(|_| invalid("invalid local cache key"))
        }
        fn tempfile(&self) -> io::Result<(String, File)> {
            for _ in 0..8 {
                let mut random = [0; 16];
                getrandom::fill(&mut random).map_err(|e| io::Error::other(e.to_string()))?;
                let name = format!(".tmp-{}", hex(&random));
                match self.open_name(&name, libc::O_CREAT | libc::O_EXCL | libc::O_WRONLY) {
                    Ok(file) => return Ok((name, file)),
                    Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                    Err(e) => return Err(e),
                }
            }
            Err(io::Error::other(
                "could not create private cache temporary file",
            ))
        }
        fn publish_new(&self, from: &str, to: &str) -> io::Result<()> {
            let a = CString::new(from).map_err(|_| invalid("cache name"))?;
            let b = CString::new(to).map_err(|_| invalid("cache name"))?;
            let fd = self.dir.as_raw_fd();
            // SAFETY: both names are live C strings relative to a held
            // directory fd. linkat without AT_SYMLINK_FOLLOW refuses an
            // existing target; the random source was created exclusively.
            let rc = unsafe { libc::linkat(fd, a.as_ptr(), fd, b.as_ptr(), 0) };
            if rc == 0 {
                Ok(())
            } else {
                Err(io::Error::last_os_error())
            }
        }
        fn replace(&self, from: &str, to: &str) -> io::Result<()> {
            let a = CString::new(from).map_err(|_| invalid("cache name"))?;
            let b = CString::new(to).map_err(|_| invalid("cache name"))?;
            let fd = self.dir.as_raw_fd();
            // SAFETY: both basenames and directory descriptor are valid.
            // Rename replaces the directory entry, not a symlink target.
            let rc = unsafe { libc::renameat(fd, a.as_ptr(), fd, b.as_ptr()) };
            if rc == 0 {
                Ok(())
            } else {
                Err(io::Error::last_os_error())
            }
        }
        fn remove(&self, name: &str) {
            if let Ok(n) = CString::new(name) {
                // SAFETY: internally constructed basename in held directory.
                unsafe {
                    libc::unlinkat(self.dir.as_raw_fd(), n.as_ptr(), 0);
                }
            }
        }
        fn filename(&self, key: &ArtifactKey) -> io::Result<String> {
            let mut hasher = Sha256::new();
            hasher.update(FORMAT_VERSION.to_be_bytes());
            // One slot per source path and module identity, not one disk
            // file per edit, allocator state or compiler build. Exact inputs
            // and compiler fingerprint are checked inside the signed payload.
            hasher.update(serde_json::to_vec(&(&key.source.path, &key.module))?);
            Ok(format!("{}.aen", hex(&hasher.finalize())))
        }
        fn auth(&self, name: &str, payload: &[u8]) -> Auth {
            let mut mac =
                <Auth as KeyInit>::new_from_slice(&self.secret).expect("fixed HMAC key size");
            mac.update(MAGIC);
            mac.update(name.as_bytes()); // bind to this exact cache slot
            mac.update(payload);
            mac
        }
        pub(super) fn read_candidate(&self, key: &ArtifactKey) -> Option<Candidate> {
            let name = self.filename(key).ok()?;
            let bytes = self.read_file(&name, MAX_FILE).ok()?;
            let rest = bytes.strip_prefix(MAGIC)?;
            if rest.len() < TAG_SIZE {
                return None;
            }
            let (tag, payload) = rest.split_at(TAG_SIZE);
            // Authenticate before attempting any AST deserialization.
            self.auth(&name, payload).verify_slice(tag).ok()?;
            // serde_json's default depth limit remains enabled. Deep
            // representations which exceed it will simply recompile.
            let object: Artifact = serde_json::from_slice(payload).ok()?;
            if object.version != FORMAT_VERSION
                || object.compiler != self.compiler
                || object.key.source != key.source
                || object.key.module != key.module
            {
                return None;
            }
            Some(Candidate(object))
        }
        pub(super) fn write(
            &self,
            key: ArtifactKey,
            unit: &CompiledUnit,
            fresh_after: DecimalInt,
            classes: &Registry,
        ) -> io::Result<()> {
            let name = self.filename(&key)?;
            let artifact =
                Artifact::capture(unit, key, self.compiler.clone(), fresh_after, classes)
                    .ok_or_else(|| invalid("unit is not eligible for native persistence"))?;
            let mut payload = BoundedBuffer(Vec::new());
            serde_json::to_writer(&mut payload, &artifact)?;
            // A payload which this format cannot safely deserialize is not
            // a cache hit. Do not continually leave unusable deep entries.
            let _: Artifact = serde_json::from_slice(&payload.0)?;
            let tag = self.auth(&name, &payload.0).finalize().into_bytes();
            let (temp, mut file) = self.tempfile()?;
            let result = (|| {
                file.write_all(MAGIC)?;
                file.write_all(&tag)?;
                file.write_all(&payload.0)?;
                file.sync_all()?;
                self.replace(&temp, &name)?;
                let _ = self.dir.sync_all();
                Ok(())
            })();
            if result.is_err() {
                self.remove(&temp);
            }
            result
        }
    }

    pub(super) fn fingerprint(wire: &UnitWire) -> Option<String> {
        // Stream bound structural data to the digest, rather than make a
        // second large copy for each actual dependency in a deep graph.
        let mut writer = HashWriter {
            digest: Sha256::new(),
            remaining: MAX_PAYLOAD,
        };
        serde_json::to_writer(&mut writer, wire).ok()?;
        Some(hex(&writer.digest.finalize()))
    }
    struct HashWriter {
        digest: Sha256,
        remaining: usize,
    }
    impl Write for HashWriter {
        fn write(&mut self, data: &[u8]) -> io::Result<usize> {
            if data.len() > self.remaining {
                return Err(invalid("native dependency exceeds fingerprint size bound"));
            }
            self.digest.update(data);
            self.remaining -= data.len();
            Ok(data.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    struct BoundedBuffer(Vec<u8>);
    impl Write for BoundedBuffer {
        fn write(&mut self, data: &[u8]) -> io::Result<usize> {
            if data.len() > MAX_PAYLOAD.saturating_sub(self.0.len()) {
                return Err(invalid("native artifact exceeds size bound"));
            }
            self.0.extend_from_slice(data);
            Ok(data.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::compilation::{CompilationSession, CompileOptions};
        use crate::module_resolution::{CompilationOptions, SourceSession};

        #[test]
        fn authenticated_but_incompatible_or_malformed_artifact_is_a_miss() {
            let mut random = [0; 16];
            getrandom::fill(&mut random).unwrap();
            let root =
                std::env::temp_dir().join(format!("aeon-artifact-validation-{}", hex(&random)));
            fs::create_dir(&root).unwrap();
            struct Cleanup(std::path::PathBuf);
            impl Drop for Cleanup {
                fn drop(&mut self) {
                    let _ = fs::remove_dir_all(&self.0);
                }
            }
            let _clean = Cleanup(root.clone());
            let source = root.join("Lib.ae");
            fs::write(&source, "def value:Int:=7;").unwrap();
            let cache = root.join("cache");
            let run = || {
                let mut compiler = CompilationSession::new(SourceSession::new(
                    root.clone(),
                    None,
                    vec![],
                    CompilationOptions::default(),
                ));
                compiler.attach_artifact_store(ArtifactStore::open(&cache).unwrap());
                let out = compiler.compile_file(
                    &source,
                    CompileOptions {
                        is_main: false,
                        ..CompileOptions::default()
                    },
                );
                assert!(out.accepted());
                let stats = compiler.artifact_stats().unwrap();
                (stats, out.unit.unwrap().core_spine.clone())
            };
            let (stats, original_core) = run();
            assert_eq!(
                stats,
                CacheStats {
                    hits: 0,
                    misses: 1,
                    writes: 1
                }
            );
            let filename = fs::read_dir(&cache)
                .unwrap()
                .filter_map(Result::ok)
                .find(|e| e.path().extension().is_some_and(|x| x == "aen"))
                .unwrap()
                .file_name()
                .into_string()
                .unwrap();
            let store = Store::open(&cache).unwrap();
            let original = store.read_file(&filename, MAX_FILE).unwrap();
            let payload = &original[MAGIC.len() + TAG_SIZE..];
            let json: serde_json::Value = serde_json::from_slice(payload).unwrap();
            let edits: Vec<(&str, serde_json::Value)> = vec![
                ("version", serde_json::json!(VERSION_FOR_TEST)),
                ("compiler", serde_json::json!("different compiler build")),
                ("fresh_after", serde_json::json!("-1")),
                ("body_checked", serde_json::json!(true)),
                (
                    "typing_ctx",
                    serde_json::json!({"entries":[999999],"names":[],"binders":[]}),
                ),
                ("key", serde_json::Value::Null),
            ];
            for (field, value) in edits {
                let mut corrupt = json.clone();
                if field == "typing_ctx" {
                    corrupt["unit"][field] = value;
                } else {
                    corrupt[field] = value;
                }
                let data = serde_json::to_vec(&corrupt).unwrap();
                // Simulate a stale or malformed payload published under
                // the correct local key; the authenticated version/shape
                // and exact input checks must still reject it.
                let tag = store.auth(&filename, &data).finalize().into_bytes();
                let mut bytes = MAGIC.to_vec();
                bytes.extend_from_slice(&tag);
                bytes.extend_from_slice(&data);
                fs::write(cache.join(&filename), bytes).unwrap();
                let (stats, core) = run();
                assert_eq!(
                    stats,
                    CacheStats {
                        hits: 0,
                        misses: 1,
                        writes: 1
                    },
                    "field {field}"
                );
                assert_eq!(core, original_core);
            }
            // Oversized regular file is rejected on metadata before read.
            let file = OpenOptions::new()
                .write(true)
                .open(cache.join(&filename))
                .unwrap();
            file.set_len(MAX_FILE as u64 + 1).unwrap();
            assert_eq!(
                run().0,
                CacheStats {
                    hits: 0,
                    misses: 1,
                    writes: 1
                }
            );
            assert_eq!(
                run().0,
                CacheStats {
                    hits: 1,
                    misses: 0,
                    writes: 0
                }
            );
        }
        const VERSION_FOR_TEST: u32 = FORMAT_VERSION + 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn wire_roundtrip_preserves_scope_aliases_and_rejects_bad_indices() {
        let n = SharedName::new(Name::new("x", 123));
        let ty = Type::builtin("Int");
        let a = Binder::new(n.clone(), BinderData::Variable(ty.clone()));
        let b = Binder::new(n.clone(), BinderData::Refinement(ty.clone()));
        let c = Binder::new(SharedName::new(n.value()), BinderData::Variable(ty));
        let param = SharedName::new(Name::new("p", 55));
        let ty = Type::builtin("Int");
        let reflected = Binder::new(
            SharedName::new(Name::new("f", 90)),
            BinderData::Reflected {
                ty: ty.clone(),
                params: vec![param.clone(), n.clone()],
                body: Liquid::variable(param.value()),
            },
        );
        let constructor = Binder::new(
            SharedName::new(Name::new("C", 91)),
            BinderData::TypeConstructor {
                args: vec![param.clone()],
                rforalls: vec![(n.clone(), ty.clone())],
                linear: true,
                arg_kinds: vec![Kind::Base],
                is_typeclass: false,
            },
        );
        let variable = Binder::new(param.clone(), BinderData::TypeVariable(Kind::Star));
        let uninterpreted = Binder::new(
            SharedName::new(Name::new("g", 92)),
            BinderData::Uninterpreted(ty),
        );
        let scope = Scope::new(vec![
            a.clone(),
            b,
            a,
            c,
            reflected,
            constructor,
            variable,
            uninterpreted,
        ]);
        let wire = ScopeWire::capture(&scope);
        let serialized = serde_json::to_vec(&wire).unwrap();
        let other: ScopeWire = serde_json::from_slice(&serialized).unwrap();
        let restored = other.restore().unwrap();
        assert_eq!(ScopeWire::capture(&restored), wire);
        let entries = restored.entries();
        assert!(entries[0].same_identity(&entries[2]));
        assert!(!entries[0].same_identity(&entries[1]));
        assert!(entries[0].name().same_identity(&entries[1].name()));
        assert!(!entries[0].name().same_identity(&entries[3].name()));
        let BinderData::Reflected { params, .. } = entries[4].data() else {
            panic!("reflected binder")
        };
        let BinderData::TypeConstructor { args, rforalls, .. } = entries[5].data() else {
            panic!("constructor binder")
        };
        assert!(params[0].same_identity(&args[0]));
        assert!(params[0].same_identity(&entries[6].name()));
        assert!(params[1].same_identity(&rforalls[0].0));
        assert!(params[1].same_identity(&entries[0].name()));
        entries[0].name().rename(Name::new("renamed", 124));
        assert_eq!(entries[1].name().value().pretty(), "renamed");
        assert_eq!(entries[3].name().value().pretty(), "x");
        let mut corrupt = wire;
        corrupt.entries.push(1000);
        assert!(corrupt.restore().is_none());
    }
}
