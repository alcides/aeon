//! Draft standalone entry point for native checking and concrete execution.
//! Deliberately separate until all modes and diagnostics have parity.
use aeon_compiler::{
    compilation::{CompilationSession, CompileOptions, CompileOutcome, CompileProblem, Issue},
    compilation_artifact::ArtifactStore,
    execution::{self, PreparationError},
    location::Location,
    module_resolution::{CompilationOptions, SourceSession, split_aeonpath},
    refinement_warnings::Warning,
    runtime::RuntimeError,
    smt_solver::Verdict,
    synthesis_public::{self, OrdinaryBackend, SynthesisFailure, SynthesisOptions},
    vcs::{Constraint, ConstraintNode},
    verification_driver::Diagnostic,
};
use std::{
    io::Write,
    path::{Path, PathBuf},
    process::ExitCode,
};

const HELP: &str = "Usage: aeon-native [--check] [--no-main] [--strict-decidable] FILE.ae\n\nDraft native Aeon compiler. Concrete verified programs run natively; scalar LLVM CPU is available with LLVM 19.1 on Linux x86_64; other LLVM/GPU execution and additional synthesis backends are still incomplete.\n-s, --synthesizer random_search|enumerative|tdsyn_enumerative|tdsyn|tdsyn_random|tdsyn_backward selects native synthesis (TDSyn independent sites and supported closed scalar mutual groups; broader mutual incomplete).\n--tdsyn-expansion eager|lazy (default eager).\n--budget SECONDS (default 60), --seed INTEGER (default 0), --synthesis-format default|json.\n--check permits synthesis holes, without invoking general synthesis, runtime or LLVM.\n--no-main (-n) disables the synthetic main hole.\n--strict-decidable treats undecidable refinements as errors.\n--runtime-verification enables native runtime refinement contracts.\nInstalled standard library: PREFIX/share/aeon/libraries (or AEON_NATIVE_LIBRARIES).\n--cache-dir DIR opts into a private, trusted local native artifact cache (ordinary libraries; dependencies revalidated).\n--cache-stats reports native disk hits/misses/writes on stderr.\n";
struct Args {
    path: PathBuf,
    check: bool,
    runtime_contracts: bool,
    no_main: bool,
    strict: bool,
    cache_dir: Option<PathBuf>,
    cache_stats: bool,
    synthesizer: Option<String>,
    synthesis_requested: bool,
    budget: Option<num_bigint::BigInt>,
    seed: num_bigint::BigInt,
    synthesis_json: bool,
    tdsyn_lazy: bool,
}
fn args() -> Result<Option<Args>, String> {
    let mut path = None;
    let (mut check, mut no_main, mut strict, mut positional) = (false, false, false, false);
    let mut args = std::env::args_os().skip(1);
    let mut cache_dir = None;
    let mut cache_stats = false;
    let mut runtime_contracts = false;
    let mut synthesizer = None;
    let mut synthesis_requested = false;
    let mut budget = None;
    let mut seed = 0.into();
    let mut synthesis_json = false;
    let mut tdsyn_lazy = false;
    while let Some(a) = args.next() {
        if !positional {
            match a.to_str() {
                Some("--help" | "-h") => {
                    print!("{HELP}");
                    return Ok(None);
                }
                Some("--version") => {
                    println!(
                        "aeon-native {} (migration draft)",
                        env!("CARGO_PKG_VERSION")
                    );
                    return Ok(None);
                }
                Some("--check") => {
                    check = true;
                    continue;
                }
                Some("--runtime-verification" | "--contracts") => {
                    runtime_contracts = true;
                    continue;
                }
                Some("--no-main" | "-n") => {
                    no_main = true;
                    continue;
                }
                Some("--strict-decidable") => {
                    strict = true;
                    continue;
                }
                Some("-s" | "--synthesizer") => {
                    synthesis_requested = true;
                    synthesizer = Some(
                        args.next()
                            .and_then(|v| v.into_string().ok())
                            .ok_or("Missing synthesizer")?,
                    );
                    continue;
                }
                Some("--budget") => {
                    synthesis_requested = true;
                    budget = Some(
                        args.next()
                            .and_then(|v| v.into_string().ok())
                            .and_then(|v| v.parse().ok())
                            .ok_or("Invalid synthesis budget")?,
                    );
                    continue;
                }
                Some("--tdsyn-expansion") => {
                    tdsyn_lazy = match args.next().as_deref().and_then(|v| v.to_str()) {
                        Some("eager") => false,
                        Some("lazy") => true,
                        _ => return Err("Invalid TDSyn expansion".into()),
                    };
                    continue;
                }
                Some(s) if s.starts_with("--tdsyn-expansion=") => {
                    tdsyn_lazy = match &s[18..] {
                        "eager" => false,
                        "lazy" => true,
                        _ => return Err("Invalid TDSyn expansion".into()),
                    };
                    continue;
                }
                Some("--seed") => {
                    seed = args
                        .next()
                        .and_then(|v| v.into_string().ok())
                        .and_then(|v| v.parse().ok())
                        .ok_or("Invalid synthesis seed")?;
                    continue;
                }
                Some("--synthesis-format") => {
                    synthesis_json = match args.next().as_deref().and_then(|v| v.to_str()) {
                        Some("default") => false,
                        Some("json") => true,
                        _ => return Err("Invalid synthesis format".into()),
                    };
                    continue;
                }
                Some(s) if s.starts_with("--budget=") => {
                    synthesis_requested = true;
                    budget = Some(s[9..].parse().map_err(|_| "Invalid synthesis budget")?);
                    continue;
                }
                Some(s) if s.starts_with("--synthesizer=") => {
                    synthesizer = Some(s[14..].to_string());
                    continue;
                }
                Some(s) if s.starts_with("--seed=") => {
                    seed = s[7..].parse().map_err(|_| "Invalid synthesis seed")?;
                    continue;
                }
                Some(s) if s.starts_with("--synthesis-format=") => {
                    synthesis_json = match &s[19..] {
                        "default" => false,
                        "json" => true,
                        _ => return Err("Invalid synthesis format".into()),
                    };
                    continue;
                }
                Some("--cache-dir") => {
                    let directory = args.next().ok_or("Missing cache directory")?;
                    if directory.is_empty()
                        || directory.to_str().is_some_and(|s| s.starts_with('-'))
                    {
                        return Err(
                            "Missing cache directory (use ./ for a directory beginning with '-')"
                                .into(),
                        );
                    }
                    if cache_dir.replace(PathBuf::from(directory)).is_some() {
                        return Err("Specify --cache-dir only once".into());
                    }
                    continue;
                }
                Some("--cache-stats") => {
                    cache_stats = true;
                    continue;
                }
                Some("--") => {
                    positional = true;
                    continue;
                }
                Some(s) if s.starts_with('-') => {
                    return Err(format!("Unsupported native CLI option: {s}"));
                }
                _ => {}
            }
        }
        if path.replace(PathBuf::from(a)).is_some() {
            return Err("Expected one .ae source file".into());
        }
    }
    Ok(Some(Args {
        path: path.ok_or("Missing source file")?,
        check,
        runtime_contracts,
        no_main,
        strict,
        cache_dir,
        cache_stats,
        synthesizer,
        synthesis_requested,
        budget,
        seed,
        synthesis_json,
        tdsyn_lazy,
    }))
}
fn libraries() -> Option<PathBuf> {
    if let Some(path) = std::env::var_os("AEON_NATIVE_LIBRARIES") {
        return Some(PathBuf::from(path));
    }
    let exe = std::env::current_exe().ok()?;
    let bin = exe.parent()?;
    [bin.join("../share/aeon/libraries"), bin.join("libraries")]
        .into_iter()
        .find(|p| p.is_dir())
        .and_then(|p| p.canonicalize().ok())
}
fn location(l: Option<&Location>) -> String {
    match l {
        Some(Location::File { file, start, .. }) => {
            if file.is_empty() {
                format!("{}:{}", start.line, start.column)
            } else {
                format!("{file}:{}:{}", start.line, start.column)
            }
        }
        Some(Location::Synthesized { reason }) => format!(
            "SynthesizedLocation(reason={})",
            aeon_compiler::vcs::python_string_repr(reason)
        ),
        None => "unknown location".into(),
    }
}
fn warning(w: &Warning) {
    eprintln!(
        ">>> Warning ({}) at {}:",
        w.construct,
        location(Some(&w.location))
    );
    eprintln!("    {}", w.message);
}
fn header(label: &str, loc: Option<&Location>, message: &str, hint: Option<&str>) {
    println!(">>> {label} at {}:", location(loc));
    println!("    {message}");
    if let Some(hint) = hint {
        println!("    hint: {hint}");
    }
}
fn issue_code(i: &Issue) -> u8 {
    if i.stage == "core_decorators" {
        return 1;
    }
    match i.category.as_str() {
        "AeonSyntaxError" => 3,
        "ModuleNotFoundAeonError" | "CyclicImport" => 4,
        "UnificationSubtypingError" => 5,
        "UnificationFailedError" => 6,
        "UnificationKindError" => 7,
        "UnificationUnknownTypeError" | "NameResolutionError" => 8,
        "MethodResolutionError" => 9,
        "InstanceResolutionError" => 10,
        "NonOrderableComparisonError" => 11,
        "RefinementPreconditionError" => 13,
        "RefinementExecutionHoleError" | "LiquefactionException" => 14,
        _ => 16,
    }
}
fn issue(i: &Issue) {
    if i.stage == "core_decorators" {
        eprintln!("{}: {}", i.category, i.message);
        return;
    }
    if i.category == "AeonSyntaxError" {
        println!("{}", i.message);
        return;
    }
    let (label, hint) = match i.category.as_str() {
        "ModuleNotFoundAeonError" => (
            "Import error",
            Some("Check the module name and your AEONPATH / libraries folder."),
        ),
        "UnificationSubtypingError" => (
            "Type mismatch",
            Some("The expression's type is incompatible with the expected type."),
        ),
        "UnificationFailedError" => (
            "Conflicting types",
            Some("Make the conflicting uses agree on one type."),
        ),
        "UnificationKindError" => ("Kind mismatch", Some("A type was used at the wrong kind.")),
        "UnificationUnknownTypeError" => (
            "Unknown variable",
            Some("This name is not defined in the current context."),
        ),
        "MethodResolutionError" => (
            "Method resolution error",
            Some("No method with this name is defined for the receiver's type."),
        ),
        "InstanceResolutionError" => (
            "Missing instance",
            Some("Define a typeclass instance for this type, or add it as a constraint."),
        ),
        "NonOrderableComparisonError" => (
            "Non-orderable comparison",
            Some("Use Int, Float or String, or define an Ord instance for this type."),
        ),
        "RefinementExecutionHoleError" => (
            "Refinement execution blocked",
            Some("Compile-time refinement execution cannot evaluate open synthesis holes."),
        ),
        "RefinementPreconditionError" => ("Type error", None),
        _ => ("Error", None),
    };
    let message = if i.category == "RefinementExecutionHoleError" {
        format!(
            "Compile-time refinement execution cannot evaluate programs with open holes ({}). Fill synthesis holes before running refinement execution.",
            i.message
        )
    } else {
        i.message.clone()
    };
    header(label, i.location.as_ref(), &message, hint);
}
fn diagnostic_code(d: &Diagnostic) -> u8 {
    match d {
        Diagnostic::Ownership { .. } => 12,
        Diagnostic::Core { .. }
        | Diagnostic::Refinement {
            verdict: Verdict::Invalid { .. },
            ..
        } => 13,
        Diagnostic::Undecidable { .. } => 15,
        Diagnostic::Unverified { .. } | Diagnostic::Refinement { .. } => 16,
    }
}
fn goal(c: &Constraint) -> String {
    match &*c.0 {
        ConstraintNode::Liquid { expr, .. } => expr.to_string(),
        ConstraintNode::Implication { seq, .. }
        | ConstraintNode::Uninterpreted { seq, .. }
        | ConstraintNode::Reflected { seq, .. }
        | ConstraintNode::TypeVariable { seq, .. } => goal(seq),
        ConstraintNode::Conjunction { left, right, .. } => {
            format!("({}) && ({})", goal(left), goal(right))
        }
    }
}
fn diagnostic(
    d: &Diagnostic,
    compiler: &mut CompilationSession,
    display: &mut aeon_compiler::name::FreshCounter,
) {
    match d {
        Diagnostic::Core { error, location } => header("Type error", Some(location), error, None),
        Diagnostic::Refinement {
            location,
            constraint,
            verdict,
        } => {
            // Simplify only for display after actual invalidity has been
            // established. The verifier retains the original obligation
            // and genuine SAT model, and unknown never becomes invalid.
            if let Verdict::Invalid { bindings, .. } = verdict {
                let excerpt = compiler.diagnostic_excerpt(location);
                if let Ok(message) = aeon_compiler::vc_display::refinement_message(
                    constraint,
                    location,
                    excerpt.as_deref(),
                    bindings,
                    display,
                ) {
                    header("Type error", Some(location), &message, None);
                    return;
                }
            }
            // Unsupported display or unknown solver result: retain the
            // unsimplified actual VC and reason, never manufacture a proof.
            header(
                "Type error",
                Some(location),
                &format!(
                    "Refinement obligation could not be established: {}",
                    goal(constraint)
                ),
                None,
            );
            match verdict {
                Verdict::Invalid { model: Some(m), .. } => {
                    println!("    Counterexample (SMT model): {m}")
                }
                Verdict::Unknown { reason } => println!("    Solver returned unknown: {reason}"),
                Verdict::Unsupported { reason } => {
                    println!("    Unsupported proof obligation: {reason}")
                }
                _ => {}
            }
        }
        Diagnostic::Undecidable { warning: w } => header(
            "Undecidable refinement",
            Some(&w.location),
            &format!(
                "Refinement uses {}, which is outside the decidable fragment: {}",
                w.construct, w.message
            ),
            Some(
                "Keep refinements in the decidable fragment (linear arithmetic), or drop --strict-decidable.",
            ),
        ),
        Diagnostic::Unverified { location, reason } => {
            header("Unverified", Some(location), reason, None)
        }
        Diagnostic::Ownership { diagnostic: d } => header(
            "Linearity error",
            Some(&d.position),
            &format!("Binding '{}': {:?}", d.name.pretty(), d.detail),
            Some("A binding's usage does not match its declared multiplicity."),
        ),
    }
}
fn report(out: &CompileOutcome, strict: bool, compiler: &mut CompilationSession) -> u8 {
    let mut display = compiler.display_counter();
    print!("{}", compiler.compile_output());
    for w in &out.false_parameter_warnings {
        warning(w);
    }
    if !strict {
        for w in &out.warnings {
            warning(w);
        }
    }
    if out.accepted() {
        return 0;
    }
    let mut code = 16;
    for (i, p) in out.errors.iter().enumerate() {
        match p {
            CompileProblem::Issue(e) => {
                if i == 0 {
                    code = issue_code(e);
                }
                issue(e);
            }
            CompileProblem::Diagnostic(d) => {
                if i == 0 {
                    code = diagnostic_code(d);
                }
                diagnostic(d, compiler, &mut display);
            }
        }
    }
    if let Some(u) = &out.unit {
        for r in &u.deferred {
            eprintln!("Unverified compilation stage: {r}");
        }
    }
    code
}
fn execute(
    unit: &aeon_compiler::compilation::CompiledUnit,
    linked: &aeon_compiler::compilation::LinkedProgram,
    runtime_contracts: bool,
) -> u8 {
    match execution::execute(unit, linked, runtime_contracts) {
        Ok(run) => {
            print!("{}", run.output);
            if let Err(e) = std::io::stdout().flush() {
                eprintln!("Native runtime stdout failed: {e}");
                return 1;
            }
            match run.result {
                Ok(_) => 0, // source CLI intentionally discards the main result
                Err(RuntimeError::ContractViolation(error)) => {
                    header(
                        "Contract violation",
                        Some(&error.location),
                        &error.to_string(),
                        Some("A runtime refinement check failed; see blame (caller vs callee)."),
                    );
                    16
                }
                Err(
                    e @ (RuntimeError::UnsupportedNative(_)
                    | RuntimeError::ResourceLimit
                    | RuntimeError::BackendRuntime(_)),
                ) => {
                    eprintln!("Native runtime incomplete: {e:?}");
                    16
                }
                Err(e) => {
                    // Host Python traceback is not part of the native ABI.
                    // Preserve the actual runtime error class and prior output.
                    eprintln!("{}: {e:?}", e.category());
                    1
                }
            }
        }
        Err(PreparationError::Backend(targets)) => {
            let names = targets
                .iter()
                .map(|t| t.name.pretty())
                .collect::<Vec<_>>()
                .join(", ");
            eprintln!(
                "Native execution unavailable: selected LLVM/GPU backend for {names}; no interpreter fallback."
            );
            16
        }
        Err(PreparationError::Cpu(error)) => {
            eprintln!("Native LLVM CPU preparation failed: {error}; no interpreter fallback.");
            16
        }
        Err(PreparationError::OpenHoles(holes)) => {
            let names = holes
                .iter()
                .map(|h| h.pretty())
                .collect::<Vec<_>>()
                .join(", ");
            eprintln!(
                "Native default synthesis is not implemented yet; explicitly select -s random_search or -s enumerative; open holes: {names}"
            );
            16
        }
        Err(PreparationError::Unverified) => {
            eprintln!("Native execution unavailable: program has not been fully verified.");
            16
        }
    }
}
// Python's json.dumps defaults to ensure_ascii=True and indent=2.
// Encode each JSON string independently, preserving source mapping order.
fn json_ascii(value: &str) -> String {
    use std::fmt::Write as _;
    let encoded = serde_json::to_string(value).expect("JSON string");
    let mut result = String::new();
    for c in encoded.chars() {
        if c < '\u{7f}' {
            result.push(c);
        } else {
            for code in c.encode_utf16(&mut [0; 2]) {
                write!(result, "\\u{code:04x}").expect("write string");
            }
        }
    }
    result
}

fn print_synthesis_mapping(heading: &str, terms: Vec<(String, String)>, json: bool) {
    println!("{heading}");
    if json {
        // Python dict overwrites an earlier same-text key without moving it.
        let mut mapping: Vec<(String, String)> = vec![];
        for (name, value) in terms {
            if let Some((_, existing)) = mapping.iter_mut().find(|(key, _)| key == &name) {
                *existing = value;
            } else {
                mapping.push((name, value));
            }
        }
        println!("{{");
        for (index, (name, value)) in mapping.iter().enumerate() {
            let comma = if index + 1 == mapping.len() { "" } else { "," };
            println!("  {}: {}{comma}", json_ascii(name), json_ascii(value));
        }
        println!("}}");
    } else {
        for (name, value) in terms {
            println!("{name}: {value}");
        }
    }
}

fn display_synthesis_terms(
    terms: &[(aeon_compiler::name::Name, aeon_compiler::ast::Term)],
) -> Result<Vec<(String, String)>, aeon_compiler::lifting::LiftError> {
    use aeon_compiler::{lifting::lift, surface_pretty::pretty_term};
    terms
        .iter()
        .map(|(name, term)| {
            Ok((
                format!("?{}", name.pretty()),
                pretty_term(&lift(term)?, false),
            ))
        })
        .collect()
}

fn synthesize(options: &Args, out: &CompileOutcome, compiler: &mut CompilationSession) -> u8 {
    if options.runtime_contracts {
        eprintln!("Native synthesis with runtime refinement contracts is not implemented");
        return 16;
    }
    // Default remains source TDSyn, not silently mapped to ordinary FIFO.
    let backend = match options
        .synthesizer
        .as_deref()
        .unwrap_or("tdsyn_enumerative")
    {
        "random_search" => OrdinaryBackend::RandomSearch,
        "enumerative" => OrdinaryBackend::Enumerative,
        "tdsyn" | "tdsyn_enumerative" => OrdinaryBackend::Tdsyn {
            random: false,
            both: true,
            lazy: options.tdsyn_lazy,
        },
        "tdsyn_random" => OrdinaryBackend::Tdsyn {
            random: true,
            both: true,
            lazy: options.tdsyn_lazy,
        },
        "tdsyn_backward" => OrdinaryBackend::Tdsyn {
            random: false,
            both: false,
            lazy: options.tdsyn_lazy,
        },
        name => {
            eprintln!("Unsupported native synthesizer: {name}");
            return 16;
        }
    };
    let budget = options.budget.clone().unwrap_or_else(|| 60.into());
    let seconds = if budget.sign() == num_bigint::Sign::Minus {
        0
    } else {
        match u64::try_from(&budget) {
            Ok(seconds) if seconds <= u64::from(u32::MAX) / 1000 => seconds,
            _ => {
                eprintln!("Native synthesis budget exceeds supported duration");
                return 16;
            }
        }
    };
    let expansion_seed = match std::env::var("AEON_SEED") {
        Ok(value) if matches!(backend, OrdinaryBackend::Tdsyn { .. }) => {
            match value.trim().parse::<num_bigint::BigInt>() {
                Ok(seed) => seed,
                Err(_) => {
                    eprintln!("Invalid AEON_SEED for native TDSyn");
                    return 16;
                }
            }
        }
        _ => 0.into(),
    };
    let solved = match synthesis_public::synthesize(
        compiler,
        out,
        SynthesisOptions {
            backend,
            seed: &options.seed,
            tdsyn_expansion_seed: &expansion_seed,
            budget: std::time::Duration::from_secs(seconds),
            timeout_ms: if matches!(backend, OrdinaryBackend::Tdsyn { .. }) {
                // Leave a distinct hard guard after the source wall budget.
                (seconds as u32)
                    .saturating_mul(1000)
                    .saturating_add(5_000)
                    .max(60_000)
            } else {
                60_000
            },
            strict_decidable: options.strict,
        },
    ) {
        Ok(solved) => solved,
        Err(SynthesisFailure::NoHoles) => {
            eprintln!("No holes to synthesize.");
            return 2;
        }
        Err(SynthesisFailure::SourceUnsupportedGoal(reason)) => {
            eprintln!("Unsupported synthesis goal: {reason}");
            return 2;
        }
        Err(SynthesisFailure::TdsynBudgetExhausted) => {
            eprintln!("TDSynSynthesizer: no valid candidate found within budget");
            return 2;
        }
        Err(SynthesisFailure::RejectedMutual { terms, reason }) => {
            eprintln!("Mutual synthesis rejected by the joint gate: {reason:?}");
            match display_synthesis_terms(&terms) {
                Ok(terms) => print_synthesis_mapping(
                    "Rejected mutual candidate holes:",
                    terms,
                    options.synthesis_json,
                ),
                Err(error) => {
                    eprintln!("Native rejected candidates cannot be lifted: {error:?}");
                    return 16;
                }
            }
            return 2;
        }
        Err(SynthesisFailure::Unfilled(holes)) => {
            let names = holes
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            eprintln!(
                "Synthesis did not find a complete solution within {budget} seconds; unfilled holes: {names}"
            );
            return 2;
        }
        Err(error) => {
            eprintln!("Native synthesis incomplete: {error:?}");
            return 16;
        }
    };
    use aeon_compiler::{lifting::lift, surface_pretty::pretty_term};
    let display = (|| {
        let terms = display_synthesis_terms(&solved.terms)?;
        Ok::<_, aeon_compiler::lifting::LiftError>((terms, lift(&solved.core)?))
    })();
    let (terms, program) = match display {
        Ok(result) => result,
        Err(error) => {
            eprintln!("Native synthesis result cannot be lifted: {error:?}");
            return 16;
        }
    };
    print_synthesis_mapping("Synthesized holes:", terms, options.synthesis_json);
    println!(
        "Synthesized:\n#str\n{program}\n#pprint\n{}",
        pretty_term(&program, true)
    );
    0
}

fn run() -> u8 {
    let options = match args() {
        Ok(Some(a)) => a,
        Ok(None) => return 0,
        Err(e) => {
            eprintln!("{e}");
            return 16;
        }
    };
    let cwd = match std::env::current_dir() {
        Ok(c) => c,
        Err(e) => {
            eprintln!("{e}");
            return 16;
        }
    };
    let paths = std::env::var_os("AEONPATH")
        .as_deref()
        .map(split_aeonpath)
        .unwrap_or_default();
    let mut compiler = match CompilationSession::new_cli(SourceSession::new(
        cwd,
        libraries(),
        paths,
        CompilationOptions::default(),
    )) {
        Ok(session) => session,
        Err(error) => {
            eprintln!("Native prelude initialization failed: {error:?}");
            return 16;
        }
    };
    if let Some(dir) = &options.cache_dir {
        match ArtifactStore::open(dir) {
            Ok(store) => compiler.attach_artifact_store(store),
            Err(e) => eprintln!("Native artifact cache unavailable; compiling source: {e}"),
        }
    }
    let out = compiler.compile_file(
        Path::new(&options.path),
        CompileOptions {
            is_main: true,
            is_main_hole: Some(!options.no_main),
            strict_decidable: options.strict,
            ..CompileOptions::default()
        },
    );
    // Source AeonDriver invokes compile_and_link: metadata is recomputed
    // from the source snapshot even for a rejected main core used by
    // tooling. Preserve the source hook error boundary; execution is gated.
    let status = if let Some(unit) = &out.unit {
        match compiler.link_unit(unit) {
            Ok(linked) => {
                let checked = report(&out, options.strict, &mut compiler);
                if checked != 0 || options.check {
                    checked
                } else if options.synthesizer.is_some()
                    || options.budget.is_some()
                    || aeon_compiler::synthesis_problem::raw_hole_targets(&linked.core)
                        .is_ok_and(|targets| !targets.is_empty())
                {
                    // The source checks absence of body targets before validating
                    // the explicit backend, even with a synthetic main tail.
                    match aeon_compiler::synthesis_problem::raw_hole_targets(&linked.core) {
                        Ok(targets) if targets.is_empty() => {
                            if options.synthesis_requested {
                                eprintln!("No holes to synthesize.");
                                2
                            } else {
                                // Source's equals-form selector alone does not
                                // count as an explicit synthesis request.
                                execute(unit, &linked, options.runtime_contracts)
                            }
                        }
                        _ => synthesize(&options, &out, &mut compiler),
                    }
                } else {
                    execute(unit, &linked, options.runtime_contracts)
                }
            }
            Err(aeon_compiler::module_link::LinkError::CoreDecorator { category, message }) => {
                print!("{}", compiler.compile_output());
                eprintln!("{category}: {message}");
                1
            }
            Err(e) => {
                print!("{}", compiler.compile_output());
                eprintln!("Native link failed: {e:?}");
                16
            }
        }
    } else {
        report(&out, options.strict, &mut compiler)
    };
    if options.cache_stats {
        if let Some(s) = compiler.artifact_stats() {
            eprintln!(
                "Native artifact cache: hits={} misses={} writes={}",
                s.hits, s.misses, s.writes
            );
        } else {
            eprintln!("Native artifact cache: disabled");
        }
    }
    status
}
fn main() -> ExitCode {
    // Large actual import spines need a bounded deliberate stack. No Python
    // runtime or external interpreter.
    match std::thread::Builder::new()
        .name("aeon-native".into())
        .stack_size(64 * 1024 * 1024)
        .spawn(run)
    {
        Ok(t) => match t.join() {
            Ok(code) => ExitCode::from(code),
            Err(_) => ExitCode::from(1),
        },
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn json_ascii_matches_source_unicode_and_control_escaping() {
        assert_eq!(
            json_ascii("é😀\u{7f}\n\"\\"),
            r#""\u00e9\ud83d\ude00\u007f\n\"\\""#
        );
    }
}
