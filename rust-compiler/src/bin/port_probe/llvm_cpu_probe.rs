//! Test-only seam for actual checked source -> actual generated LLVM machine
//! code -> native evaluator result. Do not feed arbitrary IR to the engine.
use aeon_compiler::{
    compilation::{CompilationSession, CompileOptions},
    execution,
    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
    runtime::RuntimeError,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::path::PathBuf;

#[derive(Deserialize)]
pub struct Request {
    cwd: PathBuf,
    package: PathBuf,
    path: PathBuf,
    #[serde(default)]
    contracts: bool,
    #[serde(default)]
    engine_details: bool,
    #[serde(default)]
    hints: bool,
    #[serde(default)]
    shift: bool,
    #[serde(default)]
    call_range: bool,
    #[serde(default)]
    optimized_details: bool,
}
pub fn run(req: Request) -> Value {
    let mut compiler = CompilationSession::new(SourceSession::new(
        req.cwd,
        package_libraries_dir(&req.package),
        vec![],
        CompilationOptions::default(),
    ));
    let outcome = compiler.compile_file(
        &req.path,
        CompileOptions {
            is_main: true,
            ..CompileOptions::default()
        },
    );
    if !outcome.accepted() {
        return json!({"accepted":false,"errors":format!("{:?}",outcome.errors)});
    }
    let unit = outcome.unit.expect("accepted unit");
    let linked = match compiler.link_unit(&unit) {
        Ok(v) => v,
        Err(e) => return json!({"accepted":false,"link_error":format!("{e:?}")}),
    };
    let run = match execution::execute(&unit, &linked, req.contracts) {
        Ok(v) => v,
        Err(e) => return json!({"accepted":true,"prepare_error":format!("{e:?}")}),
    };
    let result = match &run.result {
        Ok(v) => json!({"value":super::runtime_probe::wire(v)}),
        Err(RuntimeError::ContractViolation(e)) => {
            json!({"error":"ContractViolationError","binding":e.binding.pretty(),"blame":e.blame.to_string()})
        }
        Err(e) => json!({"error":e.category()}),
    };
    let mut value = json!({
        "accepted":true,"compiled":run.llvm_version.is_some() && run.llvm_calls>0,
        "calls":run.llvm_calls,"result":result,
        "output":format!("{}{}",compiler.compile_output(),run.output),
    });
    if req.engine_details {
        value["engine_version"] = json!(run.llvm_version);
    }
    if req.hints {
        value["refinement_hints"] = json!(run.llvm_refinement_hints);
    }
    if req.shift {
        value["logical_shift"] = json!(run.llvm_logical_shift);
    }
    if req.call_range {
        value["call_range"] = json!(run.llvm_call_range);
    }
    if req.optimized_details {
        // Engine construction requires actual successful O3 passes and
        // a second LLVM verification before machine-code resolution.
        value["optimized_pipeline"] = json!(run.llvm_version.as_ref().map(|_| "default<O3>"));
        value["optimized_logical_shift"] = json!(run.llvm_optimized_shift);
    }
    value
}
