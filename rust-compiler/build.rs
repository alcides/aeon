//! Native build identity for the versioned artifact cache. Rebuilding with
//! a changed compiler implementation, grammar table, dependency lock or
//! toolchain/target configuration cannot silently reuse the old artifacts.
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

fn files(path: &Path, result: &mut Vec<PathBuf>) {
    let kind = fs::symlink_metadata(path)
        .expect("native source metadata")
        .file_type();
    if kind.is_dir() {
        for entry in fs::read_dir(path).expect("native source directory") {
            files(&entry.expect("native source entry").path(), result);
        }
    } else if kind.is_file() {
        result.push(path.to_path_buf());
    } else {
        panic!(
            "native source fingerprint requires a regular file or directory: {}",
            path.display()
        );
    }
}

fn frame(hasher: &mut Sha256, data: &[u8]) {
    hasher.update((data.len() as u64).to_be_bytes());
    hasher.update(data);
}

fn main() {
    println!("cargo:rerun-if-changed=src");
    println!("cargo:rerun-if-env-changed=CARGO_ENCODED_RUSTFLAGS");
    println!("cargo:rerun-if-env-changed=Z3_SYS_Z3_VERSION");
    let mut paths = vec![
        PathBuf::from("build.rs"),
        PathBuf::from("Cargo.toml"),
        PathBuf::from("Cargo.lock"),
    ];
    files(Path::new("src"), &mut paths);
    paths.sort();
    let mut hasher = Sha256::new();
    for path in paths {
        let name = path.to_str().expect("native source paths are UTF-8");
        println!("cargo:rerun-if-changed={name}");
        frame(&mut hasher, name.as_bytes());
        frame(&mut hasher, &fs::read(path).expect("native build input"));
    }
    // Cargo sets the target/profile/feature environment for this build.
    // Include explicit code-generation flags and solver version override.
    let mut values: Vec<_> = env::vars_os()
        .filter(|(k, _)| {
            k.to_str().is_some_and(|k| {
                k.starts_with("CARGO_FEATURE_")
                    || k.starts_with("CARGO_CFG_")
                    || matches!(
                        k,
                        "TARGET"
                            | "HOST"
                            | "PROFILE"
                            | "OPT_LEVEL"
                            | "DEBUG"
                            | "CARGO_ENCODED_RUSTFLAGS"
                            | "Z3_SYS_Z3_VERSION"
                    )
            })
        })
        .collect();
    values.sort();
    for (name, value) in values {
        frame(&mut hasher, name.as_encoded_bytes());
        frame(&mut hasher, value.as_encoded_bytes());
    }
    let rustc = Command::new(env::var_os("RUSTC").expect("Cargo rustc"))
        .args(["--version", "--verbose"])
        .output()
        .expect("rustc version");
    assert!(rustc.status.success(), "rustc version unavailable");
    frame(&mut hasher, &rustc.stdout);
    let digest: String = hasher
        .finalize()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    println!("cargo:rustc-env=AEON_NATIVE_BUILD_ID={digest}");
}
