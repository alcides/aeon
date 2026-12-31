//! Native resource observations around the actual evaluator thunk.
//! The process CPU clock is not wall time. Powercap readings are package
//! counters, not per-process energy; the fallback is explicitly a proxy.
use num_bigint::BigInt;
use std::{
    fs, io,
    path::{Path, PathBuf},
    sync::OnceLock,
};

pub const DEFAULT_POWER_W: f64 = 15.0;
const POWERCAP_ROOT: &str = "/sys/class/powercap";

#[derive(Debug)]
pub enum MeterError<E> {
    Evaluation(E),
    Unavailable(String),
    Read(io::Error),
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn process_seconds() -> io::Result<f64> {
    let mut time = std::mem::MaybeUninit::<libc::timespec>::uninit();
    // SAFETY: clock_gettime initializes the caller-owned timespec on success.
    // The pointer is non-null, aligned and valid for one timespec.
    if unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, time.as_mut_ptr()) } != 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: POSIX success guarantees the initialized value.
    let time = unsafe { time.assume_init() };
    Ok(time.tv_sec as f64 + time.tv_nsec as f64 / 1e9)
}
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn process_seconds() -> io::Result<f64> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "native process CPU clock is not ported on this platform",
    ))
}

pub fn measure_cputime<E>(thunk: impl FnOnce() -> Result<(), E>) -> Result<f64, MeterError<E>> {
    let start = process_seconds().map_err(|e| MeterError::Unavailable(e.to_string()))?;
    thunk().map_err(MeterError::Evaluation)?;
    let end = process_seconds().map_err(|e| MeterError::Unavailable(e.to_string()))?;
    Ok(end - start)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum EnergyBackend {
    Powercap,
    CpuTimeProxy,
}

fn counter_files(root: &Path) -> Vec<PathBuf> {
    // Match the source glob: only immediate intel-rapl:* zones with an
    // energy_uj entry, including directory symlinks. No recursive glob.
    let mut files: Vec<_> = fs::read_dir(root)
        .into_iter()
        .flatten()
        .filter_map(Result::ok)
        .filter(|e| e.file_name().to_string_lossy().starts_with("intel-rapl:"))
        .filter_map(|e| {
            let path = e.path().join("energy_uj");
            // Include broken symlink entries (glob lists the name, not
            // whether its eventual target is readable).
            path.symlink_metadata().is_ok().then_some(path)
        })
        .collect();
    files.sort();
    files
}

fn read_counter(path: &Path) -> io::Result<BigInt> {
    fs::read_to_string(path)?
        .trim()
        .parse::<BigInt>()
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "invalid powercap integer"))
}

pub fn select_energy_backend(root: &Path) -> EnergyBackend {
    let files = counter_files(root);
    if !files.is_empty() && files.iter().all(|p| read_counter(p).is_ok()) {
        EnergyBackend::Powercap
    } else {
        EnergyBackend::CpuTimeProxy
    }
}

pub fn default_energy_backend() -> EnergyBackend {
    static BACKEND: OnceLock<EnergyBackend> = OnceLock::new();
    *BACKEND.get_or_init(|| select_energy_backend(Path::new(POWERCAP_ROOT)))
}

/// The backend is chosen before evaluating the thunk. Once selected,
/// reenumerate the available counter paths per measurement, as Python
/// does; a later read failure is not permission to rerun the candidate.
pub fn measure_powercap<E>(
    root: &Path,
    thunk: impl FnOnce() -> Result<(), E>,
) -> Result<f64, MeterError<E>> {
    let files = counter_files(root);
    let readings = || {
        files
            .iter()
            .map(|p| read_counter(p))
            .collect::<io::Result<Vec<_>>>()
    };
    let before = readings().map_err(MeterError::Read)?;
    thunk().map_err(MeterError::Evaluation)?;
    let after = readings().map_err(MeterError::Read)?;
    let delta: BigInt = after
        .into_iter()
        .zip(before)
        .map(|(a, b)| (a - b).max(BigInt::from(0)))
        .sum();
    let delta = delta.to_string().parse::<f64>().map_err(|_| {
        MeterError::Read(io::Error::new(
            io::ErrorKind::InvalidData,
            "powercap delta overflow",
        ))
    })?;
    if !delta.is_finite() {
        return Err(MeterError::Read(io::Error::new(
            io::ErrorKind::InvalidData,
            "powercap delta overflow",
        )));
    }
    Ok(delta / 1e6)
}

pub fn measure_energy<E>(thunk: impl FnOnce() -> Result<(), E>) -> Result<f64, MeterError<E>> {
    match default_energy_backend() {
        EnergyBackend::Powercap => measure_powercap(Path::new(POWERCAP_ROOT), thunk),
        EnergyBackend::CpuTimeProxy => {
            measure_cputime(thunk).map(|seconds| seconds * DEFAULT_POWER_W)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn actual_cpu_clock_and_energy_invocation() {
        let mut calls = 0;
        let cpu = measure_cputime(|| {
            calls += 1;
            let mut x = 0u64;
            for i in 0..50_000 {
                x = std::hint::black_box(x.wrapping_add(i));
            }
            Ok::<_, ()>(())
        })
        .unwrap();
        assert_eq!(calls, 1);
        assert!(cpu.is_finite() && cpu > 0.0);
        // Original evaluation error must escape, not be scored.
        assert!(matches!(
            measure_cputime(|| Err(7)),
            Err(MeterError::Evaluation(7))
        ));
        let energy = measure_energy(|| {
            calls += 1;
            Ok::<_, ()>(())
        });
        assert_eq!(calls, 2);
        assert!(energy.unwrap().is_finite());
    }
}
