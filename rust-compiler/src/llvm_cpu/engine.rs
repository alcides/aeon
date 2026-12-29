//! Real LLVM 19 MCJIT seam for the compiler-generated scalar module.
//! LLVM is loaded only for a selected CPU backend. No host Python, LLVM
//! interpreter, external compiler subprocess, or user-supplied IR is used.
//! The only machine-code call is a generated, verified fixed-slot trampoline.

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod linux {
    use std::{
        cell::Cell,
        ffi::{CStr, CString, c_char, c_int, c_uint, c_void},
        path::PathBuf,
        ptr,
        sync::OnceLock,
    };

    type Ref = *mut c_void;
    type Entry = unsafe extern "C" fn(*const u64, *mut u64) -> u32;
    #[repr(C)]
    struct McjitOptions {
        opt_level: c_uint,
        code_model: c_int,
        no_frame_pointer_elim: c_int,
        enable_fast_isel: c_int,
        memory_manager: Ref,
    }

    // Function pointer types match llvmorg-19.1.7 llvm-c/{Core,Analysis,
    // IRReader,ExecutionEngine,Target}.h. IRReader.cpp at this exact
    // release takes ownership of the copied memory buffer.
    struct Api {
        _handle: usize,
        version: String,
        context_create: unsafe extern "C" fn() -> Ref,
        context_dispose: unsafe extern "C" fn(Ref),
        buffer_copy: unsafe extern "C" fn(*const c_char, usize, *const c_char) -> Ref,
        parse: unsafe extern "C" fn(Ref, Ref, *mut Ref, *mut *mut c_char) -> c_int,
        verify: unsafe extern "C" fn(Ref, c_int, *mut *mut c_char) -> c_int,
        module_dispose: unsafe extern "C" fn(Ref),
        message_dispose: unsafe extern "C" fn(*mut c_char),
        default_triple: unsafe extern "C" fn() -> *mut c_char,
        module_set_triple: unsafe extern "C" fn(Ref, *const c_char),
        init_options: unsafe extern "C" fn(*mut McjitOptions, usize),
        create_engine: unsafe extern "C" fn(
            *mut Ref,
            Ref,
            *mut McjitOptions,
            usize,
            *mut *mut c_char,
        ) -> c_int,
        engine_dispose: unsafe extern "C" fn(Ref),
        get_address: unsafe extern "C" fn(Ref, *const c_char) -> u64,
    }

    static API: OnceLock<Result<Api, String>> = OnceLock::new();

    fn load_api() -> Result<Api, String> {
        let paths = if let Some(path) = std::env::var_os("AEON_NATIVE_LLVM_LIBRARY") {
            let path = PathBuf::from(path);
            if !path.is_absolute() {
                return Err(
                    "AEON_NATIVE_LLVM_LIBRARY must be an absolute LLVM 19 library path".into(),
                );
            }
            vec![path]
        } else {
            [
                "/usr/lib/x86_64-linux-gnu/libLLVM.so.19.1",
                "/usr/lib/x86_64-linux-gnu/libLLVM-19.so.1",
                "/lib/x86_64-linux-gnu/libLLVM.so.19.1",
                "/lib/x86_64-linux-gnu/libLLVM-19.so.1",
                "/usr/lib/llvm-19/lib/libLLVM.so.19.1",
                "/usr/lib/llvm-19/lib/libLLVM-19.so.1",
            ]
            .into_iter()
            .map(PathBuf::from)
            .collect()
        };
        let path = paths.into_iter().find(|p| p.is_file()).ok_or(
            "LLVM 19 shared library not found; install libllvm19 or set AEON_NATIVE_LLVM_LIBRARY",
        )?;
        let path = CString::new(path.as_os_str().as_encoded_bytes())
            .map_err(|_| "invalid LLVM library path")?;
        // SAFETY: absolute caller-configured or known system library path;
        // source programs cannot choose or load a shared library. Every
        // required symbol is checked, and version precedes ABI-specific use.
        let handle = unsafe { libc::dlopen(path.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
        if handle.is_null() {
            return Err("Unable to load LLVM 19 shared library".into());
        }
        // Keep initialized LLVM resident for process lifetime. Its JIT and
        // static target registries must outlive all execution engines.
        macro_rules! sym {
            ($name:literal, $ty:ty) => {{
                let name = concat!($name, "\0");
                // SAFETY: valid dlopen handle and NUL-terminated static
                // strings. Function-pointer cast checked against LLVM19 C
                // declarations (ABI version is validated below).
                let ptr = unsafe { libc::dlsym(handle, name.as_ptr().cast()) };
                if ptr.is_null() {
                    return Err(format!("LLVM 19 missing symbol {}", $name));
                }
                // SAFETY: LLVM C API symbol has this exact function ABI.
                unsafe { std::mem::transmute::<*mut c_void, $ty>(ptr) }
            }};
        }
        let version = sym!(
            "LLVMGetVersion",
            unsafe extern "C" fn(*mut c_uint, *mut c_uint, *mut c_uint)
        );
        let (mut major, mut minor, mut patch) = (0, 0, 0);
        // SAFETY: LLVMGetVersion writes three unsigned integer slots.
        unsafe { version(&mut major, &mut minor, &mut patch) };
        if major != 19 || minor != 1 {
            return Err(format!(
                "Unsupported LLVM ABI {major}.{minor}.{patch}; expected 19.1"
            ));
        }
        let api = Api {
            _handle: handle as usize,
            version: format!("{major}.{minor}.{patch}"),
            context_create: sym!("LLVMContextCreate", unsafe extern "C" fn() -> Ref),
            context_dispose: sym!("LLVMContextDispose", unsafe extern "C" fn(Ref)),
            buffer_copy: sym!(
                "LLVMCreateMemoryBufferWithMemoryRangeCopy",
                unsafe extern "C" fn(*const c_char, usize, *const c_char) -> Ref
            ),
            parse: sym!(
                "LLVMParseIRInContext",
                unsafe extern "C" fn(Ref, Ref, *mut Ref, *mut *mut c_char) -> c_int
            ),
            verify: sym!(
                "LLVMVerifyModule",
                unsafe extern "C" fn(Ref, c_int, *mut *mut c_char) -> c_int
            ),
            module_dispose: sym!("LLVMDisposeModule", unsafe extern "C" fn(Ref)),
            message_dispose: sym!("LLVMDisposeMessage", unsafe extern "C" fn(*mut c_char)),
            default_triple: sym!(
                "LLVMGetDefaultTargetTriple",
                unsafe extern "C" fn() -> *mut c_char
            ),
            module_set_triple: sym!("LLVMSetTarget", unsafe extern "C" fn(Ref, *const c_char)),
            init_options: sym!(
                "LLVMInitializeMCJITCompilerOptions",
                unsafe extern "C" fn(*mut McjitOptions, usize)
            ),
            create_engine: sym!(
                "LLVMCreateMCJITCompilerForModule",
                unsafe extern "C" fn(
                    *mut Ref,
                    Ref,
                    *mut McjitOptions,
                    usize,
                    *mut *mut c_char,
                ) -> c_int
            ),
            engine_dispose: sym!("LLVMDisposeExecutionEngine", unsafe extern "C" fn(Ref)),
            get_address: sym!(
                "LLVMGetFunctionAddress",
                unsafe extern "C" fn(Ref, *const c_char) -> u64
            ),
        };
        let link = sym!("LLVMLinkInMCJIT", unsafe extern "C" fn());
        let target_info = sym!("LLVMInitializeX86TargetInfo", unsafe extern "C" fn());
        let target = sym!("LLVMInitializeX86Target", unsafe extern "C" fn());
        let target_mc = sym!("LLVMInitializeX86TargetMC", unsafe extern "C" fn());
        let asm_printer = sym!("LLVMInitializeX86AsmPrinter", unsafe extern "C" fn());
        // SAFETY: one-time global initialization in OnceLock, on actual x86_64
        // host. No user-supplied target triple or arbitrary external IR.
        unsafe {
            link();
            target_info();
            target();
            target_mc();
            asm_printer();
        }
        Ok(api)
    }

    fn api() -> Result<&'static Api, String> {
        API.get_or_init(load_api).as_ref().map_err(Clone::clone)
    }

    fn take_message(api: &Api, message: *mut c_char) -> String {
        if message.is_null() {
            return String::new();
        }
        // SAFETY: LLVM returned its own NUL-terminated, allocated message.
        unsafe {
            let text = CStr::from_ptr(message).to_string_lossy().into_owned();
            (api.message_dispose)(message);
            text
        }
    }

    pub(in crate::llvm_cpu) struct Engine {
        api: &'static Api,
        context: Ref,
        engine: Ref,
        entries: Vec<(Entry, usize)>,
        calls: Cell<usize>,
    }
    impl std::fmt::Debug for Engine {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.debug_struct("LLVM MCJIT")
                .field("version", &self.api.version)
                .field("entries", &self.entries.len())
                .finish()
        }
    }
    impl Drop for Engine {
        fn drop(&mut self) {
            // SAFETY: context and execution engine are exclusively owned,
            // cells in generated module live only until engine disposal.
            unsafe {
                (self.api.engine_dispose)(self.engine);
                (self.api.context_dispose)(self.context);
            }
        }
    }
    impl Engine {
        pub(in crate::llvm_cpu) fn compile(ir: &str, arities: &[usize]) -> Result<Self, String> {
            let api = api()?;
            // SAFETY: LLVM owns the copied IR, parse consumes its buffer;
            // this method is private to the typed scalar IR generator.
            unsafe {
                let context = (api.context_create)();
                if context.is_null() {
                    return Err("LLVM context allocation failed".into());
                }
                let buffer =
                    (api.buffer_copy)(ir.as_ptr().cast(), ir.len(), c"aeon-native-cpu".as_ptr());
                if buffer.is_null() {
                    (api.context_dispose)(context);
                    return Err("LLVM memory buffer allocation failed".into());
                }
                let mut module = ptr::null_mut();
                let mut message = ptr::null_mut();
                let parsed = (api.parse)(context, buffer, &mut module, &mut message);
                let error = take_message(api, message);
                if parsed != 0 || module.is_null() {
                    (api.context_dispose)(context);
                    return Err(format!("LLVM IR parse: {error}"));
                }
                let triple = (api.default_triple)();
                if triple.is_null() {
                    (api.module_dispose)(module);
                    (api.context_dispose)(context);
                    return Err("LLVM native target triple unavailable".into());
                }
                (api.module_set_triple)(module, triple);
                (api.message_dispose)(triple);
                message = ptr::null_mut();
                // LLVMReturnStatusAction=2. Never allow verifier abort.
                let verified = (api.verify)(module, 2, &mut message);
                let error = take_message(api, message);
                if verified != 0 {
                    (api.module_dispose)(module);
                    (api.context_dispose)(context);
                    return Err(format!("LLVM IR verification: {error}"));
                }
                let mut options = std::mem::MaybeUninit::<McjitOptions>::uninit();
                (api.init_options)(options.as_mut_ptr(), std::mem::size_of::<McjitOptions>());
                let mut options = options.assume_init();
                options.opt_level = 3;
                let mut engine = ptr::null_mut();
                message = ptr::null_mut();
                // LLVM19 takes module ownership in the MCJIT builder,
                // including a builder failure; options layout is the
                // checked ABI for LLVM19.1 on x86_64.
                let made = (api.create_engine)(
                    &mut engine,
                    module,
                    &mut options,
                    std::mem::size_of::<McjitOptions>(),
                    &mut message,
                );
                let error = take_message(api, message);
                if made != 0 || engine.is_null() {
                    (api.context_dispose)(context);
                    return Err(format!("LLVM MCJIT preparation: {error}"));
                }
                let mut result = Self {
                    api,
                    context,
                    engine,
                    entries: vec![],
                    calls: Cell::new(0),
                };
                for (i, &arity) in arities.iter().enumerate() {
                    let name =
                        CString::new(format!("aeon_entry_{i}")).expect("generated trampoline name");
                    let address = (api.get_address)(engine, name.as_ptr());
                    if address == 0 {
                        return Err(format!("LLVM MCJIT missing generated entry {i}"));
                    }
                    // SAFETY: all entries generated by this backend have
                    // exactly the fixed ABI Entry. IR verified by LLVM,
                    // machine code and context owned by result.
                    let entry = std::mem::transmute::<usize, Entry>(address as usize);
                    result.entries.push((entry, arity));
                }
                Ok(result)
            }
        }
        pub(in crate::llvm_cpu) fn call(
            &self,
            index: usize,
            args: &[u64],
        ) -> Result<(u32, u64), String> {
            let (entry, arity) = self.entries.get(index).ok_or("unknown LLVM entry")?;
            if args.len() != *arity {
                return Err("LLVM trampoline argument arity mismatch".into());
            }
            let mut out = 0u64;
            // SAFETY: generated verified entry has fixed slot ABI; the
            // input slice holds exactly the required number of u64 values
            // and output is one aligned valid slot. No arbitrary pointer
            // from source reaches the JIT. Machine code lives in self.
            self.calls.set(self.calls.get().saturating_add(1));
            let status = unsafe { entry(args.as_ptr(), &mut out) };
            Ok((status, out))
        }
        pub(in crate::llvm_cpu) fn calls(&self) -> usize {
            self.calls.get()
        }
        pub(in crate::llvm_cpu) fn version(&self) -> &str {
            &self.api.version
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) use linux::Engine;

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
#[derive(Debug)]
pub(super) struct Engine;
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
impl Engine {
    pub(super) fn compile(_: &str, _: &[usize]) -> Result<Self, String> {
        Err("Native LLVM scalar JIT currently requires Linux x86_64 LLVM 19.1".into())
    }
    pub(super) fn call(&self, _: usize, _: &[u64]) -> Result<(u32, u64), String> {
        Err("Native LLVM unavailable".into())
    }
    pub(super) fn calls(&self) -> usize {
        0
    }
    pub(in crate::llvm_cpu) fn version(&self) -> &str {
        "unavailable"
    }
}
