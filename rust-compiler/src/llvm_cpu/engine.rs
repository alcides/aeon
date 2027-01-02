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
    type Entry = unsafe extern "C" fn(*const u64, *mut u64, *mut u32, u64) -> u32;
    #[repr(C)]
    struct McjitOptions {
        opt_level: c_uint,
        code_model: c_int,
        no_frame_pointer_elim: c_int,
        enable_fast_isel: c_int,
        memory_manager: Ref,
    }

    // Function pointer types match llvmorg-19.1.7 llvm-c/{Core,Analysis,
    // IRReader,ExecutionEngine,Target,TargetMachine,Transforms/PassBuilder,Error}.h. IRReader.cpp at this exact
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
        target_from_triple:
            unsafe extern "C" fn(*const c_char, *mut Ref, *mut *mut c_char) -> c_int,
        create_target_machine: unsafe extern "C" fn(
            Ref,
            *const c_char,
            *const c_char,
            *const c_char,
            c_int,
            c_int,
            c_int,
        ) -> Ref,
        dispose_target_machine: unsafe extern "C" fn(Ref),
        create_layout: unsafe extern "C" fn(Ref) -> Ref,
        set_layout: unsafe extern "C" fn(Ref, Ref),
        dispose_layout: unsafe extern "C" fn(Ref),
        create_pass_options: unsafe extern "C" fn() -> Ref,
        dispose_pass_options: unsafe extern "C" fn(Ref),
        run_passes: unsafe extern "C" fn(Ref, *const c_char, Ref, Ref) -> Ref,
        error_message: unsafe extern "C" fn(Ref) -> *mut c_char,
        dispose_error_message: unsafe extern "C" fn(*mut c_char),
        print_module: unsafe extern "C" fn(Ref) -> *mut c_char,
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
            target_from_triple: sym!(
                "LLVMGetTargetFromTriple",
                unsafe extern "C" fn(*const c_char, *mut Ref, *mut *mut c_char) -> c_int
            ),
            create_target_machine: sym!(
                "LLVMCreateTargetMachine",
                unsafe extern "C" fn(
                    Ref,
                    *const c_char,
                    *const c_char,
                    *const c_char,
                    c_int,
                    c_int,
                    c_int,
                ) -> Ref
            ),
            dispose_target_machine: sym!("LLVMDisposeTargetMachine", unsafe extern "C" fn(Ref)),
            create_layout: sym!(
                "LLVMCreateTargetDataLayout",
                unsafe extern "C" fn(Ref) -> Ref
            ),
            set_layout: sym!("LLVMSetModuleDataLayout", unsafe extern "C" fn(Ref, Ref)),
            dispose_layout: sym!("LLVMDisposeTargetData", unsafe extern "C" fn(Ref)),
            create_pass_options: sym!(
                "LLVMCreatePassBuilderOptions",
                unsafe extern "C" fn() -> Ref
            ),
            dispose_pass_options: sym!("LLVMDisposePassBuilderOptions", unsafe extern "C" fn(Ref)),
            run_passes: sym!(
                "LLVMRunPasses",
                unsafe extern "C" fn(Ref, *const c_char, Ref, Ref) -> Ref
            ),
            error_message: sym!(
                "LLVMGetErrorMessage",
                unsafe extern "C" fn(Ref) -> *mut c_char
            ),
            dispose_error_message: sym!(
                "LLVMDisposeErrorMessage",
                unsafe extern "C" fn(*mut c_char)
            ),
            print_module: sym!(
                "LLVMPrintModuleToString",
                unsafe extern "C" fn(Ref) -> *mut c_char
            ),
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

    /// Actual new-pass-manager O3 module pipeline corresponding to
    /// optimize_module in the source CPU executor. LLVM19's target and
    /// module layout are established before optimization, and every
    /// owned C API object is disposed on all paths.
    fn optimize(api: &Api, module: Ref, triple: *const c_char) -> Result<bool, String> {
        // SAFETY: module is a live verified compiler-generated module and
        // triple a live LLVM-allocated C string. LLVM19 headers specify
        // the enum values: Aggressive=3, RelocDefault=0, JITDefault=1.
        unsafe {
            let mut target = ptr::null_mut();
            let mut message = ptr::null_mut();
            let failed = (api.target_from_triple)(triple, &mut target, &mut message);
            let detail = take_message(api, message);
            if failed != 0 || target.is_null() {
                return Err(format!("LLVM optimizer target: {detail}"));
            }
            let tm =
                (api.create_target_machine)(target, triple, c"".as_ptr(), c"".as_ptr(), 3, 0, 1);
            if tm.is_null() {
                return Err("LLVM optimizer target machine unavailable".into());
            }
            let layout = (api.create_layout)(tm);
            if layout.is_null() {
                (api.dispose_target_machine)(tm);
                return Err("LLVM optimizer data layout unavailable".into());
            }
            // Target.cpp (llvmorg-19.1.7) copies DataLayout into the
            // module, so this temporary target-data handle is disposable.
            (api.set_layout)(module, layout);
            (api.dispose_layout)(layout);
            let opts = (api.create_pass_options)();
            if opts.is_null() {
                (api.dispose_target_machine)(tm);
                return Err("LLVM optimizer pass options unavailable".into());
            }
            let error = (api.run_passes)(module, c"default<O3>".as_ptr(), tm, opts);
            (api.dispose_pass_options)(opts);
            (api.dispose_target_machine)(tm);
            if !error.is_null() {
                // LLVMGetErrorMessage consumes LLVMErrorRef; its string
                // has a different disposer from LLVMDisposeMessage.
                let message = (api.error_message)(error);
                if message.is_null() {
                    return Err("LLVM O3 pipeline failed".into());
                }
                let detail = CStr::from_ptr(message).to_string_lossy().into_owned();
                (api.dispose_error_message)(message);
                return Err(format!("LLVM O3 pipeline: {detail}"));
            }
            message = ptr::null_mut();
            let verified = (api.verify)(module, 2, &mut message);
            let detail = take_message(api, message);
            if verified != 0 {
                return Err(format!("LLVM optimized IR verification: {detail}"));
            }
            // Read only the actual post-pass module for the diagnostic.
            // No optimized code is reparsed, fabricated, or substituted.
            let text = (api.print_module)(module);
            if text.is_null() {
                return Err("LLVM optimized IR diagnostic unavailable".into());
            }
            let text_bytes = CStr::from_ptr(text).to_bytes();
            let shifted = text_bytes.windows(b"lshr i".len()).any(|x| x == b"lshr i");
            (api.message_dispose)(text);
            Ok(shifted)
        }
    }

    pub(in crate::llvm_cpu) struct Engine {
        api: &'static Api,
        context: Ref,
        engine: Ref,
        entries: Vec<(Entry, usize)>,
        calls: Cell<usize>,
        optimized_shift: bool,
    }
    impl std::fmt::Debug for Engine {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.debug_struct("LLVM MCJIT")
                .field("version", &self.api.version)
                .field("entries", &self.entries.len())
                .field("optimized_shift", &self.optimized_shift)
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
            // this method is private to the typed CPU IR generator.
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
                message = ptr::null_mut();
                // LLVMReturnStatusAction=2. Never allow verifier abort.
                let verified = (api.verify)(module, 2, &mut message);
                let error = take_message(api, message);
                if verified != 0 {
                    (api.message_dispose)(triple);
                    (api.module_dispose)(module);
                    (api.context_dispose)(context);
                    return Err(format!("LLVM IR verification: {error}"));
                }
                let optimized = optimize(api, module, triple);
                (api.message_dispose)(triple);
                let optimized_shift = match optimized {
                    Ok(shift) => shift,
                    Err(error) => {
                        (api.module_dispose)(module);
                        (api.context_dispose)(context);
                        return Err(error);
                    }
                };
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
                    optimized_shift,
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
        /// Safety: for entries containing Array slots, all pointer/extent
        /// pairs must designate live, writable, correctly aligned buffers
        /// of the declared element type, exclusively staged for this call.
        /// Scalar-only entries have no additional pointer requirements.
        pub(in crate::llvm_cpu) unsafe fn call(
            &self,
            index: usize,
            args: &[u64],
            arena: &mut [u32],
        ) -> Result<(u32, [u64; 3]), String> {
            let (entry, arity) = self.entries.get(index).ok_or("unknown LLVM entry")?;
            if args.len() != *arity {
                return Err("LLVM trampoline argument arity mismatch".into());
            }
            let mut out = [0u64; 3];
            // SAFETY: generated verified entry has fixed slot ABI; the
            // input slice holds exactly the required number of u64 values
            // and output holds three aligned valid slots. The arena is
            // exclusively borrowed and initialized for the whole call.
            // The caller establishes array buffer validity; no arbitrary
            // pointer from source reaches the JIT. Machine code lives in self.
            self.calls.set(self.calls.get().saturating_add(1));
            let status = unsafe {
                entry(
                    args.as_ptr(),
                    out.as_mut_ptr(),
                    arena.as_mut_ptr(),
                    arena.len() as u64,
                )
            };
            Ok((status, out))
        }
        pub(in crate::llvm_cpu) fn calls(&self) -> usize {
            self.calls.get()
        }
        pub(in crate::llvm_cpu) fn version(&self) -> &str {
            &self.api.version
        }
        pub(in crate::llvm_cpu) fn optimized_shift(&self) -> bool {
            self.optimized_shift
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
    pub(super) unsafe fn call(
        &self,
        _: usize,
        _: &[u64],
        _: &mut [u32],
    ) -> Result<(u32, [u64; 3]), String> {
        Err("Native LLVM unavailable".into())
    }
    pub(super) fn calls(&self) -> usize {
        0
    }
    pub(in crate::llvm_cpu) fn version(&self) -> &str {
        "unavailable"
    }
    pub(in crate::llvm_cpu) fn optimized_shift(&self) -> bool {
        false
    }
}
