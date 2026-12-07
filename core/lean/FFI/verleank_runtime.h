/*
 * verleank Minimal Single-`bytes` CPython C-API (`<Python.h>`) <-> Lean 4.36.0 Runtime
 *
 * The entire C FFI Trusted Computing Base for user projects (~45 lines of C):
 * initializes a Lean 4.36.0 module under the GIL (`verleank_init_lean_module`) and
 * bridges a single `PyBytes <-> Lean ByteArray` boundary (`verleank_call_bytes`).
 * All typed marshaling and precondition checking lives in Lean (`FFI.Codec` +
 * `FFIExports.lean` with kernel-checked round-trip and soundness proofs) and the
 * generated Python facade (`<pkg>_ffi.py`).
 */

#ifndef VERLEANK_FFI_RUNTIME_H
#define VERLEANK_FFI_RUNTIME_H

#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include <lean/lean.h>
#include <stddef.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

extern void lean_initialize_runtime_module(void);

/* Idempotent Lean module initialization (Lean 4.36.0 1-arg initializer ABI). */
static inline int verleank_init_lean_module(
    int *initialized_flag,
    lean_object *(*module_init_fn)(uint8_t)
) {
    if (*initialized_flag) {
        return 0;
    }
    lean_initialize_runtime_module();
    lean_object *res = module_init_fn(1);
    if (lean_io_result_is_error(res)) {
        lean_dec_ref(res);
        PyErr_SetString(PyExc_RuntimeError, "Failed to initialize Lean 4.36.0 FFI module");
        return -1;
    }
    lean_dec_ref(res);
    lean_io_mark_end_initialization();
    *initialized_flag = 1;
    return 0;
}

/* Single `bytes` ABI call: copies `PyBytes` into an owned Lean `ByteArray`,
 * invokes `lean_fn : ByteArray -> ByteArray`, and copies the returned `ByteArray`
 * back into a fresh `PyBytes` object before releasing the Lean buffer. */
static inline PyObject *verleank_call_bytes(
    lean_obj_res (*lean_fn)(lean_obj_arg),
    PyObject *arg
) {
    char *buf = NULL;
    Py_ssize_t len = 0;
    if (PyBytes_AsStringAndSize(arg, &buf, &len) < 0) {
        return NULL;
    }
    lean_object *in = lean_alloc_sarray(1, (size_t)len, (size_t)len);
    if (len > 0) {
        memcpy(lean_sarray_cptr(in), buf, (size_t)len);
    }
    lean_object *out = lean_fn(in);
    size_t out_len = lean_sarray_size(out);
    PyObject *res = PyBytes_FromStringAndSize(
        (const char *)lean_sarray_cptr(out), (Py_ssize_t)out_len
    );
    lean_dec(out);
    return res;
}

#ifdef __cplusplus
}
#endif

#endif /* VERLEANK_FFI_RUNTIME_H */
