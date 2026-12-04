/*
 * verleank Lean 4.36.0 C FFI Runtime & Refcount-Safe Marshaling Helpers
 *
 * Bridges Lean 4.36.0 `@[export]` symbols to a minimal C ABI consumable by
 * Python `ctypes` / C callers without leaking Lean heap objects or C buffers.
 */

#ifndef VERLEANK_FFI_RUNTIME_H
#define VERLEANK_FFI_RUNTIME_H

#include <lean/lean.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Lean 4.36.0 runtime and module-import entry points. */
extern void lean_initialize_runtime_module(void);
extern lean_obj_res initialize_Lean_ImportingFlag(uint8_t builtin);
extern lean_obj_res lean_set_initializing(uint8_t importing);

/* Error codes matching `PyCompat.PyError` constructor tags + 1 */
#define VERLEANK_OK            0
#define VERLEANK_ERR_INDEX     1  /* PyError.indexError        -> Python IndexError        */
#define VERLEANK_ERR_ZERO_DIV  2  /* PyError.zeroDivisionError -> Python ZeroDivisionError */
#define VERLEANK_ERR_VALUE     3  /* PyError.valueError        -> Python ValueError        */
#define VERLEANK_ERR_KEY       4  /* PyError.keyError          -> Python KeyError          */
#define VERLEANK_ERR_INIT      5  /* Lean runtime init failure -> Python RuntimeError      */
#define VERLEANK_ERR_OOM       6  /* Out of memory             -> Python MemoryError       */

/* Idempotent Lean module initialization (Lean 4.36.0 1-arg initializer ABI). */
static inline int verleank_init_lean_module(
    int *initialized_flag,
    lean_object *(*module_init_fn)(uint8_t)
) {
    if (*initialized_flag) {
        return VERLEANK_OK;
    }
    lean_initialize_runtime_module();
    lean_object *res = module_init_fn(1);
    if (lean_io_result_is_error(res)) {
        lean_dec_ref(res);
        return VERLEANK_ERR_INIT;
    }
    lean_dec_ref(res);
    lean_io_mark_end_initialization();
    *initialized_flag = 1;
    return VERLEANK_OK;
}

/* Modules importing the Lean library may register options after another FFI
 * module has ended startup. Hold Lean's importing flag during initialization. */
static inline int verleank_init_lean_importing_module(
    int *initialized_flag,
    lean_object *(*module_init_fn)(uint8_t)
) {
    if (*initialized_flag) {
        return VERLEANK_OK;
    }
    lean_initialize_runtime_module();
    lean_obj_res res = initialize_Lean_ImportingFlag(1);
    if (lean_io_result_is_error(res)) {
        lean_dec_ref(res);
        return VERLEANK_ERR_INIT;
    }
    lean_dec_ref(res);

    lean_dec(lean_set_initializing(1));
    int status = verleank_init_lean_module(initialized_flag, module_init_fn);
    lean_dec(lean_set_initializing(0));
    return status;
}

/* Convert a C `int64_t` slice into a fresh owned Lean `Array Int` (refcount = 1). */
static inline lean_obj_res verleank_array_int_from_i64(const int64_t *data, size_t len) {
    lean_object *arr = lean_alloc_array(len, len);
    for (size_t i = 0; i < len; ++i) {
        lean_array_set_core(arr, i, lean_int64_to_int(data[i]));
    }
    return arr;
}

/* Convert a C `uint64_t` slice into a fresh owned Lean `Array Nat` (refcount = 1). */
static inline lean_obj_res verleank_array_nat_from_u64(const uint64_t *data, size_t len) {
    lean_object *arr = lean_alloc_array(len, len);
    for (size_t i = 0; i < len; ++i) {
        lean_array_set_core(arr, i, lean_uint64_to_nat(data[i]));
    }
    return arr;
}

/*
 * Convert a CSR adjacency list (`offsets` of length `num_verts + 1`, `edges` of length
 * `offsets[num_verts]`) into a fresh owned Lean `Array (Array Nat)`.
 */
static inline lean_obj_res verleank_graph_adj_from_csr(
    const uint64_t *offsets,
    size_t num_verts,
    const uint64_t *edges
) {
    lean_object *adj = lean_alloc_array(num_verts, num_verts);
    for (size_t u = 0; u < num_verts; ++u) {
        uint64_t start = offsets[u];
        uint64_t end = offsets[u + 1];
        size_t deg = (end >= start) ? (size_t)(end - start) : 0;
        lean_object *row = lean_alloc_array(deg, deg);
        for (size_t j = 0; j < deg; ++j) {
            lean_array_set_core(row, j, lean_uint64_to_nat(edges[start + j]));
        }
        lean_array_set_core(adj, u, row);
    }
    return adj;
}

/*
 * Copy an owned Lean `Array Int` into a newly `malloc`-allocated `int64_t` buffer and
 * decrement the Lean array's reference count. Caller frees `*out_data` via `verleank_free_i64_buf`.
 */
static inline int verleank_array_int_to_i64(
    lean_obj_arg arr,
    int64_t **out_data,
    size_t *out_len
) {
    size_t n = lean_array_size(arr);
    *out_len = n;
    if (n == 0) {
        *out_data = NULL;
        lean_dec(arr);
        return VERLEANK_OK;
    }
    int64_t *buf = (int64_t *)malloc(n * sizeof(int64_t));
    if (buf == NULL) {
        lean_dec(arr);
        *out_data = NULL;
        *out_len = 0;
        return VERLEANK_ERR_OOM;
    }
    for (size_t i = 0; i < n; ++i) {
        b_lean_obj_res elem = lean_array_uget_borrowed(arr, i);
        buf[i] = (int64_t)lean_int64_of_int(elem);
    }
    lean_dec(arr);
    *out_data = buf;
    return VERLEANK_OK;
}

/* Copy an owned Lean `Array Nat` into a `malloc`-allocated `uint64_t` buffer. */
static inline int verleank_array_nat_to_u64(
    lean_obj_arg arr,
    uint64_t **out_data,
    size_t *out_len
) {
    size_t n = lean_array_size(arr);
    *out_len = n;
    if (n == 0) {
        *out_data = NULL;
        lean_dec(arr);
        return VERLEANK_OK;
    }
    uint64_t *buf = (uint64_t *)malloc(n * sizeof(uint64_t));
    if (buf == NULL) {
        lean_dec(arr);
        *out_data = NULL;
        *out_len = 0;
        return VERLEANK_ERR_OOM;
    }
    for (size_t i = 0; i < n; ++i) {
        b_lean_obj_res elem = lean_array_uget_borrowed(arr, i);
        buf[i] = lean_uint64_of_nat(elem);
    }
    lean_dec(arr);
    *out_data = buf;
    return VERLEANK_OK;
}

/* Copy an owned Lean `String` into a newly `malloc`-allocated NUL-terminated UTF-8 string. */
static inline int verleank_string_to_cstr(lean_obj_arg s, char **out_str) {
    const char *src = lean_string_cstr(s);
    size_t sz = lean_string_size(s); /* includes trailing NUL */
    char *buf = (char *)malloc(sz);
    if (buf == NULL) {
        lean_dec(s);
        *out_str = NULL;
        return VERLEANK_ERR_OOM;
    }
    memcpy(buf, src, sz);
    lean_dec(s);
    *out_str = buf;
    return VERLEANK_OK;
}

/* Unpack owned Lean `Option Int` into `out_is_some` + `out_val` and release `opt`. */
static inline void verleank_option_int_to_i64(
    lean_obj_arg opt,
    int8_t *out_is_some,
    int64_t *out_val
) {
    if (lean_is_scalar(opt)) {
        *out_is_some = 0;
        *out_val = 0;
    } else {
        *out_is_some = 1;
        *out_val = (int64_t)lean_int64_of_int(lean_ctor_get(opt, 0));
        lean_dec_ref(opt);
    }
}

/* Unpack owned Lean `Option Nat` into `out_is_some` + `out_val` and release `opt`. */
static inline void verleank_option_nat_to_u64(
    lean_obj_arg opt,
    int8_t *out_is_some,
    uint64_t *out_val
) {
    if (lean_is_scalar(opt)) {
        *out_is_some = 0;
        *out_val = 0;
    } else {
        *out_is_some = 1;
        *out_val = lean_uint64_of_nat(lean_ctor_get(opt, 0));
        lean_dec_ref(opt);
    }
}

/* Decode a `PyCompat.PyError` scalar tag into an `VERLEANK_ERR_*` code. */
static inline int verleank_decode_pyerror(b_lean_obj_arg err) {
    unsigned tag = lean_obj_tag(err);
    switch (tag) {
        case 0: return VERLEANK_ERR_INDEX;
        case 1: return VERLEANK_ERR_ZERO_DIV;
        case 2: return VERLEANK_ERR_VALUE;
        case 3: return VERLEANK_ERR_KEY;
        default: return VERLEANK_ERR_VALUE;
    }
}

/*
 * Unpack an owned Lean `Except PyError α`.
 * Returns `VERLEANK_OK` and sets `*out_val` (owned, incremented) on `.ok`, or returns
 * `VERLEANK_ERR_*` and sets `*out_val = NULL` on `.error`. Always decrements `exc`.
 */
static inline int verleank_unpack_except(lean_obj_arg exc, lean_obj_res *out_val) {
    if (lean_obj_tag(exc) == 0) {
        int code = verleank_decode_pyerror(lean_ctor_get(exc, 0));
        lean_dec(exc);
        *out_val = NULL;
        return code;
    }
    lean_object *v = lean_ctor_get(exc, 0);
    lean_inc(v);
    lean_dec(exc);
    *out_val = v;
    return VERLEANK_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* VERLEANK_FFI_RUNTIME_H */
