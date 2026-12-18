/* SPDX-License-Identifier: Apache-2.0
 * Headerless freestanding C99 exact-integer kernels for Jubilee AI D04 ARGUS.
 *
 * Requires ZERO standard library headers (<stdint.h>, <stddef.h>, etc.).
 * Caller owns aligned native-endian arrays, checks extents, and passes
 * n * d elements with 1 <= d <= 4096 and n <= 10000000. No vector aliasing.
 */

typedef short i16;
typedef int i32;
typedef long long i64;
typedef unsigned long long u64;

/* C99 compile-time ABI width assertions (zero headers, zero _Static_assert). */
typedef char jubilee_argus_assert_i16[(sizeof(i16) == 2) ? 1 : -1];
typedef char jubilee_argus_assert_i32[(sizeof(i32) == 4) ? 1 : -1];
typedef char jubilee_argus_assert_i64[(sizeof(i64) == 8) ? 1 : -1];
typedef char jubilee_argus_assert_u64[(sizeof(u64) == 8) ? 1 : -1];

#if defined(_WIN32)
#define JUBILEE_ARGUS_API __declspec(dllexport)
#else
#define JUBILEE_ARGUS_API
#endif

/* Exact Q15 int16 matrix-vector scan into int64 (|acc| <= 4096 * 2^30 = 2^42). */
JUBILEE_ARGUS_API int d04_q15(
    const i16 *x,
    const i16 *q,
    u64 n,
    u64 d,
    i64 *out
) {
    const u64 u64_max = ~(u64)0;
    if (!x || !q || !out || d == 0 || d > 4096 || n > 10000000ULL ||
        n > (u64_max / (u64)sizeof(*x)) / d) {
        return 1;
    }
    for (u64 i = 0; i < n; ++i) {
        i64 acc = 0;
        const u64 row_off = i * d;
        for (u64 j = 0; j < d; ++j) {
            acc += (i64)((i32)x[row_off + j] * (i32)q[j]);
        }
        out[i] = acc;
    }
    return 0;
}

/* Exact Q30 two-limb split dot product with overflow-free norm verification.
 * Both vector norms are checked against (2^30 + 64)^2 without signed overflow
 * even on adversarial all-(-32768) inputs.
 */
JUBILEE_ARGUS_API int d04_full(
    const i16 *h,
    const i16 *l,
    const i16 *a,
    const i16 *b,
    u64 d,
    i64 *out
) {
    if (!h || !l || !a || !b || !out || d == 0 || d > 4096) {
        return 1;
    }
    const i64 lim = 1073741888LL * 1073741888LL;
    i64 x2 = 0;
    i64 y2 = 0;
    i64 acc = 0;
    for (u64 j = 0; j < d; ++j) {
        const i64 x = (i64)h[j] * 32768LL + (i64)l[j];
        const i64 y = (i64)a[j] * 32768LL + (i64)b[j];
        const i64 xx = x * x;
        const i64 yy = y * y;
        if (xx > lim - x2 || yy > lim - y2) {
            return 2;
        }
        x2 += xx;
        y2 += yy;
        acc += x * y;
    }
    *out = acc;
    return 0;
}

/* Namespaced entry points aliasing the canonical D04 ABI. */
JUBILEE_ARGUS_API int jubilee_argus_q15(
    const i16 *x,
    const i16 *q,
    u64 n,
    u64 d,
    i64 *out
) {
    return d04_q15(x, q, n, d, out);
}

JUBILEE_ARGUS_API int jubilee_argus_full(
    const i16 *h,
    const i16 *l,
    const i16 *a,
    const i16 *b,
    u64 d,
    i64 *out
) {
    return d04_full(h, l, a, b, d, out);
}
