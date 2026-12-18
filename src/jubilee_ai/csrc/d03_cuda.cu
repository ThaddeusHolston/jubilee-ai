// SPDX-License-Identifier: Apache-2.0
// Launch exactly <<<1,128>>> then the existing stable base argmax then <<<1,128>>>.
// State words: q, budget, error, provisional token, closed winner.
// Terminal q = UINT_MAX. Host must gate publication by matching live revision.
// All pointers are stream-private or immutable, int arrays in rba_compile_flat_tables layout.
// Input is a disposable *word* buffer. Check finite |x|<=2^49 in the producer.
// base_error is a sticky producer status, written before this kernel.
#include "d03_bits.h"

extern "C" __global__ void d03_prepare_gpu(const U *rows, const U *edges,
        const I *z, U *state, U *x, const U *base_error) {
    U lane = threadIdx.x;
    if (*base_error || state[0] == ~0U || !state[1]) {
        if (!lane) state[2] = 1;
        return;
    }
    if (state[2]) return;
    const U *row = rows + 4ULL*state[0];
    U b = state[1], open = row[3] <= b;
    W best = 0;
    for (W k=lane; k<row[1]; k+=128) {
        W j = row[0]+k;
        const U *e = edges + 4*j;
        U t = e[0];
        if (e[2] > b) {
            if (open) x[t] = 0xff800000U;
        } else {
            U score = d03_rne(x[t], z[j]);
            if (open) x[t] = score;
            else {
                W key = d03_key(score,t);
                best = best < key ? key : best;
            }
        }
    }
    if (open) return;
    __shared__ W part[128];
    part[lane] = best;
    __syncthreads();
    for (U step=64; step; step >>= 1) {
        if (lane < step && part[lane] < part[lane+step])
            part[lane] = part[lane+step];
        __syncthreads();
    }
    if (!lane) {
        state[4] = ~(U)part[0];
        if (!part[0]) state[2] = 1;
    }
}

extern "C" __global__ void d03_finish_gpu(const U *rows, const U *edges, U *state,
        const U *argmax, U v, U eos) {
    if (state[2]) return;
    U lane = threadIdx.x;
    const U *row = rows + 4ULL*state[0];
    U b = state[1], t = row[3] <= b ? *argmax : state[4];
    __shared__ U dst, need;
    if (!lane) { dst = row[2]; need = row[3]; }
    __syncthreads();
    for (W k=lane; k<row[1]; k+=128) {
        const U *e = edges + 4*(row[0]+k);
        if (e[0] == t) { dst = e[1]; need = e[2]; }
    }
    __syncthreads();
    if (!lane) {
        if (t >= v || need > b || ((dst == ~0U) != (t == eos))) state[2] = 1;
        else {
            state[0] = dst;
            state[1] = b-1;
            state[3] = t;
        }
    }
}
