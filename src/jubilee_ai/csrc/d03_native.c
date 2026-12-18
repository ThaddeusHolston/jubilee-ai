/* SPDX-License-Identifier: Apache-2.0
 * Trusted, validated ABI. U word arrays, no pointer punning. The normal open
 * reduction is billed separately. Caller owns a disposable base-logit buffer.
 */
#include "d03_bits.h"
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
API U d03_round(U x, I z) { return d03_rne(x, z); }

/* flat row = first, count, default_dst, default_need
 * flat edge = token, dst, need, RESERVED, plus parallel array z
 * Returns nonzero packed maximum on closed rows. Zero means open or conflict.
 */
API W d03_prepare(const U *row, const U *edges, const I *z, U b, U *logits) {
    W best = 0;
    U open = row[3] <= b;
    for (U k = 0; k < row[1]; ++k) {
        U j = row[0]+k;
        const U *edge = edges+4ULL*j;
        U t = edge[0];
        if (edge[2] > b) {
            if (open) logits[t] = 0xff800000U;
            continue;
        }
        U x = d03_rne(logits[t], z[j]);
        if (open) logits[t] = x;
        else {
            W key = d03_key(x,t);
            if (key > best) best = key;
        }
    }
    return best;
}
