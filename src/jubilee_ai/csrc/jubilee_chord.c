/* SPDX-License-Identifier: Apache-2.0
 * CHORD optional C99 scalar reference. Requires 8/16/32/64 bit types.
 * Input buffers are valid, non-overlapping, sizes d and n*d as indicated.
 * Row metadata e2 is trusted only if produced by chord_pack on that row.
 * Checked index arithmetic on a 64-bit host. All output invalid on failure.
 */
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef signed char i8;
typedef unsigned char u8;
typedef short i16;
typedef unsigned int u32;
typedef long long i64;
typedef unsigned long long u64;
typedef char sizes[(sizeof(i16)==2 && sizeof(u32)==4 && sizeof(i64)==8 &&
                    (u8)~0u==255u && (i8)-128==-128) ? 1 : -1];

API int chord_pack(const i16 *x, u32 d, i8 *high, u8 *low, u32 *e2) {
    u32 j, a = 0;
    if (!x || !high || !low || !e2 || !d || d>65536u) return -1;
    for (j=0;j<d;j++) {
        int v=x[j], h, r;
        if (v < -32767) return -2;
        h=(v+32768)/256 - 128;
        high[j]=(i8)h;
        low[j]=(u8)(v-256*h);
        r=(int)low[j]-128;
        a+=(u32)(r*r);
    }
    *e2=a;
    return 0;
}

/* keep=0 certifies score < floor, keep=1 supplies the exact score.
 * Tie-breaking is the caller's responsibility. No rounding or float SIMD.
 */
API int chord_scan(const i8 *high, const u8 *low, const u32 *e2, const i16 *q,
                   u32 n, u32 d, i64 floor, u8 *keep, i64 *score) {
    i64 offset=0;
    u64 q2=0;
    u32 j,i;
    if (!high || !low || !e2 || !q || !keep || !score || !d || d>65536u ||
        n>10000000u || floor < -(1LL<<47) || floor > (1LL<<47)) return -1;
    for (j=0;j<d;j++) {
        if (q[j]<-32767) return -2;
        offset+=128LL*q[j];
        q2+=(u64)((i64)q[j]*q[j]);
    }
    if (q2==0 || q2>(1ULL<<31)) return -3;
    for (i=0;i<n;i++) {
        u64 base=(u64)i*d;
        i64 a=0, b=0, gap;
        if (e2[i] > 16384u*d) return -4;
        for (j=0;j<d;j++) a+=(i64)high[base+j]*q[j];
        a=256*a+offset;
        gap=floor-a;
        if (gap>0 && (gap>4294967295LL || (u64)gap*(u64)gap > q2*(u64)e2[i])) {
            keep[i]=0;
            score[i]=0;
            continue;
        }
        for (j=0;j<d;j++) b+=((i64)low[base+j]-128)*q[j];
        score[i]=a+b;
        keep[i]=1;
    }
    return 0;
}
