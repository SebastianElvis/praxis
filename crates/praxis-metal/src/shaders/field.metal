// BN254 field arithmetic for Metal.
//
// An element is 8 little-endian 32-bit limbs in Montgomery form with
// R = 2^256. These are the same bytes as arkworks `Fp<_, 4>` (4 x u64 LE),
// so buffers move between the CPU and the GPU without conversion.
// Every operation is branch-free: the final subtraction uses a mask.

#include <metal_stdlib>
using namespace metal;

struct f256 { uint v[8]; };

constant uint FQ_P[8] = { 0xd87cfd47u, 0x3c208c16u, 0x6871ca8du, 0x97816a91u, 0x8181585du, 0xb85045b6u, 0xe131a029u, 0x30644e72u };
constant uint FQ_INV = 0xe4866389u;
constant uint FQ_ONE[8] = { 0xc58f0d9du, 0xd35d438du, 0xf5c70b3du, 0x0a78eb28u, 0x7879462cu, 0x666ea36fu, 0x9a07df2fu, 0x0e0a77c1u };
constant uint FR_P[8] = { 0xf0000001u, 0x43e1f593u, 0x79b97091u, 0x2833e848u, 0x8181585du, 0xb85045b6u, 0xe131a029u, 0x30644e72u };
constant uint FR_INV = 0xefffffffu;
constant uint FR_ONE[8] = { 0x4ffffffbu, 0xac96341cu, 0x9f60cd29u, 0x36fc7695u, 0x7879462eu, 0x666ea36fu, 0x9a07df2fu, 0x0e0a77c1u };

#define DEFINE_FIELD(NAME, P, INV, ONE)                                          \
inline f256 NAME##_zero() { f256 r; for (int i = 0; i < 8; i++) r.v[i] = 0; return r; } \
inline f256 NAME##_one() { f256 r; for (int i = 0; i < 8; i++) r.v[i] = ONE[i]; return r; } \
/* x - P if x >= P (with carry bit c), else x. */                                \
inline f256 NAME##_reduce(thread const uint* x, uint c) {                        \
    f256 d; ulong b = 0;                                                         \
    for (int i = 0; i < 8; i++) {                                                \
        ulong t = (ulong)x[i] - (ulong)P[i] - b;                                 \
        d.v[i] = (uint)t; b = (t >> 63) & 1;                                     \
    }                                                                            \
    /* take d when there was a carry or no borrow */                             \
    uint take = (uint)(0u - (uint)((c != 0) | (b == 0)));                        \
    f256 r;                                                                      \
    for (int i = 0; i < 8; i++) r.v[i] = (x[i] & ~take) | (d.v[i] & take);       \
    return r;                                                                    \
}                                                                                \
inline f256 NAME##_add(f256 a, f256 b) {                                         \
    uint s[8]; ulong c = 0;                                                      \
    for (int i = 0; i < 8; i++) { ulong t = (ulong)a.v[i] + b.v[i] + c; s[i] = (uint)t; c = t >> 32; } \
    return NAME##_reduce(s, (uint)c);                                            \
}                                                                                \
inline f256 NAME##_sub(f256 a, f256 b) {                                         \
    f256 d; ulong br = 0;                                                        \
    for (int i = 0; i < 8; i++) { ulong t = (ulong)a.v[i] - b.v[i] - br; d.v[i] = (uint)t; br = (t >> 63) & 1; } \
    uint mask = (uint)(0u - (uint)br);                                           \
    ulong c = 0;                                                                 \
    for (int i = 0; i < 8; i++) { ulong t = (ulong)d.v[i] + (P[i] & mask) + c; d.v[i] = (uint)t; c = t >> 32; } \
    return d;                                                                    \
}                                                                                \
inline f256 NAME##_neg(f256 a) { return NAME##_sub(NAME##_zero(), a); }          \
inline f256 NAME##_double(f256 a) { return NAME##_add(a, a); }                   \
/* Montgomery product a b / 2^256 (CIOS, 32-bit limbs). */                       \
inline f256 NAME##_mul(f256 a, f256 b) {                                         \
    uint t[10];                                                                  \
    for (int i = 0; i < 10; i++) t[i] = 0;                                       \
    for (int i = 0; i < 8; i++) {                                                \
        ulong c = 0;                                                             \
        uint bi = b.v[i];                                                        \
        for (int j = 0; j < 8; j++) {                                            \
            ulong x = (ulong)t[j] + (ulong)a.v[j] * bi + c;                      \
            t[j] = (uint)x; c = x >> 32;                                         \
        }                                                                        \
        ulong x = (ulong)t[8] + c; t[8] = (uint)x; t[9] = (uint)(x >> 32);       \
        uint m = t[0] * INV;                                                     \
        x = (ulong)t[0] + (ulong)m * P[0]; c = x >> 32;                          \
        for (int j = 1; j < 8; j++) {                                            \
            x = (ulong)t[j] + (ulong)m * P[j] + c;                               \
            t[j - 1] = (uint)x; c = x >> 32;                                     \
        }                                                                        \
        x = (ulong)t[8] + c; t[7] = (uint)x; t[8] = t[9] + (uint)(x >> 32);      \
    }                                                                            \
    return NAME##_reduce(t, t[8]);                                               \
}                                                                                \
inline f256 NAME##_sqr(f256 a) { return NAME##_mul(a, a); }                      \
inline bool NAME##_is_zero(f256 a) {                                             \
    uint o = 0; for (int i = 0; i < 8; i++) o |= a.v[i]; return o == 0;          \
}                                                                                \
inline bool NAME##_eq(f256 a, f256 b) {                                          \
    uint o = 0; for (int i = 0; i < 8; i++) o |= a.v[i] ^ b.v[i]; return o == 0; \
}                                                                                \
/* a where mask == 0, b where mask == ~0 */                                      \
inline f256 NAME##_select(f256 a, f256 b, uint mask) {                           \
    f256 r; for (int i = 0; i < 8; i++) r.v[i] = (a.v[i] & ~mask) | (b.v[i] & mask); return r; \
}

DEFINE_FIELD(fq, FQ_P, FQ_INV, FQ_ONE)
DEFINE_FIELD(fr, FR_P, FR_INV, FR_ONE)

// F_p2 = F_p[u]/(u^2 + 1).
struct fq2 { f256 c0; f256 c1; };
inline fq2 fq2_zero() { fq2 r; r.c0 = fq_zero(); r.c1 = fq_zero(); return r; }
inline fq2 fq2_one() { fq2 r; r.c0 = fq_one(); r.c1 = fq_zero(); return r; }
inline fq2 fq2_add(fq2 a, fq2 b) { fq2 r; r.c0 = fq_add(a.c0, b.c0); r.c1 = fq_add(a.c1, b.c1); return r; }
inline fq2 fq2_sub(fq2 a, fq2 b) { fq2 r; r.c0 = fq_sub(a.c0, b.c0); r.c1 = fq_sub(a.c1, b.c1); return r; }
inline fq2 fq2_neg(fq2 a) { fq2 r; r.c0 = fq_neg(a.c0); r.c1 = fq_neg(a.c1); return r; }
inline fq2 fq2_double(fq2 a) { return fq2_add(a, a); }
inline fq2 fq2_mul(fq2 a, fq2 b) {
    f256 v0 = fq_mul(a.c0, b.c0), v1 = fq_mul(a.c1, b.c1);
    f256 s = fq_mul(fq_add(a.c0, a.c1), fq_add(b.c0, b.c1));
    fq2 r; r.c0 = fq_sub(v0, v1); r.c1 = fq_sub(fq_sub(s, v0), v1); return r;
}
inline fq2 fq2_sqr(fq2 a) { return fq2_mul(a, a); }
inline bool fq2_is_zero(fq2 a) { return fq_is_zero(a.c0) && fq_is_zero(a.c1); }
inline bool fq2_eq(fq2 a, fq2 b) { return fq_eq(a.c0, b.c0) && fq_eq(a.c1, b.c1); }
inline fq2 fq2_select(fq2 a, fq2 b, uint mask) { fq2 r; r.c0 = fq_select(a.c0, b.c0, mask); r.c1 = fq_select(a.c1, b.c1, mask); return r; }
