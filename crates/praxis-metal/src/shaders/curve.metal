// BN254 curve arithmetic for Metal: G1 over F_p (b = 3) and G2 over F_p2
// (the twist b'). Points use homogeneous projective coordinates (X : Y : Z).
// The addition is the complete formula of Renes, Costello, and Batina
// (2016) for a = 0: Algorithm 7 (full), 8 (mixed), and 9 (doubling).
// Needs field.metal.

// Field wrappers. The curve code is generic over F_p (f256) and F_p2 (fq2).
inline f256 f_add(f256 a, f256 b) { return fq_add(a, b); }
inline fq2 f_add(fq2 a, fq2 b) { return fq2_add(a, b); }
inline f256 f_sub(f256 a, f256 b) { return fq_sub(a, b); }
inline fq2 f_sub(fq2 a, fq2 b) { return fq2_sub(a, b); }
inline f256 f_mul(f256 a, f256 b) { return fq_mul(a, b); }
inline fq2 f_mul(fq2 a, fq2 b) { return fq2_mul(a, b); }
inline f256 f_neg(f256 a) { return fq_neg(a); }
inline fq2 f_neg(fq2 a) { return fq2_neg(a); }
inline f256 f_select(f256 a, f256 b, uint m) { return fq_select(a, b, m); }
inline fq2 f_select(fq2 a, fq2 b, uint m) { return fq2_select(a, b, m); }
inline bool f_is_zero(f256 a) { return fq_is_zero(a); }
inline bool f_is_zero(fq2 a) { return fq_is_zero(a.c0) & fq_is_zero(a.c1); }
// 3b: G1 has b3 = 9, so 9a = 8a + a. G2 multiplies by the given b3.
inline f256 f_mul_b3(f256 a, f256 b3) { f256 t = fq_double(a); t = fq_double(t); t = fq_double(t); return fq_add(t, a); }
inline fq2 f_mul_b3(fq2 a, fq2 b3) { return fq2_mul(a, b3); }

template <typename F> F f_zero();
template <typename F> F f_one();
template <> inline f256 f_zero<f256>() { return fq_zero(); }
template <> inline f256 f_one<f256>() { return fq_one(); }
template <> inline fq2 f_zero<fq2>() { return fq2_zero(); }
template <> inline fq2 f_one<fq2>() { return fq2_one(); }

// p - 2, for the Fermat inversion. The exponent is public.
constant uint FQ_PM2[8] = { 0xd87cfd45u, 0x3c208c16u, 0x6871ca8du, 0x97816a91u, 0x8181585du, 0xb85045b6u, 0xe131a029u, 0x30644e72u };

inline f256 f_inv(f256 a) {
    f256 r = fq_one();
    for (int i = 7; i >= 0; i--) {
        for (int b = 31; b >= 0; b--) {
            r = fq_sqr(r);
            if ((FQ_PM2[i] >> b) & 1u) r = fq_mul(r, a);
        }
    }
    return r;
}
// 1 / (c0 + c1 u) = (c0 - c1 u) / (c0^2 + c1^2).
inline fq2 f_inv(fq2 a) {
    f256 t = f_inv(fq_add(fq_sqr(a.c0), fq_sqr(a.c1)));
    fq2 r; r.c0 = fq_mul(a.c0, t); r.c1 = fq_neg(fq_mul(a.c1, t)); return r;
}

inline uint mask_of(bool b) { return 0u - (uint)b; }

template <typename F> struct Proj { F x; F y; F z; };
template <typename F> struct Aff { F x; F y; };

template <typename F> inline Proj<F> p_identity() {
    Proj<F> r; r.x = f_zero<F>(); r.y = f_one<F>(); r.z = f_zero<F>(); return r;
}
template <typename F> inline Proj<F> p_select(Proj<F> a, Proj<F> b, uint m) {
    Proj<F> r; r.x = f_select(a.x, b.x, m); r.y = f_select(a.y, b.y, m); r.z = f_select(a.z, b.z, m); return r;
}

// RCB16 Algorithm 7: complete addition.
template <typename F> inline Proj<F> p_add(Proj<F> p, Proj<F> q, F b3) {
    F t0 = f_mul(p.x, q.x);
    F t1 = f_mul(p.y, q.y);
    F t2 = f_mul(p.z, q.z);
    F t3 = f_add(p.x, p.y);
    F t4 = f_add(q.x, q.y);
    t3 = f_mul(t3, t4);
    t4 = f_add(t0, t1);
    t3 = f_sub(t3, t4);
    t4 = f_add(p.y, p.z);
    F x3 = f_add(q.y, q.z);
    t4 = f_mul(t4, x3);
    x3 = f_add(t1, t2);
    t4 = f_sub(t4, x3);
    x3 = f_add(p.x, p.z);
    F y3 = f_add(q.x, q.z);
    x3 = f_mul(x3, y3);
    y3 = f_add(t0, t2);
    y3 = f_sub(x3, y3);
    x3 = f_add(t0, t0);
    t0 = f_add(x3, t0);
    t2 = f_mul_b3(t2, b3);
    F z3 = f_add(t1, t2);
    t1 = f_sub(t1, t2);
    y3 = f_mul_b3(y3, b3);
    x3 = f_mul(t4, y3);
    t2 = f_mul(t3, t1);
    x3 = f_sub(t2, x3);
    y3 = f_mul(y3, t0);
    t1 = f_mul(t1, z3);
    y3 = f_add(t1, y3);
    t0 = f_mul(t0, t3);
    z3 = f_mul(z3, t4);
    z3 = f_add(z3, t0);
    Proj<F> r; r.x = x3; r.y = y3; r.z = z3; return r;
}

// RCB16 Algorithm 8: mixed addition. q is affine and not the identity.
template <typename F> inline Proj<F> p_madd(Proj<F> p, F qx, F qy, F b3) {
    F t0 = f_mul(p.x, qx);
    F t1 = f_mul(p.y, qy);
    F t3 = f_add(qx, qy);
    F t4 = f_add(p.x, p.y);
    t3 = f_mul(t3, t4);
    t4 = f_add(t0, t1);
    t3 = f_sub(t3, t4);
    t4 = f_mul(qy, p.z);
    t4 = f_add(t4, p.y);
    F y3 = f_mul(qx, p.z);
    y3 = f_add(y3, p.x);
    F x3 = f_add(t0, t0);
    t0 = f_add(x3, t0);
    F t2 = f_mul_b3(p.z, b3);
    F z3 = f_add(t1, t2);
    t1 = f_sub(t1, t2);
    y3 = f_mul_b3(y3, b3);
    x3 = f_mul(t4, y3);
    t2 = f_mul(t3, t1);
    x3 = f_sub(t2, x3);
    y3 = f_mul(y3, t0);
    t1 = f_mul(t1, z3);
    y3 = f_add(t1, y3);
    t0 = f_mul(t0, t3);
    z3 = f_mul(z3, t4);
    z3 = f_add(z3, t0);
    Proj<F> r; r.x = x3; r.y = y3; r.z = z3; return r;
}

// RCB16 Algorithm 9: doubling.
template <typename F> inline Proj<F> p_dbl(Proj<F> p, F b3) {
    F t0 = f_mul(p.y, p.y);
    F z3 = f_add(t0, t0);
    z3 = f_add(z3, z3);
    z3 = f_add(z3, z3);
    F t1 = f_mul(p.y, p.z);
    F t2 = f_mul(p.z, p.z);
    t2 = f_mul_b3(t2, b3);
    F x3 = f_mul(t2, z3);
    F y3 = f_add(t0, t2);
    z3 = f_mul(t1, z3);
    t1 = f_add(t2, t2);
    t2 = f_add(t1, t2);
    t0 = f_sub(t0, t2);
    y3 = f_mul(t0, y3);
    y3 = f_add(x3, y3);
    t1 = f_mul(p.x, p.y);
    x3 = f_mul(t0, t1);
    x3 = f_add(x3, x3);
    Proj<F> r; r.x = x3; r.y = y3; r.z = z3; return r;
}

// The byte layout of an arkworks affine point (x, y, infinity flag).
struct Layout { uint stride; uint off_x; uint off_y; uint off_inf; };

template <typename F> inline F ld(device const uchar* p) { return *((device const F*)p); }
template <typename F> inline void st(device uchar* p, F v) { *((device F*)p) = v; }

// The canonical limbs of a Montgomery-form scalar: s * 1 / R.
inline f256 fr_canonical(f256 s) {
    f256 one; for (int i = 0; i < 8; i++) one.v[i] = 0; one.v[0] = 1;
    return fr_mul(s, one);
}

// Bits [bit, bit + w) of k (w <= 32, bit + w <= 256).
inline uint bits_at(thread const uint* k, uint bit, uint w) {
    uint li = bit >> 5, sh = bit & 31;
    ulong two = (ulong)k[li] | ((li < 7) ? ((ulong)k[li + 1] << 32) : 0ul);
    return (uint)(two >> sh) & ((w == 32) ? 0xffffffffu : ((1u << w) - 1));
}

// ---------------------------------------------------------------- fixed base

// Fast mode: signed w-bit digits in (-2^(w-1), 2^(w-1)], direct lookup.
// table[i * hb + j] = (j + 1) 2^(w i) G, affine. Branches on the digits.
template <typename F>
kernel void fb_fast(device const f256* scalars [[buffer(0)]], device const Aff<F>* table [[buffer(1)]],
                    device Proj<F>* out [[buffer(2)]], constant uint& w [[buffer(3)]],
                    constant F& b3 [[buffer(4)]], uint id [[thread_position_in_grid]]) {
    f256 k = fr_canonical(scalars[id]);
    uint hb = 1u << (w - 1);
    uint nwin = (254 + w - 1) / w;
    Proj<F> acc = p_identity<F>();
    uint carry = 0;
    for (uint i = 0; i < nwin; i++) {
        uint d = bits_at(k.v, i * w, w) + carry;
        carry = d > hb ? 1u : 0u;
        int sd = (int)d - (int)(carry << w);
        if (sd != 0) {
            uint a = (uint)(sd < 0 ? -sd : sd);
            Aff<F> t = table[i * hb + a - 1];
            if (sd < 0) t.y = f_neg(t.y);
            acc = p_madd(acc, t.x, t.y, b3);
        }
    }
    out[id] = acc;
}

// Constant-time mode: signed 4-bit digits in [-7, 8] (64 windows), a full
// scan of the 9 entries per window with masks, complete addition.
// table[i * 9 + j] = j 16^i G, projective (entry 0 is the identity).
template <typename F>
kernel void fb_ct(device const f256* scalars [[buffer(0)]], device const Proj<F>* table [[buffer(1)]],
                  device Proj<F>* out [[buffer(2)]], constant F& b3 [[buffer(3)]],
                  uint id [[thread_position_in_grid]]) {
    f256 k = fr_canonical(scalars[id]);
    Proj<F> acc = p_identity<F>();
    uint carry = 0;
    for (uint i = 0; i < 64; i++) {
        uint d = ((k.v[i >> 3] >> ((i & 7) * 4)) & 15u) + carry;
        carry = (uint)(d > 8u);
        int sd = (int)d - (int)(carry << 4);
        uint neg = mask_of(sd < 0);
        uint a = ((uint)sd ^ neg) - neg;
        Proj<F> sel = table[i * 9];
        for (uint j = 1; j < 9; j++) sel = p_select(sel, table[i * 9 + j], mask_of(j == a));
        sel.y = f_select(sel.y, f_neg(sel.y), neg);
        acc = p_add(acc, sel, b3);
    }
    out[id] = acc;
}

// Affine conversion. Thread t converts points [t k, t k + k) with
// Montgomery's trick and one inversion. A zero Z becomes 1 (by mask), and
// the point becomes the arkworks identity (0, 0, true). Branch-free.
template <typename F>
kernel void to_affine(device const Proj<F>* in [[buffer(0)]], device uchar* out [[buffer(1)]],
                      constant Layout& L [[buffer(2)]], constant uint& n [[buffer(3)]],
                      constant uint& k [[buffer(4)]], uint t [[thread_position_in_grid]]) {
    uint lo = t * k, hi = min(n, lo + k);
    F one = f_one<F>();
    F acc = one;
    // The prefix products go to the x slots of the output.
    for (uint i = lo; i < hi; i++) {
        F z = in[i].z;
        z = f_select(z, one, mask_of(f_is_zero(z)));
        st<F>(out + i * L.stride + L.off_x, acc);
        acc = f_mul(acc, z);
    }
    F inv = f_inv(acc);
    for (uint i = hi; i > lo; i--) {
        uint j = i - 1;
        Proj<F> p = in[j];
        uint m = mask_of(f_is_zero(p.z));
        F z = f_select(p.z, one, m);
        F zi = f_mul(inv, ld<F>(out + j * L.stride + L.off_x));
        inv = f_mul(inv, z);
        F zero = f_zero<F>();
        device uchar* o = out + j * L.stride;
        st<F>(o + L.off_x, f_select(f_mul(p.x, zi), zero, m));
        st<F>(o + L.off_y, f_select(f_mul(p.y, zi), zero, m));
        o[L.off_inf] = (uchar)(m & 1u);
    }
}

// ---------------------------------------------------------------- sums

// The sum over the 32 lanes of a SIMD group, in lane 0 (5 levels).
inline f256 shfl(f256 a, ushort d) { f256 r; for (int i = 0; i < 8; i++) r.v[i] = simd_shuffle_down(a.v[i], d); return r; }
inline fq2 shfl(fq2 a, ushort d) { fq2 r; r.c0 = shfl(a.c0, d); r.c1 = shfl(a.c1, d); return r; }
template <typename F> inline Proj<F> simd_sum(Proj<F> p, F b3) {
    for (ushort d = 16; d > 0; d >>= 1) {
        Proj<F> q; q.x = shfl(p.x, d); q.y = shfl(p.y, d); q.z = shfl(p.z, d);
        p = p_add(p, q, b3);
    }
    return p;
}

// Each row has `len` inputs. Group g of a row has 32 lanes; lane l takes
// the inputs g 32 e + 32 j + l for j < e (e = chunk). The grid has
// rows * ngroups * 32 threads, so every SIMD group is full.
struct SumParams { uint len; uint rows; uint chunk; uint ngroups; };

// out[r * ngroups + g] = sum of the points of group g of row r with bits[i] set.
template <typename F>
kernel void select_simd(device const uchar* pts [[buffer(0)]], constant Layout& L [[buffer(1)]],
                        device const uchar* bits [[buffer(2)]], device Proj<F>* out [[buffer(3)]],
                        constant SumParams& P [[buffer(4)]], constant F& b3 [[buffer(5)]],
                        uint id [[thread_position_in_grid]], uint lane [[thread_index_in_simdgroup]]) {
    uint r = id / (P.ngroups * 32), g = (id / 32) % P.ngroups;
    Proj<F> acc = p_identity<F>();
    for (uint j = 0; j < P.chunk; j++) {
        uint i = (g * P.chunk + j) * 32 + lane;
        if (i >= P.len) break;
        device const uchar* p = pts + ((ulong)r * P.len + i) * L.stride;
        if (bits[i] != 0 && p[L.off_inf] == 0) acc = p_madd(acc, ld<F>(p + L.off_x), ld<F>(p + L.off_y), b3);
    }
    acc = simd_sum(acc, b3);
    if (lane == 0) out[(ulong)r * P.ngroups + g] = acc;
}

// out[r * ngroups + g] = sum of the inputs of group g of row r.
template <typename F>
kernel void reduce_simd(device const Proj<F>* in [[buffer(0)]], device Proj<F>* out [[buffer(1)]],
                        constant SumParams& P [[buffer(2)]], constant F& b3 [[buffer(3)]],
                        uint id [[thread_position_in_grid]], uint lane [[thread_index_in_simdgroup]]) {
    uint r = id / (P.ngroups * 32), g = (id / 32) % P.ngroups;
    Proj<F> acc = p_identity<F>();
    for (uint j = 0; j < P.chunk; j++) {
        uint i = (g * P.chunk + j) * 32 + lane;
        if (i >= P.len) break;
        acc = p_add(acc, in[(ulong)r * P.len + i], b3);
    }
    acc = simd_sum(acc, b3);
    if (lane == 0) out[(ulong)r * P.ngroups + g] = acc;
}

// ---------------------------------------------------------------- MSM

// Pippenger with signed digits. Window w covers bits [off, off + wid) of
// the scalar (wins[w] = (off, wid)); the widths sum to 255, so the top
// window has no carry out. Bucket b of window w holds digit b + 1, at
// index w * hb + b (hb = 2^(max wid - 1)).
struct MsmParams { uint n; uint nwin; uint hb; uint pad; };

// digits[w * n + i] = digit w of scalar i; counts[w * hb + |d| - 1] += 1.
kernel void msm_digits(device const f256* scalars [[buffer(0)]], device int* digits [[buffer(1)]],
                       device atomic_uint* counts [[buffer(2)]], constant MsmParams& P [[buffer(3)]],
                       constant uint2* wins [[buffer(4)]], uint i [[thread_position_in_grid]]) {
    f256 k = fr_canonical(scalars[i]);
    uint carry = 0;
    for (uint w = 0; w < P.nwin; w++) {
        uint wid = wins[w].y;
        uint d = bits_at(k.v, wins[w].x, wid) + carry;
        carry = d > (1u << (wid - 1)) ? 1u : 0u;
        int sd = (int)d - (int)(carry << wid);
        digits[w * P.n + i] = sd;
        if (sd != 0) {
            uint a = (uint)(sd < 0 ? -sd : sd);
            atomic_fetch_add_explicit(&counts[w * P.hb + a - 1], 1u, memory_order_relaxed);
        }
    }
}

// list[cursor[bucket]++] = i | sign << 31. The cursors start at the bucket offsets.
kernel void msm_scatter(device const int* digits [[buffer(0)]], device atomic_uint* cursor [[buffer(1)]],
                        device uint* list [[buffer(2)]], constant MsmParams& P [[buffer(3)]],
                        uint id [[thread_position_in_grid]]) {
    uint w = id / P.n, i = id % P.n;
    int sd = digits[id];
    if (sd != 0) {
        uint a = (uint)(sd < 0 ? -sd : sd);
        uint pos = atomic_fetch_add_explicit(&cursor[w * P.hb + a - 1], 1u, memory_order_relaxed);
        list[pos] = i | (sd < 0 ? 0x80000000u : 0u);
    }
}

// A task is a slice (lo, hi) of the sorted list inside one bucket. Big
// buckets have several tasks, so no thread runs long.
// partial[t] = sum of the listed points of task t.
template <typename F>
kernel void msm_bucket(device const uchar* pts [[buffer(0)]], constant Layout& L [[buffer(1)]],
                       device const uint* list [[buffer(2)]], device const uint2* tasks [[buffer(3)]],
                       device Proj<F>* partial [[buffer(4)]], constant F& b3 [[buffer(5)]],
                       uint t [[thread_position_in_grid]]) {
    Proj<F> acc = p_identity<F>();
    uint2 r = tasks[t];
    for (uint j = r.x; j < r.y; j++) {
        uint e = list[j];
        device const uchar* p = pts + (ulong)(e & 0x7fffffffu) * L.stride;
        if (p[L.off_inf] != 0) continue;
        F y = ld<F>(p + L.off_y);
        if (e >> 31) y = f_neg(y);
        acc = p_madd(acc, ld<F>(p + L.off_x), y, b3);
    }
    partial[t] = acc;
}

// buckets[b] = sum of the partial sums of the tasks of bucket b.
template <typename F>
kernel void msm_combine(device const Proj<F>* partial [[buffer(0)]], device const uint* toff [[buffer(1)]],
                        device Proj<F>* buckets [[buffer(2)]], constant F& b3 [[buffer(3)]],
                        uint b [[thread_position_in_grid]]) {
    uint lo = toff[b], hi = toff[b + 1];
    Proj<F> acc = lo < hi ? partial[lo] : p_identity<F>();
    for (uint j = lo + 1; j < hi; j++) acc = p_add(acc, partial[j], b3);
    buckets[b] = acc;
}

// One level of the weighted bucket sum. Row w of x has len entries; for
// segment s of length L: acc[w * nseg + s] = sum_j (j + 1) x[s L + j] and
// run[w * nseg + s] = sum_j x[s L + j] (running sums from the top).
struct SegParams { uint len; uint nseg; uint seglen; uint pad; };

template <typename F>
kernel void msm_segment(device const Proj<F>* x [[buffer(0)]], device Proj<F>* acc_out [[buffer(1)]],
                        device Proj<F>* run_out [[buffer(2)]], constant SegParams& P [[buffer(3)]],
                        constant F& b3 [[buffer(4)]], uint id [[thread_position_in_grid]]) {
    uint w = id / P.nseg, s = id % P.nseg;
    uint lo = s * P.seglen, hi = min(P.len, lo + P.seglen);
    device const Proj<F>* X = x + (ulong)w * P.len;
    Proj<F> run = p_identity<F>(), acc = p_identity<F>();
    for (uint b = hi; b > lo; b--) {
        run = p_add(run, X[b - 1], b3);
        acc = p_add(acc, run, b3);
    }
    acc_out[id] = acc;
    run_out[id] = run;
}

// Test kernels: one operation per thread on projective points.
template <typename F>
kernel void curve_ops_test(device const Proj<F>* a [[buffer(0)]], device const Proj<F>* b [[buffer(1)]],
                           device Proj<F>* out [[buffer(2)]], constant F& b3 [[buffer(3)]],
                           uint id [[thread_position_in_grid]]) {
    Proj<F> p = a[id], q = b[id];
    out[3 * id] = p_add(p, q, b3);
    out[3 * id + 1] = p_dbl(p, b3);
    // Mixed addition needs an affine q: q.z is 1 or q is skipped.
    out[3 * id + 2] = f_is_zero(q.z) ? p : p_madd(p, q.x, q.y, b3);
}

#define CURVE_KERNELS(PRE, F)                                                                         \
template [[host_name(#PRE "_fb_fast")]] kernel void fb_fast<F>(device const f256*, device const Aff<F>*, \
    device Proj<F>*, constant uint&, constant F&, uint);                                              \
template [[host_name(#PRE "_fb_ct")]] kernel void fb_ct<F>(device const f256*, device const Proj<F>*,   \
    device Proj<F>*, constant F&, uint);                                                              \
template [[host_name(#PRE "_to_affine")]] kernel void to_affine<F>(device const Proj<F>*, device uchar*, \
    constant Layout&, constant uint&, constant uint&, uint);                                          \
template [[host_name(#PRE "_select_simd")]] kernel void select_simd<F>(device const uchar*,              \
    constant Layout&, device const uchar*, device Proj<F>*, constant SumParams&, constant F&, uint, uint); \
template [[host_name(#PRE "_reduce_simd")]] kernel void reduce_simd<F>(device const Proj<F>*,            \
    device Proj<F>*, constant SumParams&, constant F&, uint, uint);                                   \
template [[host_name(#PRE "_msm_bucket")]] kernel void msm_bucket<F>(device const uchar*, constant Layout&, \
    device const uint*, device const uint2*, device Proj<F>*, constant F&, uint);                     \
template [[host_name(#PRE "_msm_combine")]] kernel void msm_combine<F>(device const Proj<F>*,            \
    device const uint*, device Proj<F>*, constant F&, uint);                                          \
template [[host_name(#PRE "_msm_segment")]] kernel void msm_segment<F>(device const Proj<F>*,            \
    device Proj<F>*, device Proj<F>*, constant SegParams&, constant F&, uint);                        \
template [[host_name(#PRE "_ops_test")]] kernel void curve_ops_test<F>(device const Proj<F>*,            \
    device const Proj<F>*, device Proj<F>*, constant F&, uint);

CURVE_KERNELS(g1, f256)
CURVE_KERNELS(g2, fq2)
