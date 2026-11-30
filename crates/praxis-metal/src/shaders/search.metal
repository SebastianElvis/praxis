// The search of Dec on the GPU: F_p6 arithmetic, the name walk, the baby
// table, and the giant steps. See crates/praxis-metal/src/search.rs.

// F_p6 = F_p2[v]/(v^3 - xi) with xi = 9 + u (arkworks `Fq6Config`).
struct fq6 { fq2 c0; fq2 c1; fq2 c2; };

// a * 9.
inline f256 fq_mul9(f256 a) { return fq_add(fq_double(fq_double(fq_double(a))), a); }
// a * xi = (9 a0 - a1) + (a0 + 9 a1) u.
inline fq2 fq2_mul_xi(fq2 a) {
    fq2 r; r.c0 = fq_sub(fq_mul9(a.c0), a.c1); r.c1 = fq_add(fq_mul9(a.c1), a.c0); return r;
}
inline fq6 fq6_add(fq6 a, fq6 b) {
    fq6 r; r.c0 = fq2_add(a.c0, b.c0); r.c1 = fq2_add(a.c1, b.c1); r.c2 = fq2_add(a.c2, b.c2); return r;
}
inline fq6 fq6_sub(fq6 a, fq6 b) {
    fq6 r; r.c0 = fq2_sub(a.c0, b.c0); r.c1 = fq2_sub(a.c1, b.c1); r.c2 = fq2_sub(a.c2, b.c2); return r;
}
// Karatsuba: 6 multiplications in F_p2.
inline fq6 fq6_mul(fq6 a, fq6 b) {
    fq2 v0 = fq2_mul(a.c0, b.c0), v1 = fq2_mul(a.c1, b.c1), v2 = fq2_mul(a.c2, b.c2);
    fq2 t0 = fq2_sub(fq2_sub(fq2_mul(fq2_add(a.c1, a.c2), fq2_add(b.c1, b.c2)), v1), v2);
    fq2 t1 = fq2_sub(fq2_sub(fq2_mul(fq2_add(a.c0, a.c1), fq2_add(b.c0, b.c1)), v0), v1);
    fq2 t2 = fq2_sub(fq2_sub(fq2_mul(fq2_add(a.c0, a.c2), fq2_add(b.c0, b.c2)), v0), v2);
    fq6 r;
    r.c0 = fq2_add(fq2_mul_xi(t0), v0);
    r.c1 = fq2_add(t1, fq2_mul_xi(v2));
    r.c2 = fq2_add(t2, v1);
    return r;
}

// The fingerprint of `Bn254Backend::fingerprint`: the low 64 bits of
// sum_k c_k key_k in canonical form. The key is in canonical form (not
// Montgomery), so the Montgomery product c_k key_k R^-1 is canonical.
inline ulong fq6_fingerprint(fq6 n, constant f256* key) {
    f256 s = fq_mul(n.c0.c0, key[0]);
    s = fq_add(s, fq_mul(n.c0.c1, key[1]));
    s = fq_add(s, fq_mul(n.c1.c0, key[2]));
    s = fq_add(s, fq_mul(n.c1.c1, key[3]));
    s = fq_add(s, fq_mul(n.c2.c0, key[4]));
    s = fq_add(s, fq_mul(n.c2.c1, key[5]));
    return (ulong)s.v[0] | ((ulong)s.v[1] << 32);
}

// One chain of the walk: step k has the index j0 + dj k, for k < count.
struct search_chain { long j0; int dj; uint count; };
// This dispatch runs the steps k in [s0, s1). The table has 2^bits buckets.
struct search_params { uint s0; uint s1; uint bits; uint cap; };
// A match of a giant step j and a baby step b.
struct search_cand { long j; uint b; uint pad; };

// Baby steps: fp[j] = fingerprint(N_j), and count the bucket of each.
// state[2 c], state[2 c + 1] hold N_k, N_{k+1} of chain c.
kernel void search_baby(device fq6* state [[buffer(0)]], constant fq6& sigma [[buffer(1)]],
                        constant f256* key [[buffer(2)]], device const search_chain* chains [[buffer(3)]],
                        constant search_params& p [[buffer(4)]], device ulong* fp [[buffer(5)]],
                        device atomic_uint* hist [[buffer(6)]], uint id [[thread_position_in_grid]]) {
    search_chain ch = chains[id];
    uint end = min(p.s1, ch.count);
    if (p.s0 >= end) return;
    fq6 a = state[2 * id], b = state[2 * id + 1];
    fq6 sg = sigma;
    for (uint k = p.s0; k < end; k++) {
        ulong f = fq6_fingerprint(a, key);
        fp[(uint)(ch.j0 + (long)ch.dj * (long)k)] = f;
        atomic_fetch_add_explicit(&hist[(uint)(f >> (64 - p.bits))], 1u, memory_order_relaxed);
        fq6 c = fq6_sub(fq6_mul(b, sg), a);
        a = b; b = c;
    }
    state[2 * id] = a; state[2 * id + 1] = b;
}

// Counting sort by the top bits: put entry base + id into its bucket.
kernel void search_scatter(device const ulong* fp [[buffer(0)]], device atomic_uint* cursor [[buffer(1)]],
                           constant uint& bits [[buffer(2)]], constant uint& base [[buffer(3)]],
                           device ulong* keys [[buffer(4)]], device uint* vals [[buffer(5)]],
                           uint id [[thread_position_in_grid]]) {
    uint i = base + id;
    ulong f = fp[i];
    uint pos = atomic_fetch_add_explicit(&cursor[(uint)(f >> (64 - bits))], 1u, memory_order_relaxed);
    keys[pos] = f;
    vals[pos] = i;
}

// Giant steps: look up each name in the table and append the matches.
kernel void search_giant(device fq6* state [[buffer(0)]], constant fq6& sigma [[buffer(1)]],
                         constant f256* key [[buffer(2)]], device const search_chain* chains [[buffer(3)]],
                         constant search_params& p [[buffer(4)]], device const uint* dir [[buffer(5)]],
                         device const ulong* keys [[buffer(6)]], device const uint* vals [[buffer(7)]],
                         device search_cand* out [[buffer(8)]], device atomic_uint* count [[buffer(9)]],
                         uint id [[thread_position_in_grid]]) {
    search_chain ch = chains[id];
    uint end = min(p.s1, ch.count);
    if (p.s0 >= end) return;
    fq6 a = state[2 * id], b = state[2 * id + 1];
    fq6 sg = sigma;
    for (uint k = p.s0; k < end; k++) {
        ulong f = fq6_fingerprint(a, key);
        uint h = (uint)(f >> (64 - p.bits));
        uint hi = dir[h + 1];
        for (uint i = dir[h]; i < hi; i++) {
            if (keys[i] == f) {
                uint s = atomic_fetch_add_explicit(count, 1u, memory_order_relaxed);
                if (s < p.cap) {
                    search_cand c; c.j = ch.j0 + (long)ch.dj * (long)k; c.b = vals[i]; c.pad = 0;
                    out[s] = c;
                }
            }
        }
        fq6 c = fq6_sub(fq6_mul(b, sg), a);
        a = b; b = c;
    }
    state[2 * id] = a; state[2 * id + 1] = b;
}

// Test kernels: out = a b, a - b, and the fingerprint of a.
kernel void fq6_mul_kernel(device const fq6* a [[buffer(0)]], device const fq6* b [[buffer(1)]],
                           device fq6* out [[buffer(2)]], uint id [[thread_position_in_grid]]) {
    out[id] = fq6_mul(a[id], b[id]);
}
kernel void fq6_sub_kernel(device const fq6* a [[buffer(0)]], device const fq6* b [[buffer(1)]],
                           device fq6* out [[buffer(2)]], uint id [[thread_position_in_grid]]) {
    out[id] = fq6_sub(a[id], b[id]);
}
kernel void fq6_fp_kernel(device const fq6* a [[buffer(0)]], constant f256* key [[buffer(1)]],
                          device ulong* out [[buffer(2)]], uint id [[thread_position_in_grid]]) {
    out[id] = fq6_fingerprint(a[id], key);
}
