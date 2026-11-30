// Radix-2 NTT over Fr, and the pointwise kernels of the QAP quotients.
//
// `tw[j] = w^j` for `j < n / 2`, where `w` is a primitive `n`-th root.
// A DIT pass takes bit-reversed input and gives natural output.
// A DIF pass takes natural input and gives bit-reversed output.
// Stage `lm` joins halves of size `m = 2^lm` with the twiddle
// `w^(j n / 2m) = tw[j << (log_n - 1 - lm)]`.

// The number of elements in one threadgroup block of the local kernels.
#define NTT_LOCAL_MAX 512

inline uint ntt_bitrev(uint i, uint log_n) {
    return log_n == 0 ? 0 : (reverse_bits(i) >> (32 - log_n));
}

// `w^k` for `k < n`, from the hn table (`w^(n/2) = -1`).
inline f256 ntt_root_pow(device const f256* tw, uint k, uint log_n) {
    uint hn = (1u << log_n) >> 1;
    if (k < hn) return tw[k];
    return fr_neg(tw[k - hn]);
}

// One DIT stage. `p.x = lm`, `p.y = log_n`. Threads: `n / 2`.
kernel void ntt_dit_stage(device f256* a [[buffer(0)]], device const f256* tw [[buffer(1)]],
                          constant uint2& p [[buffer(2)]], uint t [[thread_position_in_grid]]) {
    uint lm = p.x;
    uint m = 1u << lm;
    uint j = t & (m - 1);
    uint i0 = ((t >> lm) << (lm + 1)) | j;
    uint i1 = i0 + m;
    f256 w = tw[j << (p.y - 1 - lm)];
    f256 u = a[i0];
    f256 v = fr_mul(a[i1], w);
    a[i0] = fr_add(u, v);
    a[i1] = fr_sub(u, v);
}

// One DIF stage. `p.x = lm`, `p.y = log_n`. Threads: `n / 2`.
kernel void ntt_dif_stage(device f256* a [[buffer(0)]], device const f256* tw [[buffer(1)]],
                          constant uint2& p [[buffer(2)]], uint t [[thread_position_in_grid]]) {
    uint lm = p.x;
    uint m = 1u << lm;
    uint j = t & (m - 1);
    uint i0 = ((t >> lm) << (lm + 1)) | j;
    uint i1 = i0 + m;
    f256 w = tw[j << (p.y - 1 - lm)];
    f256 u = a[i0];
    f256 v = a[i1];
    a[i0] = fr_add(u, v);
    a[i1] = fr_mul(fr_sub(u, v), w);
}

// The DIT stages `lm = 0 .. k - 1` on blocks of `2^k` elements in
// threadgroup memory. `p.x = k`, `p.y = log_n`. One threadgroup of
// `2^(k-1)` threads per block.
kernel void ntt_dit_local(device f256* a [[buffer(0)]], device const f256* tw [[buffer(1)]],
                          constant uint2& p [[buffer(2)]], uint tid [[thread_index_in_threadgroup]],
                          uint gid [[threadgroup_position_in_grid]]) {
    threadgroup f256 s[NTT_LOCAL_MAX];
    uint k = p.x;
    uint hn = 1u << (k - 1);
    uint base = gid << k;
    s[tid] = a[base + tid];
    s[tid + hn] = a[base + tid + hn];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint lm = 0; lm < k; lm++) {
        uint m = 1u << lm;
        uint j = tid & (m - 1);
        uint i0 = ((tid >> lm) << (lm + 1)) | j;
        uint i1 = i0 + m;
        f256 w = tw[j << (p.y - 1 - lm)];
        f256 u = s[i0];
        f256 v = fr_mul(s[i1], w);
        s[i0] = fr_add(u, v);
        s[i1] = fr_sub(u, v);
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    a[base + tid] = s[tid];
    a[base + tid + hn] = s[tid + hn];
}

// The DIF stages `lm = k - 1 .. 0` on blocks of `2^k` elements.
kernel void ntt_dif_local(device f256* a [[buffer(0)]], device const f256* tw [[buffer(1)]],
                          constant uint2& p [[buffer(2)]], uint tid [[thread_index_in_threadgroup]],
                          uint gid [[threadgroup_position_in_grid]]) {
    threadgroup f256 s[NTT_LOCAL_MAX];
    uint k = p.x;
    uint hn = 1u << (k - 1);
    uint base = gid << k;
    s[tid] = a[base + tid];
    s[tid + hn] = a[base + tid + hn];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint l = k; l > 0; l--) {
        uint lm = l - 1;
        uint m = 1u << lm;
        uint j = tid & (m - 1);
        uint i0 = ((tid >> lm) << (lm + 1)) | j;
        uint i1 = i0 + m;
        f256 w = tw[j << (p.y - 1 - lm)];
        f256 u = s[i0];
        f256 v = s[i1];
        s[i0] = fr_add(u, v);
        s[i1] = fr_mul(fr_sub(u, v), w);
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    a[base + tid] = s[tid];
    a[base + tid + hn] = s[tid + hn];
}

// `dst[bitrev(i)] = src[i]`. Threads: `n`.
kernel void ntt_bitrev(device const f256* src [[buffer(0)]], device f256* dst [[buffer(1)]],
                       constant uint& log_n [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    dst[ntt_bitrev(i, log_n)] = src[i];
}

struct ScaleArgs {
    f256 c;
    // gp[b] = g^(2^b)
    f256 gp[32];
};

// `a[i] = c g^i a[i]`. Threads: the length.
kernel void ntt_scale_pow(device f256* a [[buffer(0)]], constant ScaleArgs& s [[buffer(1)]],
                          uint i [[thread_position_in_grid]]) {
    f256 x = s.c;
    for (uint b = 0; b < 32 && (i >> b) != 0; b++) {
        f256 y = fr_mul(x, s.gp[b]);
        x = fr_select(x, y, 0u - ((i >> b) & 1u));
    }
    a[i] = fr_mul(a[i], x);
}

// `a[i] = a[i] f[i]`. Threads: the length.
kernel void fr_mul_into(device f256* a [[buffer(0)]], device const f256* f [[buffer(1)]],
                        uint i [[thread_position_in_grid]]) {
    a[i] = fr_mul(a[i], f[i]);
}

#define QAP_MAX_BLOCKS 64

struct VanArgs {
    f256 shift;
    uint log_n;
    uint nb;
    uint pad0;
    uint pad1;
    f256 c[QAP_MAX_BLOCKS];
    // In increasing order.
    uint logs[QAP_MAX_BLOCKS];
};

// `out[i] = prod_b (y^(2^logs[b]) - c[b])` at `y = shift w^bitrev(i)`:
// the vanishing polynomial of the blocks at position `i` of the coset
// `shift H`. Threads: the number of positions.
kernel void qap_vanish(device f256* out [[buffer(0)]], device const f256* tw [[buffer(1)]],
                       constant VanArgs& v [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    f256 y = fr_mul(v.shift, ntt_root_pow(tw, ntt_bitrev(i, v.log_n), v.log_n));
    f256 acc = fr_one();
    uint s = 0;
    for (uint b = 0; b < v.nb; b++) {
        while (s < v.logs[b]) {
            y = fr_sqr(y);
            s++;
        }
        acc = fr_mul(acc, fr_sub(y, v.c[b]));
    }
    out[i] = acc;
}

struct QuoArgs {
    f256 shift;
    f256 rho;
    // 1 / (g^n - 1) and its square.
    f256 cinv;
    f256 cinv2;
    uint log_n;
    uint pad[3];
};

// The quotient values at position `i` of the coset `g H`, from
// `G_a = A Z_Q`, `G_b = B Z_Q`, `G_r = R Z_Qr` (all at `y`):
//   `R(y)     = G_r Z_Pr / (g^n - 1)`               (written to `gr`),
//   `h_oth(y) = (G_a G_b Z_P / (g^n - 1)^2 - G_r / (g^n - 1)) (y - rho)` (written to `ga`).
// Threads: `n`.
kernel void qap_quot(device f256* ga [[buffer(0)]], device const f256* gb [[buffer(1)]],
                     device f256* gr [[buffer(2)]], device const f256* zp [[buffer(3)]],
                     device const f256* zpr [[buffer(4)]], device const f256* tw [[buffer(5)]],
                     constant QuoArgs& q [[buffer(6)]], uint i [[thread_position_in_grid]]) {
    f256 y = fr_mul(q.shift, ntt_root_pow(tw, ntt_bitrev(i, q.log_n), q.log_n));
    f256 r = gr[i];
    f256 t = fr_mul(fr_mul(fr_mul(ga[i], gb[i]), zp[i]), q.cinv2);
    t = fr_sub(t, fr_mul(r, q.cinv));
    ga[i] = fr_mul(t, fr_sub(y, q.rho));
    gr[i] = fr_mul(fr_mul(r, zpr[i]), q.cinv);
}
