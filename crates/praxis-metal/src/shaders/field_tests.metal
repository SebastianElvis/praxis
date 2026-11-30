// Kernels that test and time the field arithmetic.

kernel void fr_mul_kernel(device const f256* a [[buffer(0)]], device const f256* b [[buffer(1)]],
                          device f256* out [[buffer(2)]], uint id [[thread_position_in_grid]]) {
    out[id] = fr_mul(a[id], b[id]);
}
kernel void fq_mul_kernel(device const f256* a [[buffer(0)]], device const f256* b [[buffer(1)]],
                          device f256* out [[buffer(2)]], uint id [[thread_position_in_grid]]) {
    out[id] = fq_mul(a[id], b[id]);
}
kernel void fq_addsub_kernel(device const f256* a [[buffer(0)]], device const f256* b [[buffer(1)]],
                             device f256* out [[buffer(2)]], uint id [[thread_position_in_grid]]) {
    out[2 * id] = fq_add(a[id], b[id]);
    out[2 * id + 1] = fq_sub(a[id], b[id]);
}
kernel void fq2_mul_kernel(device const fq2* a [[buffer(0)]], device const fq2* b [[buffer(1)]],
                           device fq2* out [[buffer(2)]], uint id [[thread_position_in_grid]]) {
    out[id] = fq2_mul(a[id], b[id]);
}
// Throughput: each thread does `iters` dependent multiplications.
kernel void fr_mul_chain(device f256* a [[buffer(0)]], constant uint& iters [[buffer(1)]],
                         uint id [[thread_position_in_grid]]) {
    f256 x = a[id];
    f256 y = x;
    for (uint i = 0; i < iters; i++) { x = fr_mul(x, y); }
    a[id] = x;
}
