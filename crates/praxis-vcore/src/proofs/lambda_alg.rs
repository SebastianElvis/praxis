//! The field algebra of `Comb` on the honest stack (Lemma 5.4), on plain values.
//! Paper: proof of Lemma 5.4 (Appendix B.1), Section 5.1.
use crate::math::modq::*;
use crate::proofs::field::*;
use crate::spec::alg::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// `x * (y * z) = (x * y) * z` and the other orders of three factors.
pub proof fn lemma_m3(x: int, y: int, z: int)
    ensures
        x * (y * z) == (x * y) * z,
        x * (y * z) == y * (x * z),
        x * (y * z) == (x * z) * y,
        x * y == y * x,
{
    assert(x * (y * z) == (x * y) * z) by (nonlinear_arith);
    assert(x * (y * z) == y * (x * z)) by (nonlinear_arith);
    assert(x * (y * z) == (x * z) * y) by (nonlinear_arith);
    assert(x * y == y * x) by (nonlinear_arith);
}

/// The two pairings of a main entry:
/// `e(F1_i, H1_j) + e(F2_i, H2_j) = (pi_k1 sc) (y_i H1_j + A_i H2_j)`, with
/// `F1 = pi_k1 y_i`, `F2 = pi_k1 (O12 y_i + O22 A_i)`, `H1 = sc (h1 - O12/O22 h2)`, `H2 = sc h2 / O22`.
pub proof fn lemma_pair_main(pk: int, y: int, a: int, h1: int, h2: int, sc: int, o12: int, o22: int)
    requires o22 % Q() != 0,
    ensures
        fadd(fmul(fmul(pk, y), fmul(sc, fsub(h1, fmul(fdiv(o12, o22), h2)))),
            fmul(fmul(pk, fadd(fmul(o12, y), fmul(o22, a))), fmul(sc, fdiv(h2, o22))))
            == fmul(fmul(pk, sc), fadd(fmul(y, h1), fmul(a, h2))),
{
    let io = finv(o22);
    lemma_inv(o22);
    lemma_q_pos();
    let lt = ea(em(em(ev(pk), ev(y)), em(ev(sc), es(ev(h1), em(em(ev(o12), ev(io)), ev(h2))))),
        em(em(ev(pk), ea(em(ev(o12), ev(y)), em(ev(o22), ev(a)))), em(ev(sc), em(ev(h2), ev(io)))));
    let rt = em(em(ev(pk), ev(sc)), ea(em(ev(y), ev(h1)), em(ev(a), ev(h2))));
    reveal_with_fuel(fe, 6);
    reveal_with_fuel(ie, 6);
    let k = pk * sc;
    let xx = h1 - (o12 * io) * h2;
    let zz = o12 * y + o22 * a;
    let ww = h2 * io;
    assert((pk * y) * (sc * xx) == k * (y * xx)) by (nonlinear_arith) requires k == pk * sc;
    assert((pk * zz) * (sc * ww) == k * (zz * ww)) by (nonlinear_arith) requires k == pk * sc;
    lemma_d(y, h1, (o12 * io) * h2);
    lemma_d(ww, o12 * y, o22 * a);
    let mm = (o12 * y) * (h2 * io);
    assert(y * ((o12 * io) * h2) == (o12 * y) * (h2 * io)) by (nonlinear_arith);
    assert((o22 * a) * (h2 * io) == (o22 * io) * (a * h2)) by (nonlinear_arith);
    let t = (o22 * io) * (a * h2);
    // ie(lt) = k (y h1 - mm) + k (mm + t) = k (y h1 + t).
    lemma_d(k, y * h1, mm);
    lemma_d(k, mm, t);
    assert(ie(lt) == k * (y * h1) + k * t);
    // k t = k (a h2) + (o22 io - 1) k (a h2).
    lemma_d(a * h2, o22 * io, 1);
    assert(k * t == k * (a * h2) + (o22 * io - 1) * (k * (a * h2))) by {
        assert(k * ((o22 * io) * (a * h2)) == (o22 * io) * (k * (a * h2))) by (nonlinear_arith);
        lemma_d(k * (a * h2), o22 * io, 1);
        assert(1 * (k * (a * h2)) == k * (a * h2));
    }
    lemma_d(k, y * h1, a * h2);
    assert(ie(rt) == k * (y * h1 + a * h2));
    assert(ie(lt) == ie(rt) + (o22 * io - 1) * (k * (a * h2)));
    lemma_sub_mod_noop(o22 * io, 1, Q());
    lemma_small_mod(1, Q() as nat);
    lemma_small_mod(0, Q() as nat);
    lemma_fe_eq_mod(lt, rt, o22 * io - 1, k * (a * h2));
}

/// One term of the main double sum, split over `j`:
/// `w x_i x_j k (y h1 + a h2) = (w k x_i y) (x_j h1) + (w k x_i a) (x_j h2)`.
pub proof fn lemma_term_j(w: int, xi: int, xj: int, k: int, y: int, h1: int, a: int, h2: int)
    ensures
        fmul(fmul(w, fmul(xi, xj)), fmul(k, fadd(fmul(y, h1), fmul(a, h2)))) % Q()
            == (fmul(fmul(fmul(w, k), xi), y) * fmul(xj, h1) + fmul(fmul(fmul(w, k), xi), a) * fmul(xj, h2)) % Q(),
{
    let lt = em(em(ev(w), em(ev(xi), ev(xj))), em(ev(k), ea(em(ev(y), ev(h1)), em(ev(a), ev(h2)))));
    let ca = em(em(em(ev(w), ev(k)), ev(xi)), ev(y));
    let cb = em(em(em(ev(w), ev(k)), ev(xi)), ev(a));
    let rt = ea(em(ca, em(ev(xj), ev(h1))), em(cb, em(ev(xj), ev(h2))));
    reveal_with_fuel(fe, 5);
    reveal_with_fuel(ie, 5);
    let u = w * (xi * xj);
    lemma_d(k, y * h1, a * h2);
    lemma_d(u, k * (y * h1), k * (a * h2));
    assert(u * (k * (y * h1)) == (((w * k) * xi) * y) * (xj * h1)) by {
        assert(u * (k * (y * h1)) == (u * k) * (y * h1)) by (nonlinear_arith);
        assert(u * k == ((w * k) * xi) * xj) by (nonlinear_arith) requires u == w * (xi * xj);
        let v = (w * k) * xi;
        assert((v * xj) * (y * h1) == (v * y) * (xj * h1)) by (nonlinear_arith);
    }
    assert(u * (k * (a * h2)) == (((w * k) * xi) * a) * (xj * h2)) by {
        assert(u * (k * (a * h2)) == (u * k) * (a * h2)) by (nonlinear_arith);
        assert(u * k == ((w * k) * xi) * xj) by (nonlinear_arith) requires u == w * (xi * xj);
        let v = (w * k) * xi;
        assert((v * xj) * (a * h2) == (v * a) * (xj * h2)) by (nonlinear_arith);
    }
    assert(ie(lt) == ie(rt));
    lemma_fe_eq(lt, rt);
    lemma_fe_ie(rt);
    lemma_fe_ie(ca);
    lemma_fe_ie(cb);
    lemma_fe_ie(em(ev(xj), ev(h1)));
    lemma_fe_ie(em(ev(xj), ev(h2)));
    let a1 = fe(ca);
    let b1 = fe(cb);
    let f1 = fmul(xj, h1);
    let f2 = fmul(xj, h2);
    lemma_eqm_ops(a1, ie(ca), f1, xj * h1);
    lemma_eqm_ops(b1, ie(cb), f2, xj * h2);
    lemma_eqm_ops(a1 * f1, ie(ca) * (xj * h1), b1 * f2, ie(cb) * (xj * h2));
}

/// One row of the main double sum, split over `i`:
/// `(w k x_i y) H1 + (w k x_i a) H2 = (w k H1) (x_i y) + (w k H2) (x_i a)`.
pub proof fn lemma_term_i(w: int, k: int, xi: int, y: int, a: int, hh1: int, hh2: int)
    ensures
        fadd(fmul(fmul(fmul(fmul(w, k), xi), y), hh1), fmul(fmul(fmul(fmul(w, k), xi), a), hh2)) % Q()
            == (fmul(fmul(w, k), hh1) * fmul(xi, y) + fmul(fmul(w, k), hh2) * fmul(xi, a)) % Q(),
{
    let wk = em(ev(w), ev(k));
    let lt = ea(em(em(em(wk, ev(xi)), ev(y)), ev(hh1)), em(em(em(wk, ev(xi)), ev(a)), ev(hh2)));
    let rt = ea(em(em(wk, ev(hh1)), em(ev(xi), ev(y))), em(em(wk, ev(hh2)), em(ev(xi), ev(a))));
    reveal_with_fuel(fe, 5);
    reveal_with_fuel(ie, 5);
    let q = w * k;
    assert(((q * xi) * y) * hh1 == (q * hh1) * (xi * y)) by (nonlinear_arith);
    assert(((q * xi) * a) * hh2 == (q * hh2) * (xi * a)) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
    lemma_fe_ie(rt);
    let r1 = em(wk, ev(hh1));
    let r2 = em(wk, ev(hh2));
    lemma_fe_ie(r1);
    lemma_fe_ie(r2);
    lemma_fe_ie(em(ev(xi), ev(y)));
    lemma_fe_ie(em(ev(xi), ev(a)));
    lemma_eqm_ops(fe(r1), ie(r1), fmul(xi, y), xi * y);
    lemma_eqm_ops(fe(r2), ie(r2), fmul(xi, a), xi * a);
    lemma_eqm_ops(fe(r1) * fmul(xi, y), ie(r1) * (xi * y), fe(r2) * fmul(xi, a), ie(r2) * (xi * a));
}

proof fn lemma_main_left(q: int, s: int, rx: int, ax: int, bx: int, yx: int, th: int)
    ensures
        (q * ((s * rx + s * ax) + 1 * th)) * yx + (q * (s * bx + (-s) * yx)) * ax
            == q * ((s * rx) * yx) + q * (th * yx) + q * ((s * bx) * ax),
{
    assert(1 * th == th);
    lemma_d(q, s * rx + s * ax, th);
    lemma_d(q, s * rx, s * ax);
    lemma_d(yx, q * (s * rx) + q * (s * ax), q * th);
    lemma_d(yx, q * (s * rx), q * (s * ax));
    lemma_m3(q, s * rx, yx);
    lemma_m3(q, s * ax, yx);
    lemma_m3(q, th, yx);
    lemma_d(q, s * bx, (-s) * yx);
    lemma_d(ax, q * (s * bx), q * ((-s) * yx));
    lemma_m3(q, s * bx, ax);
    assert((q * ((-s) * yx)) * ax == -(q * ((s * ax) * yx))) by (nonlinear_arith);
}

proof fn lemma_main_right(xi: int, pk: int, sc: int, s: int, rx: int, ax: int, bx: int, yx: int, th: int)
    ensures
        sc * (xi * ((pk * s) * (yx * rx + ax * bx) + pk * (yx * th)))
            == (xi * (pk * sc)) * ((s * rx) * yx) + (xi * (pk * sc)) * (th * yx) + (xi * (pk * sc)) * ((s * bx) * ax),
{
    let g = pk * s;
    lemma_d(g, yx * rx, ax * bx);
    lemma_d(xi, g * (yx * rx + ax * bx), pk * (yx * th));
    lemma_d(xi, g * (yx * rx), g * (ax * bx));
    lemma_d(sc, xi * (g * (yx * rx)) + xi * (g * (ax * bx)), xi * (pk * (yx * th)));
    lemma_d(sc, xi * (g * (yx * rx)), xi * (g * (ax * bx)));
    assert(sc * (xi * (g * (yx * rx))) == (xi * (pk * sc)) * ((s * rx) * yx)) by (nonlinear_arith) requires g == pk * s;
    assert(sc * (xi * (g * (ax * bx))) == (xi * (pk * sc)) * ((s * bx) * ax)) by (nonlinear_arith) requires g == pk * s;
    assert(sc * (xi * (pk * (yx * th))) == (xi * (pk * sc)) * (th * yx)) by (nonlinear_arith);
}

/// The scalar identity of one cell's main term:
/// `(w k H1) Y + (w k H2) A = sc xi (gamma (Y R + A B) + pi_k1 Y Theta)`, with
/// `w = xi`, `k = pi_k1 sc`, `H1 = s R + s A + Theta`, `H2 = s B - s Y`, `gamma = pi_k1 s`.
pub proof fn lemma_main_scalar(xi: int, pk: int, sc: int, s: int, rx: int, ax: int, bx: int, yx: int, th: int)
    ensures ({
        let w = xi;
        let k = fmul(pk, sc);
        let hh1 = fadd(fadd(fmul(s, rx), fmul(s, ax)), fmul(1, th));
        let hh2 = fadd(fmul(s, bx), fmul(-s, yx));
        fadd(fmul(fmul(fmul(w, k), hh1), yx), fmul(fmul(fmul(w, k), hh2), ax))
            == fmul(sc, fmul(xi, fadd(fmul(fmul(pk, s), fadd(fmul(yx, rx), fmul(ax, bx))), fmul(pk, fmul(yx, th)))))
    }),
{
    let wk = em(ev(xi), em(ev(pk), ev(sc)));
    let h1t = ea(ea(em(ev(s), ev(rx)), em(ev(s), ev(ax))), em(ev(1), ev(th)));
    let h2t = ea(em(ev(s), ev(bx)), em(ev(-s), ev(yx)));
    let lt = ea(em(em(wk, h1t), ev(yx)), em(em(wk, h2t), ev(ax)));
    let rt = em(ev(sc), em(ev(xi), ea(em(em(ev(pk), ev(s)), ea(em(ev(yx), ev(rx)), em(ev(ax), ev(bx)))), em(ev(pk), em(ev(yx), ev(th))))));
    reveal_with_fuel(fe, 9);
    reveal_with_fuel(ie, 9);
    lemma_main_left(xi * (pk * sc), s, rx, ax, bx, yx, th);
    lemma_main_right(xi, pk, sc, s, rx, ax, bx, yx, th);
    assert(ie(lt) == ie(rt));
    lemma_fe_eq(lt, rt);
}

/// `x (s (r + a) + th) = s (x r) + s (x a) + 1 (x th)` mod q.
pub proof fn lemma_h1_term(x: int, s: int, r: int, a: int, th: int)
    ensures fmul(x, fadd(fmul(s, fadd(r, a)), th)) % Q() == (s * fmul(x, r) + s * fmul(x, a) + 1 * fmul(x, th)) % Q(),
{
    let lt = em(ev(x), ea(em(ev(s), ea(ev(r), ev(a))), ev(th)));
    let rt = ea(ea(em(ev(s), em(ev(x), ev(r))), em(ev(s), em(ev(x), ev(a)))), em(ev(1), em(ev(x), ev(th))));
    reveal_with_fuel(fe, 5);
    reveal_with_fuel(ie, 5);
    lemma_d(s, r, a);
    lemma_d(x, s * r + s * a, th);
    lemma_d(x, s * r, s * a);
    lemma_m3(x, s, r);
    lemma_m3(x, s, a);
    lemma_m3(s, x, r);
    lemma_m3(s, x, a);
    assert(1 * (x * th) == x * th);
    assert(ie(lt) == ie(rt));
    lemma_fe_eq(lt, rt);
    lemma_fe_ie(rt);
    lemma_eqm_ops(s, s, fmul(x, r), x * r);
    lemma_eqm_ops(s, s, fmul(x, a), x * a);
    lemma_eqm_ops(1, 1, fmul(x, th), x * th);
    lemma_eqm_ops(s * fmul(x, r), s * (x * r), s * fmul(x, a), s * (x * a));
    lemma_eqm_ops(s * fmul(x, r) + s * fmul(x, a), s * (x * r) + s * (x * a), 1 * fmul(x, th), 1 * (x * th));
}

/// `x (s (b - y)) = s (x b) + (-s) (x y)` mod q.
pub proof fn lemma_h2_term(x: int, s: int, b: int, y: int)
    ensures fmul(x, fmul(s, fsub(b, y))) % Q() == (s * fmul(x, b) + (-s) * fmul(x, y)) % Q(),
{
    let lt = em(ev(x), em(ev(s), es(ev(b), ev(y))));
    let rt = ea(em(ev(s), em(ev(x), ev(b))), em(ev(-s), em(ev(x), ev(y))));
    reveal_with_fuel(fe, 4);
    reveal_with_fuel(ie, 4);
    lemma_d(s, b, y);
    lemma_d(x, s * b, s * y);
    lemma_m3(x, s, b);
    lemma_m3(x, s, y);
    lemma_m3(s, x, b);
    lemma_m3(s, x, y);
    lemma_d(x * y, s, 0);
    assert((-s) * (x * y) == -(s * (x * y))) by (nonlinear_arith);
    assert(ie(lt) == ie(rt));
    lemma_fe_eq(lt, rt);
    lemma_fe_ie(rt);
    lemma_eqm_ops(s, s, fmul(x, b), x * b);
    lemma_eqm_ops(-s, -s, fmul(x, y), x * y);
    lemma_eqm_ops(s * fmul(x, b), s * (x * b), (-s) * fmul(x, y), (-s) * (x * y));
}

/// The QAP part of one cell:
/// `main - quo - rem = sc y r (xi g) + sc y (xi pk th) + sc xi g l` when `ab - l = hq zc + z0 rt`.
pub proof fn lemma_qap_alg(sc: int, xi: int, g: int, y: int, r: int, ab: int, pk: int, th: int,
    hq: int, zc: int, z0: int, rt: int, l: int)
    requires fsub(ab, l) == fadd(fmul(hq, zc), fmul(z0, rt)),
    ensures
        fsub(fsub(fmul(sc, fmul(xi, fadd(fmul(g, fadd(fmul(y, r), ab)), fmul(pk, fmul(y, th))))),
            fmul(fmul(sc, fmul(g, zc)), fmul(xi, hq))), fmul(fmul(sc, fmul(g, z0)), fmul(xi, rt)))
            == fadd(fadd(fmul(fmul(sc, fmul(y, r)), fmul(xi, g)), fmul(fmul(sc, y), fmul(xi, fmul(pk, th)))), fmul(sc, fmul(xi, fmul(g, l)))),
{
    lemma_q_pos();
    let mt = em(ev(sc), em(ev(xi), ea(em(ev(g), ea(em(ev(y), ev(r)), ev(ab))), em(ev(pk), em(ev(y), ev(th))))));
    let qt = em(em(ev(sc), em(ev(g), ev(zc))), em(ev(xi), ev(hq)));
    let rtt = em(em(ev(sc), em(ev(g), ev(z0))), em(ev(xi), ev(rt)));
    let lt = es(es(mt, qt), rtt);
    let ft = ea(ea(em(em(ev(sc), em(ev(y), ev(r))), em(ev(xi), ev(g))), em(em(ev(sc), ev(y)), em(ev(xi), em(ev(pk), ev(th))))),
        em(ev(sc), em(ev(xi), em(ev(g), ev(l)))));
    reveal_with_fuel(fe, 11);
    reveal_with_fuel(ie, 11);
    let k = sc * (xi * g);
    // The expansion of the main term.
    lemma_d(g, y * r, ab);
    lemma_d(xi, g * (y * r) + g * ab, pk * (y * th));
    lemma_d(xi, g * (y * r), g * ab);
    lemma_d(sc, xi * (g * (y * r)) + xi * (g * ab), xi * (pk * (y * th)));
    lemma_d(sc, xi * (g * (y * r)), xi * (g * ab));
    let t1 = (sc * (y * r)) * (xi * g);
    let t2 = (sc * y) * (xi * (pk * th));
    assert(sc * (xi * (g * (y * r))) == (sc * (y * r)) * (xi * g)) by (nonlinear_arith);
    assert(sc * (xi * (pk * (y * th))) == (sc * y) * (xi * (pk * th))) by (nonlinear_arith);
    assert(sc * (xi * (g * ab)) == k * ab) by (nonlinear_arith) requires k == sc * (xi * g);
    assert((sc * (g * zc)) * (xi * hq) == k * (hq * zc)) by (nonlinear_arith) requires k == sc * (xi * g);
    assert((sc * (g * z0)) * (xi * rt) == k * (z0 * rt)) by (nonlinear_arith) requires k == sc * (xi * g);
    assert(sc * (xi * (g * l)) == k * l) by (nonlinear_arith) requires k == sc * (xi * g);
    assert(ie(lt) == t1 + k * ab + t2 - k * (hq * zc) - k * (z0 * rt));
    assert(ie(ft) == t1 + t2 + k * l);
    // ab - l - hq zc - z0 rt = 0 mod q.
    let dl = ab - l - (hq * zc + z0 * rt);
    lemma_mod_noops(ab, l);
    lemma_mod_noops(hq, zc);
    lemma_mod_noops(z0, rt);
    lemma_eqm_ops(fmul(hq, zc), hq * zc, fmul(z0, rt), z0 * rt);
    lemma_eqm_mod(fmul(hq, zc) + fmul(z0, rt));
    assert((ab - l) % Q() == (hq * zc + z0 * rt) % Q());
    lemma_sub_mod_noop(ab - l, hq * zc + z0 * rt, Q());
    lemma_small_mod(0, Q() as nat);
    assert(dl % Q() == 0);
    lemma_d(k, ab - l, hq * zc + z0 * rt);
    lemma_d(k, ab, l);
    lemma_d(k, hq * zc, z0 * rt);
    assert(k * dl == k * ab - k * l - (k * (hq * zc) + k * (z0 * rt)));
    lemma_m3(dl, k, 1);
    assert(ie(lt) == ie(ft) + dl * k);
    lemma_fe_eq_mod(lt, ft, dl, k);
}

/// A pairing of `Y_i` with a cancellation base:
/// `(x_i t) e([zeta'' y_i]_1, [sc kp u^e / zeta'']_2) = (sc kp) (t u^e) (x_i y_i)`.
pub proof fn lemma_gy_pair(xi: int, t: int, z: int, y: int, sc: int, kp: int, ue: int)
    requires z % Q() != 0,
    ensures
        fmul(fmul(xi, t), fmul(fmul(z, y), fmul(sc, fdiv(fmul(kp, ue), z)))) % Q()
            == (fmul(fmul(sc, kp), fmul(t, ue)) * fmul(xi, y)) % Q(),
{
    lemma_q_pos();
    let iz = finv(z);
    lemma_inv(z);
    let lt = em(em(ev(xi), ev(t)), em(em(ev(z), ev(y)), em(ev(sc), em(em(ev(kp), ev(ue)), ev(iz)))));
    let rt = em(em(em(ev(sc), ev(kp)), em(ev(t), ev(ue))), em(ev(xi), ev(y)));
    reveal_with_fuel(fe, 6);
    reveal_with_fuel(ie, 6);
    let pp = ((sc * kp) * (t * ue)) * (xi * y);
    assert(ie(lt) == (z * iz) * pp) by {
        let a1 = xi * t;
        let a2 = z * y;
        let a3 = sc * ((kp * ue) * iz);
        assert(a1 * (a2 * a3) == (z * iz) * ((xi * y) * (t * (sc * (kp * ue))))) by {
            assert(a2 * a3 == (z * iz) * (y * (sc * (kp * ue)))) by (nonlinear_arith) requires a2 == z * y, a3 == sc * ((kp * ue) * iz);
            let b = y * (sc * (kp * ue));
            assert(a1 * ((z * iz) * b) == (z * iz) * (a1 * b)) by (nonlinear_arith);
            assert(a1 * b == (xi * y) * (t * (sc * (kp * ue)))) by (nonlinear_arith) requires a1 == xi * t, b == y * (sc * (kp * ue));
        }
        assert((xi * y) * (t * (sc * (kp * ue))) == pp) by (nonlinear_arith) requires pp == ((sc * kp) * (t * ue)) * (xi * y);
    }
    assert((z * iz) * pp == pp + (z * iz - 1) * pp) by (nonlinear_arith);
    lemma_sub_mod_noop(z * iz, 1, Q());
    lemma_small_mod(1, Q() as nat);
    lemma_small_mod(0, Q() as nat);
    lemma_fe_eq_mod(lt, rt, z * iz - 1, pp);
    lemma_canon_mod(fe(lt));
    lemma_fe_ie(rt);
    let r1 = em(em(ev(sc), ev(kp)), em(ev(t), ev(ue)));
    lemma_fe_ie(r1);
    lemma_fe_ie(em(ev(xi), ev(y)));
    lemma_eqm_ops(fe(r1), ie(r1), fmul(xi, y), xi * y);
}

/// `((sc kp) y) h = (sc (pi y)) (eta (P h))` for `kp = (pi eta) P`.
pub proof fn lemma_tie_scalar(sc: int, pi: int, eta: int, pp: int, y: int, h: int)
    ensures fmul(fmul(fmul(sc, fmul(fmul(pi, eta), pp)), y), h) == fmul(fmul(sc, fmul(pi, y)), fmul(eta, fmul(pp, h))),
{
    let lt = em(em(em(ev(sc), em(em(ev(pi), ev(eta)), ev(pp))), ev(y)), ev(h));
    let rt = em(em(ev(sc), em(ev(pi), ev(y))), em(ev(eta), em(ev(pp), ev(h))));
    reveal_with_fuel(fe, 6);
    reveal_with_fuel(ie, 6);
    let a = sc * pi;
    assert(sc * ((pi * eta) * pp) == a * (eta * pp)) by (nonlinear_arith) requires a == sc * pi;
    assert((a * (eta * pp)) * y == (a * y) * (eta * pp)) by (nonlinear_arith);
    assert(((a * y) * (eta * pp)) * h == (a * y) * (eta * (pp * h))) by (nonlinear_arith);
    assert(sc * (pi * y) == a * y) by (nonlinear_arith) requires a == sc * pi;
    assert(ie(lt) == ie(rt));
    lemma_fe_eq(lt, rt);
}

/// `((sc (pi cv)) y) X = (sc (pi y)) (cv X)`.
pub proof fn lemma_cross_scalar(sc: int, pi: int, cv: int, y: int, xx: int)
    ensures fmul(fmul(fmul(sc, fmul(pi, cv)), y), xx) == fmul(fmul(sc, fmul(pi, y)), fmul(cv, xx)),
{
    let lt = em(em(em(ev(sc), em(ev(pi), ev(cv))), ev(y)), ev(xx));
    let rt = em(em(ev(sc), em(ev(pi), ev(y))), em(ev(cv), ev(xx)));
    reveal_with_fuel(fe, 5);
    reveal_with_fuel(ie, 5);
    let a = sc * pi;
    assert(sc * (pi * cv) == a * cv) by (nonlinear_arith) requires a == sc * pi;
    assert(((a * cv) * y) * xx == (a * y) * (cv * xx)) by (nonlinear_arith);
    assert(sc * (pi * y) == a * y) by (nonlinear_arith) requires a == sc * pi;
    lemma_fe_eq(lt, rt);
}

/// `xi ((pk (sc s)) Y) = (sc Y) (xi (pk s))`.
pub proof fn lemma_psi_scalar(xi: int, pk: int, sc: int, s: int, y: int)
    ensures fmul(xi, fmul(fmul(pk, fmul(sc, s)), y)) == fmul(fmul(sc, y), fmul(xi, fmul(pk, s))),
{
    let lt = em(ev(xi), em(em(ev(pk), em(ev(sc), ev(s))), ev(y)));
    let rt = em(em(ev(sc), ev(y)), em(ev(xi), em(ev(pk), ev(s))));
    reveal_with_fuel(fe, 5);
    reveal_with_fuel(ie, 5);
    let g = pk * s;
    assert(pk * (sc * s) == sc * g) by (nonlinear_arith) requires g == pk * s;
    assert(xi * ((sc * g) * y) == (sc * y) * (xi * g)) by (nonlinear_arith);
    lemma_fe_eq(lt, rt);
}

/// The final sum of Lemma 5.4:
/// `(sc Y R) CG + (sc Y) (pi (T + C)) + sc K - (sc (pi Y)) T - (sc (pi Y)) C = sc (K + R (Y CG))`.
pub proof fn lemma_final_alg(sc: int, y: int, r: int, cg: int, pi: int, t: int, c: int, kk: int)
    ensures
        fsub(fsub(fadd(fadd(fmul(fmul(sc, fmul(y, r)), cg), fmul(fmul(sc, y), fmul(pi, fadd(t, c)))), kk),
            fmul(fmul(sc, fmul(pi, y)), t)), fmul(fmul(sc, fmul(pi, y)), c))
            == fadd(fmul(fmul(sc, fmul(y, r)), cg), kk),
{
    let lt = es(es(ea(ea(em(em(ev(sc), em(ev(y), ev(r))), ev(cg)), em(em(ev(sc), ev(y)), em(ev(pi), ea(ev(t), ev(c))))), ev(kk)),
        em(em(ev(sc), em(ev(pi), ev(y))), ev(t))), em(em(ev(sc), em(ev(pi), ev(y))), ev(c)));
    let rt = ea(em(em(ev(sc), em(ev(y), ev(r))), ev(cg)), ev(kk));
    reveal_with_fuel(fe, 8);
    reveal_with_fuel(ie, 8);
    let a = sc * y;
    lemma_d(pi, t, c);
    lemma_d(a, pi * t, pi * c);
    assert(a * (pi * t) == (sc * (pi * y)) * t) by (nonlinear_arith) requires a == sc * y;
    assert(a * (pi * c) == (sc * (pi * y)) * c) by (nonlinear_arith) requires a == sc * y;
    assert(ie(lt) == ie(rt));
    lemma_fe_eq(lt, rt);
}

} // verus!
