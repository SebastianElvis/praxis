//! The byte framing of a ciphertext.
//!
//! A ciphertext is the magic `PRAXISv1` and then a list of fields. A
//! layout gives the kind of each field:
//! - `Raw`: a `u64` length `n`, then `n` bytes.
//! - `Elems { size }`: a `u64` count `n`, then `n * size` bytes.
//! - `Fixed { size }`: exactly `size` bytes.
//!
//! Lengths are little-endian. `encode` is the spec of the format. The proofs
//! show that `parse` accepts exactly the outputs of `encode`, and that it
//! cannot panic or overflow on any input. The decoding of group elements
//! stays outside this crate.
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use crate::math::le::*;
use vstd::prelude::*;

verus! {

broadcast use lemma_le_bytes_len;

/// The kind of one field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldKind {
    Raw,
    Elems { size: usize },
    Fixed { size: usize },
}

/// Why `parse` rejects the input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParseError {
    /// The input does not start with the magic.
    BadMagic,
    /// The input ends before a length or a fixed field.
    Truncated,
    /// A length is larger than the rest of the input or than the limit.
    TooLong,
    /// A count is not the expected count.
    Count,
    /// Bytes remain after the last field.
    Trailing,
    /// The list of expected counts and the layout have different lengths.
    Layout,
}

// ---------------------------------------------------------------- spec

/// The magic `PRAXISv1`.
pub open spec fn magic() -> Seq<u8> {
    seq![0x50u8, 0x52u8, 0x41u8, 0x58u8, 0x49u8, 0x53u8, 0x76u8, 0x31u8]
}

/// The value of one field: the count and the payload bytes.
pub type FieldVal = (int, Seq<u8>);


/// The value fits the kind. A `Fixed` field has the count 1.
pub open spec fn valid_field(k: FieldKind, v: FieldVal) -> bool {
    match k {
        FieldKind::Raw => 0 <= v.0 < U64_END() && v.1.len() == v.0,
        FieldKind::Elems { size } => 0 <= v.0 < U64_END() && v.1.len() == v.0 * size,
        FieldKind::Fixed { size } => v.0 == 1 && v.1.len() == size,
    }
}

/// Every value fits its kind.
pub open spec fn valid(l: Seq<FieldKind>, v: Seq<FieldVal>) -> bool {
    l.len() == v.len() && forall|i: int| 0 <= i < l.len() ==> #[trigger] valid_field(l[i], v[i])
}

/// The number of bytes before the payload of a field.
pub open spec fn header(k: FieldKind) -> int {
    match k {
        FieldKind::Fixed { .. } => 0,
        _ => 8,
    }
}

/// The bytes of one field.
pub open spec fn encode_field(k: FieldKind, v: FieldVal) -> Seq<u8> {
    match k {
        FieldKind::Fixed { .. } => v.1,
        _ => le_bytes(v.0 as nat, 8) + v.1,
    }
}

/// The bytes of a list of fields.
pub open spec fn encode_fields(l: Seq<FieldKind>, v: Seq<FieldVal>) -> Seq<u8>
    decreases l.len(),
{
    if l.len() == 0 || v.len() == 0 {
        Seq::empty()
    } else {
        encode_field(l[0], v[0]) + encode_fields(l.drop_first(), v.drop_first())
    }
}

/// The bytes of a ciphertext with layout `l` and values `v`.
pub open spec fn encode(l: Seq<FieldKind>, v: Seq<FieldVal>) -> Seq<u8> {
    magic() + encode_fields(l, v)
}

/// Each count with an expected value has that value.
pub open spec fn matches_expected(e: Seq<Option<u64>>, v: Seq<FieldVal>) -> bool {
    e.len() == v.len() && forall|i: int| 0 <= i < v.len() && (#[trigger] e[i]) is Some ==> e[i]->0 as int == v[i].0
}

/// `bytes` is the encoding of the valid values `v`, with the expected counts.
pub open spec fn is_encoding(l: Seq<FieldKind>, bytes: Seq<u8>, e: Seq<Option<u64>>, v: Seq<FieldVal>) -> bool {
    valid(l, v) && matches_expected(e, v) && bytes == encode(l, v)
}

/// The start of the payload of field `i`.
pub open spec fn field_start(l: Seq<FieldKind>, v: Seq<FieldVal>, i: int) -> int {
    8 + encode_fields(l.take(i), v.take(i)).len() + header(l[i])
}

/// For each field: the payload start, the payload length, and the count.
pub open spec fn ranges(l: Seq<FieldKind>, v: Seq<FieldVal>) -> Seq<(int, int, int)> {
    Seq::new(l.len(), |i: int| (field_start(l, v, i), v[i].1.len() as int, v[i].0))
}

/// The output of `parse` as integers.
pub open spec fn rview(r: Seq<(usize, usize, u64)>) -> Seq<(int, int, int)> {
    Seq::new(r.len(), |i: int| (r[i].0 as int, r[i].1 as int, r[i].2 as int))
}

/// The field values that the ranges `r` select in `bytes`.
pub open spec fn values_of(bytes: Seq<u8>, r: Seq<(int, int, int)>) -> Seq<FieldVal> {
    Seq::new(r.len(), |i: int| (r[i].2, bytes.subrange(r[i].0, r[i].0 + r[i].1)))
}

/// Some values that `bytes` encodes, if such values exist.
pub open spec fn pick(l: Seq<FieldKind>, bytes: Seq<u8>, e: Seq<Option<u64>>) -> Seq<FieldVal> {
    choose|v: Seq<FieldVal>| is_encoding(l, bytes, e, v)
}

// ---------------------------------------------------------------- lemmas

pub proof fn lemma_push(l: Seq<FieldKind>, v: Seq<FieldVal>, k: FieldKind, x: FieldVal)
    requires l.len() == v.len(),
    ensures encode_fields(l.push(k), v.push(x)) == encode_fields(l, v) + encode_field(k, x),
    decreases l.len(),
{
    reveal_with_fuel(encode_fields, 2);
    if l.len() == 0 {
        assert(l.push(k).drop_first() =~= l);
        assert(encode_fields(l.push(k), v.push(x)) =~= encode_fields(l, v) + encode_field(k, x));
    } else {
        lemma_push(l.drop_first(), v.drop_first(), k, x);
        assert(l.push(k).drop_first() =~= l.drop_first().push(k));
        assert(v.push(x).drop_first() =~= v.drop_first().push(x));
        assert(encode_fields(l.push(k), v.push(x)) =~= encode_fields(l, v) + encode_field(k, x));
    }
}

pub proof fn lemma_split(l: Seq<FieldKind>, v: Seq<FieldVal>, i: int)
    requires l.len() == v.len(), 0 <= i <= l.len(),
    ensures encode_fields(l, v) == encode_fields(l.take(i), v.take(i)) + encode_fields(l.skip(i), v.skip(i)),
    decreases i,
{
    if i == 0 {
        assert(l.skip(0) =~= l);
        assert(v.skip(0) =~= v);
        assert(encode_fields(l, v) =~= encode_fields(l.take(0), v.take(0)) + encode_fields(l, v));
    } else {
        lemma_split(l.drop_first(), v.drop_first(), i - 1);
        assert(l.take(i).drop_first() =~= l.drop_first().take(i - 1));
        assert(v.take(i).drop_first() =~= v.drop_first().take(i - 1));
        assert(l.drop_first().skip(i - 1) =~= l.skip(i));
        assert(v.drop_first().skip(i - 1) =~= v.skip(i));
        assert(encode_fields(l, v) =~= encode_fields(l.take(i), v.take(i)) + encode_fields(l.skip(i), v.skip(i)));
    }
}

/// In an encoding, field `i` sits at offset `8 + |fields before i|`.
pub proof fn lemma_at(l: Seq<FieldKind>, bytes: Seq<u8>, e: Seq<Option<u64>>, v: Seq<FieldVal>, i: int)
    requires 0 <= i < l.len(),
    ensures
        is_encoding(l, bytes, e, v) ==> ({
            let p = 8 + encode_fields(l.take(i), v.take(i)).len() as int;
            let f = encode_field(l[i], v[i]);
            &&& p + f.len() <= bytes.len()
            &&& bytes.subrange(p, p + f.len()) == f
            &&& valid_field(l[i], v[i])
            &&& (e[i] is Some ==> e[i]->0 as int == v[i].0)
            &&& (!(l[i] is Fixed) ==> p + 8 <= bytes.len() && le_val(bytes.subrange(p, p + 8)) == v[i].0)
        }),
{
    if is_encoding(l, bytes, e, v) {
        let p = 8 + encode_fields(l.take(i), v.take(i)).len() as int;
        let f = encode_field(l[i], v[i]);
        lemma_split(l, v, i);
        assert(l.skip(i).drop_first() =~= l.skip(i + 1));
        assert(v.skip(i).drop_first() =~= v.skip(i + 1));
        assert(l.skip(i)[0] == l[i]);
        assert(v.skip(i)[0] == v[i]);
        let rest = encode_fields(l.skip(i + 1), v.skip(i + 1));
        assert(encode_fields(l.skip(i), v.skip(i)) == f + rest);
        assert(bytes.subrange(p, p + f.len()) =~= f);
        assert(valid_field(l[i], v[i]));
        if !(l[i] is Fixed) {
            assert(bytes.subrange(p, p + 8) =~= le_bytes(v[i].0 as nat, 8));
            lemma_pow256(8, 8);
            lemma_le_bytes_val(v[i].0 as nat, 8);
        }
    }
}

/// The encoding is injective.
pub proof fn lemma_inj(l: Seq<FieldKind>, v1: Seq<FieldVal>, v2: Seq<FieldVal>)
    requires valid(l, v1), valid(l, v2), encode_fields(l, v1) == encode_fields(l, v2),
    ensures v1 == v2,
    decreases l.len(),
{
    if l.len() == 0 {
        assert(v1 =~= v2);
    } else {
        let s = encode_fields(l, v1);
        let f1 = encode_field(l[0], v1[0]);
        let f2 = encode_field(l[0], v2[0]);
        assert(valid_field(l[0], v1[0]));
        assert(valid_field(l[0], v2[0]));
        if !(l[0] is Fixed) {
            assert(s.take(8) =~= le_bytes(v1[0].0 as nat, 8));
            assert(s.take(8) =~= le_bytes(v2[0].0 as nat, 8));
            lemma_pow256(8, 8);
            lemma_le_bytes_val(v1[0].0 as nat, 8);
            lemma_le_bytes_val(v2[0].0 as nat, 8);
        }
        assert(f1.len() == f2.len());
        assert(f1 =~= s.take(f1.len() as int));
        assert(f2 =~= s.take(f2.len() as int));
        if !(l[0] is Fixed) {
            assert(v1[0].1 =~= f1.skip(8));
            assert(v2[0].1 =~= f2.skip(8));
        }
        assert(v1[0].1 =~= v2[0].1);
        let (l1, w1, w2) = (l.drop_first(), v1.drop_first(), v2.drop_first());
        assert(encode_fields(l1, w1) =~= s.skip(f1.len() as int));
        assert(encode_fields(l1, w2) =~= s.skip(f2.len() as int));
        assert forall|i: int| 0 <= i < l1.len() implies #[trigger] valid_field(l1[i], w1[i]) && valid_field(l1[i], w2[i]) by {
            assert(valid_field(l[i + 1], v1[i + 1]));
            assert(valid_field(l[i + 1], v2[i + 1]));
        }
        lemma_inj(l1, w1, w2);
        assert forall|i: int| 0 <= i < v1.len() implies v1[i] == v2[i] by {
            if i > 0 {
                assert(w1[i - 1] == w2[i - 1]);
            }
        }
        assert(v1 =~= v2);
    }
}

proof fn lemma_pick(l: Seq<FieldKind>, bytes: Seq<u8>, e: Seq<Option<u64>>, v: Seq<FieldVal>)
    requires is_encoding(l, bytes, e, v),
    ensures is_encoding(l, bytes, e, pick(l, bytes, e)),
{
}

/// If the picked values are not an encoding, then no values are.
proof fn lemma_none(l: Seq<FieldKind>, bytes: Seq<u8>, e: Seq<Option<u64>>)
    requires !is_encoding(l, bytes, e, pick(l, bytes, e)),
    ensures forall|v: Seq<FieldVal>| !is_encoding(l, bytes, e, v),
{
    assert forall|v: Seq<FieldVal>| !is_encoding(l, bytes, e, v) by {
        if is_encoding(l, bytes, e, v) {
            lemma_pick(l, bytes, e, v);
        }
    }
}

// ---------------------------------------------------------------- reading

/// `b` starts with the magic.
pub fn is_magic(b: &[u8]) -> (r: bool)
    ensures r == (b.len() >= 8 && b@.subrange(0, 8) == magic()),
{
    let r = b.len() >= 8 && b[0] == 0x50 && b[1] == 0x52 && b[2] == 0x41 && b[3] == 0x58 && b[4] == 0x49
        && b[5] == 0x53 && b[6] == 0x76 && b[7] == 0x31;
    proof {
        if b.len() >= 8 {
            let s = b@.subrange(0, 8);
            if r {
                assert(s =~= magic());
            } else if s == magic() {
                assert(s[0] == b[0] && s[1] == b[1] && s[2] == b[2] && s[3] == b[3]);
                assert(s[4] == b[4] && s[5] == b[5] && s[6] == b[6] && s[7] == b[7]);
            }
        }
    }
    r
}

/// Read the little-endian `u64` at `pos`. Return `None` if fewer than 8
/// bytes remain.
pub fn read_u64(b: &[u8], pos: usize) -> (r: Option<u64>)
    ensures
        r is Some <==> pos + 8 <= b.len(),
        r is Some ==> r->0 as nat == le_val(b@.subrange(pos as int, pos + 8)),
{
    if pos > b.len() || b.len() - pos < 8 {
        return None;
    }
    let mut v: u64 = 0;
    let mut j: usize = 8;
    while j > 0
        invariant
            pos + 8 <= b.len(),
            j <= 8,
            v as nat == le_val(b@.subrange(pos + j, pos + 8)),
            v < pow256((8 - j) as nat),
        decreases j,
    {
        j -= 1;
        proof {
            let s = b@.subrange(pos + j, pos + 8);
            assert(s.drop_first() =~= b@.subrange(pos + j + 1, pos + 8));
            lemma_pow256((8 - j) as nat, 8);
        }
        v = v * 256 + b[pos + j] as u64;
    }
    Some(v)
}

/// Read a count at `pos` and check that `count * size` bytes follow it.
fn counted(b: &[u8], pos: usize, size: usize) -> (res: Result<(u64, usize), ParseError>)
    requires pos <= b.len(),
    ensures
        res is Ok <==> (pos + 8 <= b.len() && pos + 8 + le_val(b@.subrange(pos as int, pos + 8)) * size <= b.len()),
        res is Ok ==> res->Ok_0.0 as int == le_val(b@.subrange(pos as int, pos + 8)),
        res is Ok ==> res->Ok_0.1 as int == res->Ok_0.0 as int * size as int,
{
    let c = match read_u64(b, pos) {
        Some(c) => c,
        None => return Err(ParseError::Truncated),
    };
    let rem = (b.len() - pos - 8) as u128;
    proof {
        lemma_mul_upper_bound(c as int, 0xFFFF_FFFF_FFFF_FFFF, size as int, 0xFFFF_FFFF_FFFF_FFFF);
    }
    let total = (c as u128) * (size as u128);
    if total > rem {
        return Err(ParseError::TooLong);
    }
    Ok((c, total as usize))
}

/// The loop invariant of `parse` after `i` fields, at offset `pos`, with
/// the ranges `r`. `v0` is the picked encoding, if one exists.
pub open spec fn parse_inv(
    l: Seq<FieldKind>, bytes: Seq<u8>, e: Seq<Option<u64>>, v0: Seq<FieldVal>,
    r: Seq<(int, int, int)>, i: int, pos: int,
) -> bool {
    let vs = values_of(bytes, r);
    &&& e.len() == l.len()
    &&& 0 <= i <= l.len()
    &&& 8 <= pos <= bytes.len()
    &&& r.len() == i
    &&& forall|j: int| 0 <= j < i ==> 0 <= #[trigger] r[j].0 && r[j].0 + r[j].1 <= pos
    &&& valid(l.take(i), vs)
    &&& matches_expected(e.take(i), vs)
    &&& bytes.subrange(0, pos) == magic() + encode_fields(l.take(i), vs)
    &&& is_encoding(l, bytes, e, v0) ==> pos == 8 + encode_fields(l.take(i), v0.take(i)).len()
    &&& is_encoding(l, bytes, e, v0) ==> forall|j: int| 0 <= j < i ==> #[trigger] r[j] == ranges(l, v0)[j]
}

/// The range `x` is a correct parse of a field of kind `k` at offset `pos`.
pub open spec fn field_ok(k: FieldKind, want: Option<u64>, bytes: Seq<u8>, pos: int, x: (int, int, int)) -> bool {
    &&& x.0 == pos + header(k)
    &&& 0 <= x.1
    &&& x.0 + x.1 <= bytes.len()
    &&& 0 <= x.2 < U64_END()
    &&& (want is Some ==> want->0 as int == x.2)
    &&& match k {
        FieldKind::Raw => pos + 8 <= bytes.len() && x.2 == le_val(bytes.subrange(pos, pos + 8)) && x.1 == x.2,
        FieldKind::Elems { size } => pos + 8 <= bytes.len() && x.2 == le_val(bytes.subrange(pos, pos + 8)) && x.1 == x.2 * size,
        FieldKind::Fixed { size } => x.2 == 1 && x.1 == size,
    }
}

/// If the input is an encoding, then field `i` at `pos` passes every check.
proof fn lemma_next(
    l: Seq<FieldKind>, bytes: Seq<u8>, e: Seq<Option<u64>>, v0: Seq<FieldVal>,
    r: Seq<(int, int, int)>, i: int, pos: int,
)
    requires parse_inv(l, bytes, e, v0, r, i, pos), i < l.len(),
    ensures
        is_encoding(l, bytes, e, v0) ==> ({
            let c = v0[i].0;
            &&& (e[i] is Some ==> e[i]->0 as int == c)
            &&& match l[i] {
                FieldKind::Raw => pos + 8 <= bytes.len() && le_val(bytes.subrange(pos, pos + 8)) == c
                    && pos + 8 + c * 1 <= bytes.len(),
                FieldKind::Elems { size } => pos + 8 <= bytes.len() && le_val(bytes.subrange(pos, pos + 8)) == c
                    && pos + 8 + c * size <= bytes.len(),
                FieldKind::Fixed { size } => c == 1 && size <= bytes.len() - pos,
            }
        }),
{
    lemma_at(l, bytes, e, v0, i);
}

/// One step of the loop of `parse`.
proof fn lemma_step(
    l: Seq<FieldKind>, bytes: Seq<u8>, e: Seq<Option<u64>>, v0: Seq<FieldVal>,
    r: Seq<(int, int, int)>, i: int, pos: int, x: (int, int, int),
)
    requires parse_inv(l, bytes, e, v0, r, i, pos), i < l.len(), field_ok(l[i], e[i], bytes, pos, x),
    ensures parse_inv(l, bytes, e, v0, r.push(x), i + 1, x.0 + x.1),
{
    let k = l[i];
    let end = x.0 + x.1;
    let vs_old = values_of(bytes, r);
    let r2 = r.push(x);
    let vs = values_of(bytes, r2);
    let xv: FieldVal = (x.2, bytes.subrange(x.0, end));
    assert(vs =~= vs_old.push(xv));
    assert(l.take(i + 1) =~= l.take(i).push(k));
    assert(e.take(i + 1) =~= e.take(i).push(e[i]));
    lemma_push(l.take(i), vs_old, k, xv);
    if !(k is Fixed) {
        lemma_le_val_bytes(bytes.subrange(pos, pos + 8));
    }
    assert(encode_field(k, xv) =~= bytes.subrange(pos, end));
    assert(bytes.subrange(0, end) =~= bytes.subrange(0, pos) + bytes.subrange(pos, end));
    assert(valid_field(k, xv));
    assert forall|j: int| 0 <= j < i + 1 implies #[trigger] valid_field(l.take(i + 1)[j], vs[j]) by {
        if j < i {
            assert(valid_field(l.take(i)[j], vs_old[j]));
        }
    }
    assert forall|j: int| 0 <= j < i + 1 && (#[trigger] e.take(i + 1)[j]) is Some implies e.take(i + 1)[j]->0 as int == vs[j].0 by {
        if j < i {
            assert(e.take(i)[j] == e.take(i + 1)[j]);
        }
    }
    assert forall|j: int| 0 <= j < i + 1 implies 0 <= #[trigger] r2[j].0 && r2[j].0 + r2[j].1 <= end by {
        if j < i {
            assert(r2[j] == r[j]);
        }
    }
    if is_encoding(l, bytes, e, v0) {
        lemma_at(l, bytes, e, v0, i);
        assert(v0.take(i + 1) =~= v0.take(i).push(v0[i]));
        lemma_push(l.take(i), v0.take(i), k, v0[i]);
        assert(r2[i] == ranges(l, v0)[i]);
        assert forall|j: int| 0 <= j < i + 1 implies #[trigger] r2[j] == ranges(l, v0)[j] by {
            if j < i {
                assert(r2[j] == r[j]);
            }
        }
        assert(end == 8 + encode_fields(l.take(i + 1), v0.take(i + 1)).len());
    }
    assert(bytes.subrange(0, end) == magic() + encode_fields(l.take(i + 1), vs));
    assert(valid(l.take(i + 1), vs));
    assert(matches_expected(e.take(i + 1), vs));
}

/// The end of `parse`. If no bytes remain, the ranges are the parse.
proof fn lemma_finish(
    l: Seq<FieldKind>, bytes: Seq<u8>, e: Seq<Option<u64>>, v0: Seq<FieldVal>,
    r: Seq<(int, int, int)>, pos: int,
)
    requires parse_inv(l, bytes, e, v0, r, l.len() as int, pos), v0 == pick(l, bytes, e),
    ensures
        is_encoding(l, bytes, e, v0) ==> pos == bytes.len(),
        pos == bytes.len() ==> is_encoding(l, bytes, e, values_of(bytes, r)),
        pos == bytes.len() ==> forall|j: int| 0 <= j < r.len() ==> 0 <= #[trigger] r[j].0 && r[j].0 + r[j].1 <= bytes.len(),
        pos == bytes.len() ==> forall|v: Seq<FieldVal>| #[trigger] is_encoding(l, bytes, e, v) ==> r == ranges(l, v),
{
    assert(l.take(l.len() as int) =~= l);
    assert(e.take(l.len() as int) =~= e);
    if is_encoding(l, bytes, e, v0) {
        assert(v0.take(l.len() as int) =~= v0);
    }
    if pos == bytes.len() {
        assert(bytes.subrange(0, pos) =~= bytes);
        assert forall|v: Seq<FieldVal>| #[trigger] is_encoding(l, bytes, e, v) implies r == ranges(l, v) by {
            lemma_pick(l, bytes, e, v);
            assert(encode_fields(l, v) =~= bytes.skip(8));
            assert(encode_fields(l, v0) =~= bytes.skip(8));
            lemma_inj(l, v, v0);
            assert(r =~= ranges(l, v0));
        }
    }
}

/// Parse a ciphertext with layout `layout`. For each field, return the
/// payload start, the payload length, and the count. `expected[i]`, if
/// set, is the count that field `i` must have.
pub fn parse(layout: &[FieldKind], bytes: &[u8], expected: &[Option<u64>]) -> (res: Result<Vec<(usize, usize, u64)>, ParseError>)
    ensures
        // Soundness: the input is the encoding of the payloads at the ranges.
        res is Ok ==> ({
            let r = rview(res->Ok_0@);
            &&& r.len() == layout.len()
            &&& forall|i: int| 0 <= i < r.len() ==> 0 <= #[trigger] r[i].0 && r[i].0 + r[i].1 <= bytes.len()
            &&& is_encoding(layout@, bytes@, expected@, values_of(bytes@, r))
        }),
        // Completeness: every encoding parses, to exactly its ranges.
        forall|v: Seq<FieldVal>| #[trigger] is_encoding(layout@, bytes@, expected@, v)
            ==> res is Ok && rview(res->Ok_0@) == ranges(layout@, v),
{
    let ghost l = layout@;
    let ghost e = expected@;
    let ghost v0 = pick(l, bytes@, e);
    if expected.len() != layout.len() {
        proof { lemma_none(l, bytes@, e); }
        return Err(ParseError::Layout);
    }
    if !is_magic(bytes) {
        proof {
            if is_encoding(l, bytes@, e, v0) {
                assert(bytes@.subrange(0, 8) =~= magic());
            }
            lemma_none(l, bytes@, e);
        }
        return Err(ParseError::BadMagic);
    }
    let mut out: Vec<(usize, usize, u64)> = Vec::new();
    let mut pos: usize = 8;
    let mut i: usize = 0;
    proof {
        assert(bytes@.subrange(0, 8) =~= magic() + encode_fields(l.take(0), values_of(bytes@, rview(out@))));
    }
    while i < layout.len()
        invariant
            l == layout@,
            e == expected@,
            v0 == pick(l, bytes@, e),
            parse_inv(l, bytes@, e, v0, rview(out@), i as int, pos as int),
        decreases l.len() - i,
    {
        proof { lemma_next(l, bytes@, e, v0, rview(out@), i as int, pos as int); }
        let (hdr, len, count): (usize, usize, u64) = match layout[i] {
            FieldKind::Raw => match counted(bytes, pos, 1) {
                Ok((c, n)) => (8, n, c),
                Err(err) => {
                    proof { lemma_none(l, bytes@, e); }
                    return Err(err);
                },
            },
            FieldKind::Elems { size } => match counted(bytes, pos, size) {
                Ok((c, n)) => (8, n, c),
                Err(err) => {
                    proof { lemma_none(l, bytes@, e); }
                    return Err(err);
                },
            },
            FieldKind::Fixed { size } => {
                if size > bytes.len() - pos {
                    proof { lemma_none(l, bytes@, e); }
                    return Err(ParseError::Truncated);
                }
                (0, size, 1)
            },
        };
        if let Some(want) = expected[i] {
            if want != count {
                proof { lemma_none(l, bytes@, e); }
                return Err(ParseError::Count);
            }
        }
        let start = pos + hdr;
        let ghost old_r = rview(out@);
        out.push((start, len, count));
        proof {
            let x = (start as int, len as int, count as int);
            assert(rview(out@) =~= old_r.push(x));
            lemma_step(l, bytes@, e, v0, old_r, i as int, pos as int, x);
        }
        pos = start + len;
        i += 1;
    }
    proof { lemma_finish(l, bytes@, e, v0, rview(out@), pos as int); }
    if pos != bytes.len() {
        proof { lemma_none(l, bytes@, e); }
        return Err(ParseError::Trailing);
    }
    Ok(out)
}

// ---------------------------------------------------------------- streaming

/// Check a length that a stream reader read. It must equal `expected` if
/// set, be at most `max`, and fit in `usize`.
pub fn check_len(read: u64, expected: Option<u64>, max: u64) -> (res: Result<usize, ParseError>)
    ensures
        res is Ok <==> (read <= max && read <= usize::MAX && (expected is Some ==> read == expected->0)),
        res is Ok ==> res->Ok_0 as int == read,
{
    if let Some(want) = expected {
        if read != want {
            return Err(ParseError::Count);
        }
    }
    if read > max || read as u128 > usize::MAX as u128 {
        return Err(ParseError::TooLong);
    }
    Ok(read as usize)
}

// ---------------------------------------------------------------- writing

/// Append the magic.
pub fn write_header(out: &mut Vec<u8>)
    ensures final(out)@ == old(out)@ + magic(),
{
    out.push(0x50);
    out.push(0x52);
    out.push(0x41);
    out.push(0x58);
    out.push(0x49);
    out.push(0x53);
    out.push(0x76);
    out.push(0x31);
    assert(out@ =~= old(out)@ + magic());
}

/// Append `n` as 8 little-endian bytes.
pub fn put_len(out: &mut Vec<u8>, n: u64)
    ensures final(out)@ == old(out)@ + le_bytes(n as nat, 8),
{
    let mut x = n;
    let mut i: usize = 0;
    while i < 8
        invariant
            i <= 8,
            old(out)@ + le_bytes(n as nat, 8) == out@ + le_bytes(x as nat, (8 - i) as nat),
        decreases 8 - i,
    {
        let ghost before = out@;
        out.push((x % 256) as u8);
        proof {
            assert(before + le_bytes(x as nat, (8 - i) as nat) =~= out@ + le_bytes((x / 256) as nat, (7 - i) as nat));
        }
        x /= 256;
        i += 1;
    }
    assert(out@ + le_bytes(x as nat, 0) =~= out@);
}

} // verus!
