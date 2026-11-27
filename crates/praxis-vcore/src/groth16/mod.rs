//! Proofs for the Groth16 encoder of `praxis-groth16` (see its `DESIGN.md`).
//!
//! - `exact`: Lemma 1 (sections 2.3 and 2.4). The mod-q constraints and the
//!   group constraint force every relation to hold exactly.
//! - `bounds`: an exec checker of the group bounds. The builder calls it.
//! - `algebra`: the algebraic identities of the gadgets (section 3) and the
//!   integer facts of the G2 subgroup argument (section 4).
//! - `encode`, `encode_cons`, `encode_grp`: the exec encoder of a relation
//!   as BQS constraints (section 2). The builder calls it.
//! - `encode_spec`, `encode_thm`: the integers `S`, `R`, `E`, `G` and
//!   Lemma 1 for the emitted constraints (section 9.1).
//! - `tower`: the multiplication tables of `F_p2` and `F_p6` (section 9.2).
//! - `gadgets`: the relations of each gadget and what they enforce.
//! - `lin`, `qexpr`: the exec affine and quadratic forms of the builder and
//!   the normal form of a relation (section 9.2).
//! - `gconst`: the constants of the gadgets (section 9.2).
//! - `emit`: the relations that each gadget emits, with the proof that
//!   they are the spec relations of `gadgets` (section 9.2).

pub mod algebra;
pub mod bounds;
pub mod encode;
pub mod encode_cons;
pub mod encode_grp;
pub mod encode_spec;
pub mod emit;
pub mod encode_thm;
pub mod exact;
pub mod gadgets;
pub mod gconst;
pub mod lin;
pub mod qexpr;
pub mod tower;
