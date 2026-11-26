//! Proofs for the Groth16 encoder of `praxis-groth16` (see its `DESIGN.md`).
//!
//! - `exact`: Lemma 1 (sections 2.3 and 2.4). The mod-q constraints and the
//!   group constraint force every relation to hold exactly.
//! - `bounds`: an exec checker of the group bounds. The builder calls it.
//! - `algebra`: the algebraic identities of the gadgets (section 3) and the
//!   integer facts of the G2 subgroup argument (section 4).

pub mod algebra;
pub mod bounds;
pub mod exact;
