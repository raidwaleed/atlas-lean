/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import MathlibExt.RingTheory.Ideal.PrincipalAnnihilatingWitness

/-! # The annihilating-ideal graph -/

@[expose] public section

namespace AnnihilatingIdealGraph

/-- The annihilating ideals of a commutative ring with identity are the ideals $I$ such
that $IJ=0$ for some nonzero ideal $J$, possibly $I$ itself.

Source: [M. Behboodi and Z. Rakeei, *The Annihilating-Ideal Graph of Commutative Rings I*
(arXiv:0808.3187v2 (2011), §0, definition of $\mathbb{A}(R)$)][behboodi2011annihilating]. -/
def annihilatingIdeals (R : Type*) [CommRing R] : Set (Ideal R) :=
  {I | ∃ J : Ideal R, J ≠ ⊥ ∧ I * J = ⊥}

/-- The vertices of the annihilating-ideal graph of a commutative ring with identity
are its nonzero ideals with nonzero annihilator.

Source: [M. Behboodi and Z. Rakeei, *The Annihilating-Ideal Graph of Commutative Rings I*
(arXiv:0808.3187v2 (2011), §0, definition of $\mathbb{AG}(R)$; §1, opening paragraph,
definition of the annihilator)][behboodi2011annihilating]. -/
abbrev Vertex (R : Type*) [CommRing R] := {I : Ideal R // I ≠ ⊥ ∧ I.annihilator ≠ ⊥}

/-- The annihilating-ideal graph of a commutative ring with identity has as vertices
its nonzero annihilating ideals, equivalently its nonzero ideals with nonzero annihilator.
Two vertices are adjacent iff they are distinct and their product is zero.

Source: [M. Behboodi and Z. Rakeei, *The Annihilating-Ideal Graph of Commutative Rings I*
(arXiv:0808.3187v2 (2011), §0, ring convention and definitions of $\mathbb{A}(R)$ and
$\mathbb{AG}(R)$; §1, opening paragraph, definition of the annihilator)][behboodi2011annihilating].
-/
def annihilatingIdealGraph (R : Type*) [CommRing R] : SimpleGraph (Vertex R) :=
  let vertices := {I : Ideal R // I ≠ ⊥ ∧ I ∈ annihilatingIdeals R}
  let G := SimpleGraph.fromRel fun I J : vertices ↦ I.val * J.val = ⊥
  have witness := Ideal.annihilator_ne_bot_iff (R := R)
  G.comap (Equiv.subtypeEquivRight fun I ↦ and_congr Iff.rfl (witness I).2)

/-- **Adjacency in the annihilating-ideal graph.** For nonzero ideals $I,J$ with nonzero
annihilator in a commutative ring with identity, adjacency is equivalent to $I\ne J$ and $IJ=0$.

Source: [M. Behboodi and Z. Rakeei, *The Annihilating-Ideal Graph of Commutative Rings I*
(arXiv:0808.3187v2 (2011), §0, definition of $\mathbb{AG}(R)$)][behboodi2011annihilating]. -/
lemma adj_iff {R : Type*} [CommRing R] {I J : Vertex R} :
    (annihilatingIdealGraph R).Adj I J ↔ I ≠ J ∧ I.val * J.val = ⊥ := by
  simp only [annihilatingIdealGraph, annihilatingIdeals, SimpleGraph.comap_adj,
    SimpleGraph.fromRel_adj, ne_eq, Equiv.apply_eq_iff_eq]
  change I ≠ J ∧ (I.val * J.val = ⊥ ∨ J.val * I.val = ⊥) ↔ _
  rw [mul_comm J.val, or_self]

end AnnihilatingIdealGraph
