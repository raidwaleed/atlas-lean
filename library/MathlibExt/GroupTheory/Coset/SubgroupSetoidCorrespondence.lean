/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Overgroups of a subgroup and left-invariant equivalence relations

Subgroups `K` containing a subgroup `H` correspond bijectively to equivalence relations `P` on `G`
that are left-invariant (`a ~ b → g * a ~ g * b`) and relate `1` to every element of `H`: send `K`
to `a ~ b ↔ a⁻¹ * b ∈ K` (the relation `QuotientGroup.leftRel K`) and `P` to the class of `1`.
The correspondence is an order isomorphism.

## Main results

* `Subgroup.exists_equiv_leftInvariant_setoid`: the correspondence and its monotonicity.
-/

@[expose] public section

namespace Subgroup

/-- The subgroups of `G` containing `H` correspond to the left-invariant equivalence relations on
`G` relating `1` to every element of `H`, by an equivalence that preserves and reflects order. -/
theorem exists_equiv_leftInvariant_setoid (G : Type*) [Group G] (H : Subgroup G) :
    ∃ e : {K : Subgroup G // H ≤ K} ≃
        {P : Setoid G // (∀ g {a b}, P.r a b → P.r (g * a) (g * b)) ∧ ∀ h : G, h ∈ H → P.r 1 h},
      ∀ K L, K.1 ≤ L.1 ↔ ∀ a b : G, (e K).1.r a b → (e L).1.r a b := by
  have rel_one_iff (P : Setoid G) (hP : ∀ g {a b}, P.r a b → P.r (g * a) (g * b)) (a b : G) :
      P.r 1 (a⁻¹ * b) ↔ P.r a b :=
    ⟨fun h => by simpa using hP a h, fun h => by simpa using hP a⁻¹ h⟩
  refine ⟨{
    toFun := fun K => ⟨⟨fun a b => a⁻¹ * b ∈ K.1, fun a => by simp,
      fun h => by simpa using K.1.inv_mem h,
      fun h h' => by simpa [mul_assoc] using K.1.mul_mem h h'⟩,
      fun g a b h => by simpa [mul_assoc] using h, fun h hh => by simpa using K.2 hh⟩
    invFun := fun P => ⟨{
      carrier := {g | P.1.r 1 g}
      one_mem' := P.1.iseqv.refl 1
      mul_mem' := fun {a _} ha hb => P.1.iseqv.trans ha (by simpa using P.2.1 a hb)
      inv_mem' := fun {a} ha => P.1.iseqv.symm (by simpa using P.2.1 a⁻¹ ha) }, P.2.2⟩
    left_inv := fun K => Subtype.ext (Subgroup.ext fun g => by
      change (1 : G)⁻¹ * g ∈ K.1 ↔ g ∈ K.1
      simp)
    right_inv := fun P => Subtype.ext (Setoid.ext (rel_one_iff P.1 P.2.1)) }, fun K L => ?_⟩
  refine ⟨fun h a b hab => h hab, fun h g hg => ?_⟩
  have hl : 1⁻¹ * g ∈ L.1 := h 1 g (by simpa using hg : 1⁻¹ * g ∈ K.1)
  simpa using hl

end Subgroup
