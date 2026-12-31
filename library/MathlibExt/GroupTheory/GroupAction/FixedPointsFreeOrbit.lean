/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fixed points in an orbit of a freely acting subgroup

Let a finite group act on a finite set, let `C` be a subgroup normalised by `τ` that acts
freely, and let `x` be fixed by `τ`. Then the points of the `C`-orbit of `x` fixed by `τ` are in
bijection with the elements of `C` commuting with `τ`: `c • x` is fixed by `τ` exactly when
`τ * c = c * τ`.

## Main results

* `MulAction.card_fixed_mem_orbit_eq_card_commute`
-/

@[expose] public section

namespace MulAction

/-- If `τ` normalises `C`, fixes `x`, and `C` acts freely, then the number of `τ`-fixed points in
the `C`-orbit of `x` equals the number of `c ∈ C` commuting with `τ`. -/
theorem card_fixed_mem_orbit_eq_card_commute
    {G X : Type*} [Group G] [MulAction G X]
    (C : Subgroup G) (τ : G) (x : X)
    (hnormal : ∀ c : C, τ * (c : G) * τ⁻¹ ∈ C)
    (hx : τ • x = x)
    (hfree : ∀ (c : C) (y : X), (c : G) • y = y → c = 1) :
    Nat.card {y : X // τ • y = y ∧ ∃ c : C, (c : G) • x = y} =
      Nat.card {c : C // τ * (c : G) = (c : G) * τ} := by
  have hinj (a b : C) (h : (a : G) • x = (b : G) • x) : a = b := by
    refine inv_mul_eq_one.mp (hfree (a⁻¹ * b) x ?_)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, ← h, inv_smul_smul]
  symm
  refine Nat.card_eq_of_bijective
    (fun c => ⟨(c.1 : G) • x, by rw [← mul_smul, c.2, mul_smul, hx], c.1, rfl⟩) ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (hinj _ _ (congrArg Subtype.val h))
  · rintro ⟨_, hy, c, rfl⟩
    have hconj : (⟨τ * (c : G) * τ⁻¹, hnormal c⟩ : C) = c := by
      apply hinj
      rw [mul_smul, inv_smul_eq_iff.mpr hx.symm, mul_smul, hy]
    exact ⟨⟨c, mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hconj)⟩, rfl⟩

end MulAction
