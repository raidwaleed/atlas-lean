/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.OreExtensionRightDivision
public import Mathlib.Analysis.Complex.Basic

/-!
# Tests for right division in univariate Ore rings

* In `ℂ[∂; σ, 0]` with `σ` the complex conjugation, the quotient and the remainder of `∂ ^ 2` in the
  right division by `∂ + a` are `∂ - σ a` and the constant `σ a * a`.
* The divisor cannot be `0`: over each division ring, quotient and remainder of `0` by `0` are not
  unique.
* The coefficients cannot be the integers: in `ℤ[∂; id, 0]` the element `1` has no quotient and
  remainder by `2`.
-/

@[expose] public section

namespace MathlibExtTest.Algebra.OreExtensionRightDivision

open OreExtension

private lemma natDegree_C {K : Type*} [Ring K] {σ : K →+* K} {δ : SigmaDerivation σ} (c : K) :
    (C c : OreExtension K σ δ).natDegree = 0 := by
  refine Nat.le_zero.1 (Finset.sup_le fun i hi => ?_)
  by_contra h
  have h₁ : (C c : OreExtension K σ δ) i = 0 :=
    (monomial_apply 0 c i).trans (ite_eq_right fun h₀ => h h₀.symm.le)
  exact Finsupp.mem_support_iff.1 hi h₁

private lemma one_le_natDegree (a : ℂ) :
    1 ≤ (X + C a : OreExtension ℂ (starRingEnd ℂ) 0).natDegree := by
  refine Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 ?_)
  have h : (X + C a : OreExtension ℂ (starRingEnd ℂ) 0) 1 =
      (X : OreExtension ℂ (starRingEnd ℂ) 0) 1 + (C a : OreExtension ℂ (starRingEnd ℂ) 0) 1 := rfl
  have h₁ : (X : OreExtension ℂ (starRingEnd ℂ) 0) 1 = 1 := (monomial_apply 1 1 1).trans (by simp)
  have h₂ : (C a : OreExtension ℂ (starRingEnd ℂ) 0) 1 = 0 := (monomial_apply 0 a 1).trans (by simp)
  intro h₀
  exact one_ne_zero (((h.trans (by rw [h₁, h₂, add_zero])).symm.trans h₀ : (1 : ℂ) = 0))

example (a : ℂ) (U R : OreExtension ℂ (starRingEnd ℂ) 0) (h : X ^ 2 = U * (X + C a) + R)
    (hR : R = 0 ∨ R.natDegree < (X + C a : OreExtension ℂ (starRingEnd ℂ) 0).natDegree) :
    U = X - C (star a) ∧ R = C (star a * a) := by
  have hne : (X + C a : OreExtension ℂ (starRingEnd ℂ) 0) ≠ 0 := by
    intro h₀
    have h₁ := one_le_natDegree a
    rw [h₀, ← map_zero C, natDegree_C] at h₁
    exact absurd h₁ (by norm_num)
  have h₁ := ((rightDivision_isPrincipalIdealRing_leftOre ℂ (starRingEnd ℂ) 0
    (starRingEnd ℂ).injective).1 (X ^ 2) _ hne).unique (y₁ := (U, R))
      (y₂ := (X - C (star a), C (star a * a))) ⟨h, hR⟩ ⟨?_, .inr ?_⟩
  · exact ⟨congrArg Prod.fst h₁, congrArg Prod.snd h₁⟩
  · rw [sub_mul, mul_add, mul_add, X_mul_C, SigmaDerivation.zero_apply, map_zero, add_zero,
      ← map_mul, sq, starRingEnd_apply]
    abel
  · rw [natDegree_C]
    exact one_le_natDegree a

example (K : Type*) [DivisionRing K] (σ : K →+* K) (δ : SigmaDerivation σ) :
    ¬ ∃! UR : OreExtension K σ δ × OreExtension K σ δ,
      0 = UR.1 * 0 + UR.2 ∧ (UR.2 = 0 ∨ UR.2.natDegree < (0 : OreExtension K σ δ).natDegree) := by
  intro h
  have h₁ := h.unique (y₁ := (0, 0)) (y₂ := (1, 0)) (by simp) (by simp)
  have h₂ : (0 : OreExtension K σ δ) = 1 := congrArg Prod.fst h₁
  have h₃ : (0 : K) = 1 := (DFunLike.congr_fun h₂ 0).trans ((monomial_apply 0 1 0).trans (by simp))
  exact zero_ne_one h₃

example : ¬ ∃ U R : OreExtension ℤ (RingHom.id ℤ) 0,
    1 = U * C 2 + R ∧
      (R = 0 ∨ R.natDegree < (C 2 : OreExtension ℤ (RingHom.id ℤ) 0).natDegree) := by
  rintro ⟨U, R, h, hR⟩
  rw [natDegree_C] at hR
  rw [hR.resolve_right (Nat.not_lt_zero _), add_zero, map_ofNat, mul_two] at h
  have h₁ : (1 : ℤ) = U 0 + U 0 :=
    ((monomial_apply 0 1 0).trans (by simp)).symm.trans (DFunLike.congr_fun h 0)
  omega

end MathlibExtTest.Algebra.OreExtensionRightDivision
