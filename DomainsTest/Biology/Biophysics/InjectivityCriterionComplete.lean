/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.InjectivityCriterionComplete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biophysics.InjectivityCriterionComplete`

Focused nonzero positive tests for both Craciun–Feinberg (2005) theorems
(`isInjective_iff_jacobianDet_ne_zero` and `isInjective_iff_coeff_jacobianDet_nonneg`) on
concrete 1-species networks (`A → 0` injective, `A → 2A` non-injective), plus a genuine negative
boundary test showing that dropping positivity of `k` in `isInjective_iff_jacobianDet_ne_zero`
allows `det (∂p_N/∂c (c, k)) = 0` even for an injective network with `c > 0`.
-/

namespace DomainsTest.Biology.Biophysics.InjectivityCriterionComplete

open MathlibExt.Biology.Dynamics.ComplexBalanced MvPolynomial
open WantedExt.Biology.Biophysics.InjectivityCriterionWanted

/-- Concrete 1-species decay network `A → 0` (`src = 1`, `prod = 0`). -/
private def decayNet : ReactionNetwork Unit Unit where
  src _ _ := 1
  prod _ _ := 0

private lemma decayNet_loop : ∀ r, decayNet.src r ≠ decayNet.prod r := by
  intro _ h
  have h0 := congr_fun h ()
  simp [decayNet] at h0

private lemma decayNet_simple :
    Function.Injective fun r => (decayNet.src r, decayNet.prod r) := by
  intro _ _ _; rfl

private lemma decayNet_isInjective : IsInjective decayNet := by
  intro k hk a _ b _ hab
  funext s
  cases s
  have h0 := congr_fun hab ()
  simp only [formationRate, decayNet, Fintype.sum_unique, Fintype.prod_unique, pow_one,
    Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] at h0
  have hk_pos : 0 < k (.inl ()) + k (.inr ()) := add_pos (hk (.inl ())) (hk (.inr ()))
  nlinarith

/-- Positive nonzero test for `isInjective_iff_jacobianDet_ne_zero`: on `A → 0`, the Jacobian
determinant is nonzero for all positive concentrations `c` and positive rate constants `k`. -/
example (c : Unit → ℝ) (k : Unit ⊕ Unit → ℝ) (hc : ∀ s, 0 < c s) (hk : ∀ i, 0 < k i) :
    aeval (Sum.elim c k) (jacobianDetPoly decayNet) ≠ 0 :=
  (isInjective_iff_jacobianDet_ne_zero decayNet decayNet_loop decayNet_simple).mp
    decayNet_isInjective c k hc hk

/-- Positive nonzero test for `isInjective_iff_coeff_jacobianDet_nonneg`: on `A → 0`, every
coefficient of `jacobianDetPoly decayNet` is nonnegative. -/
example (m : Unit ⊕ (Unit ⊕ Unit) →₀ ℕ) : 0 ≤ (jacobianDetPoly decayNet).coeff m :=
  (isInjective_iff_coeff_jacobianDet_nonneg decayNet decayNet_loop decayNet_simple).mp
    decayNet_isInjective m

/-- Concrete 1-species autocatalytic network `A → 2A` (`src = 1`, `prod = 2`), which is not
injective when `k_{A→2A} = k_{A→0}`. -/
private def autoNet : ReactionNetwork Unit Unit where
  src _ _ := 1
  prod _ _ := 2

private lemma autoNet_loop : ∀ r, autoNet.src r ≠ autoNet.prod r := by
  intro _ h
  have h0 := congr_fun h ()
  simp [autoNet] at h0

private lemma autoNet_simple :
    Function.Injective fun r => (autoNet.src r, autoNet.prod r) := by
  intro _ _ _; rfl

/-- Positive nonzero test for the negative direction of `isInjective_iff_coeff_jacobianDet_nonneg`:
`A → 2A` is not injective, so `jacobianDetPoly autoNet` has a strictly negative coefficient. -/
example : ∃ m, (jacobianDetPoly autoNet).coeff m < 0 := by
  have hnot : ¬ IsInjective autoNet := by
    intro hinj
    have h12 : (fun _ : Unit => (1 : ℝ)) = (fun _ : Unit => (2 : ℝ)) :=
      hinj (fun _ => 1) (fun _ => zero_lt_one) (fun _ => zero_lt_one) (fun _ => by norm_num) (by
        funext s; cases s
        simp [formationRate, autoNet]
        norm_num)
    have := congr_fun h12 ()
    norm_num at this
  have hnot_all : ¬ ∀ m, 0 ≤ (jacobianDetPoly autoNet).coeff m := fun hall =>
    hnot ((isInjective_iff_coeff_jacobianDet_nonneg autoNet autoNet_loop autoNet_simple).mpr hall)
  push Not at hnot_all
  exact hnot_all

/-- Negative boundary test for `isInjective_iff_jacobianDet_ne_zero`: on the injective network
`decayNet` (`A → 0`) with positive concentrations `c = 1`, dropping ONLY positivity of `k`
(`k (inl ()) = -1`, `k (inr ()) = 1`) makes `det (∂p_N/∂c (c, k)) = 0`. -/
example :
    IsInjective decayNet ∧
    ∃ (c : Unit → ℝ) (k : Unit ⊕ Unit → ℝ),
      (∀ s, 0 < c s) ∧ ¬ (∀ i, 0 < k i) ∧
      aeval (Sum.elim c k) (jacobianDetPoly decayNet) = 0 := by
  refine ⟨decayNet_isInjective, fun _ => 1, Sum.elim (fun _ => -1) (fun _ => 1),
    fun _ => zero_lt_one, ?_, ?_⟩
  · intro hk
    have := hk (.inl ())
    norm_num at this
  · simp only [jacobianDetPoly, Matrix.det_unique, Matrix.of_apply, formationPoly, decayNet,
      Fintype.sum_unique, Fintype.prod_unique, pow_one, Nat.cast_one, Nat.cast_zero, sub_zero,
      map_add, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, map_mul, aeval_X, aeval_C,
      Sum.elim_inl, Sum.elim_inr]
    norm_num

end DomainsTest.Biology.Biophysics.InjectivityCriterionComplete
