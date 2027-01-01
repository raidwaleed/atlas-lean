/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SL2TwoStepProductGrowth

/-!
# Tests for Frobenius's bound and the trace criterion for `SL₂(𝔽ₚ)`

* Every nontrivial finite-dimensional complex representation of `SL₂(𝔽₇)` has dimension at least
  `3`.
* For the uniform measure `μ` on `SL₂(𝔽ₚ)` the number `|G| ∑ x, μ x ^ 2 - 1` is `0`, and convolution
  by `μ` has the eigenvalue `1` on the constant function `1`. So for this function the eigenvalue
  bound with `k = 1` would read `(p - 1) / 2 ≤ 0`, which is false, and the hypothesis that the
  function has mean zero cannot be dropped.
-/

open scoped MatrixGroups
open MathlibExt.RepresentationTheory.FourierTransformFiniteGroup

namespace WantedExt.GraphTheory.FrobeniusQuasirandomnessSL2

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

example (V : FDRep ℂ SL(2, ZMod 7)) (hV : ¬ Representation.IsTrivial V.ρ) :
    3 ≤ Module.finrank ℂ V := by
  have h := (frobeniusDegreeBound_and_traceCriterion 7 (by decide)).2.1 V hV
  norm_num at h
  exact h

/-- The uniform measure on a finite group. -/
private noncomputable def uniform (G : Type*) [Fintype G] : G → ℝ := fun _ => (Fintype.card G : ℝ)⁻¹

private theorem uniform_isSymmetricProbability (G : Type*) [Group G] [Fintype G] :
    IsSymmetricProbability (uniform G) := by
  refine ⟨fun _ => inv_nonneg.2 (Nat.cast_nonneg _), ?_, fun _ => rfl⟩
  simp [uniform]

private theorem convolutionOperator_uniform_one (G : Type*) [Group G] [Fintype G] :
    convolutionOperator (uniform G) (fun _ => 1) = (1 : ℝ) • fun _ => 1 := by
  funext x
  change conv (uniform G) (fun _ => 1) x = 1 * 1
  simp [conv, uniform]

private theorem card_mul_sum_sq_uniform (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (Fintype.card G : ℝ) * ∑ x, convPow (uniform G) 1 x ^ 2 - 1 = 0 := by
  have h : convPow (uniform G) 1 = uniform G := by
    funext x
    simp [convPow, conv]
  have h₀ : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [h]
  simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

example (p : ℕ) [Fact p.Prime] :
    ¬ (((p : ℝ) - 1) / 2 * 1 ^ (2 * 1) ≤ (Fintype.card SL(2, ZMod p) : ℝ) *
      ∑ x, convPow (uniform SL(2, ZMod p)) 1 x ^ 2 - 1) := by
  rw [card_mul_sum_sq_uniform, not_le]
  have h : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [one_pow, mul_one]
  linarith

end WantedExt.GraphTheory.FrobeniusQuasirandomnessSL2
