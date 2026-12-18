/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.StoichiometricKinetics.HarsTothHungarianLemma
import Mathlib.Tactic.NormNum

namespace WantedExt.Chemistry.StoichiometricKinetics.Test

open Domains.Biology.Dynamics.ComplexDetailedBalance

private noncomputable def revLinearP : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  fun i => if i = 0 then MvPolynomial.X 1 - MvPolynomial.X 0
    else MvPolynomial.X 0 - MvPolynomial.X 1

private def pt25 : Fin 2 → ℝ := fun i => if i = 0 then 2 else 5

private lemma revLinearP_nce :
    ∀ (i : Fin 2) (α : Fin 2 →₀ ℕ), (revLinearP i).coeff α < 0 → 1 ≤ α i := by
  intro i α hneg
  fin_cases i
  · change (revLinearP 0).coeff α < 0 at hneg
    have h0 : revLinearP 0 = MvPolynomial.X 1 - MvPolynomial.X 0 := by simp [revLinearP]
    rw [h0] at hneg
    simp [MvPolynomial.coeff_X] at hneg
    split_ifs at hneg with h1 h0' h0'
    · norm_num at hneg
    · norm_num at hneg
    · subst h0'; simp
    · norm_num at hneg
  · change (revLinearP 1).coeff α < 0 at hneg
    have h1 : revLinearP 1 = MvPolynomial.X 0 - MvPolynomial.X 1 := by simp [revLinearP]
    rw [h1] at hneg
    simp [MvPolynomial.coeff_X] at hneg
    split_ifs at hneg with h0' h1' h1'
    · norm_num at hneg
    · norm_num at hneg
    · subst h1'; simp
    · norm_num at hneg

/-- Positive test for `harsToth_massActionRealizable_iff` on the 2-species reversible linear
system `P 0 = X 1 - X 0`, `P 1 = X 0 - X 1`: verifies mass-action realizability and nonzero
evaluation `P 0 (2, 5) = 3`. -/
example :
    ∃ (R : Finset ((Fin 2 → ℕ) × (Fin 2 → ℕ))) (κ : (Fin 2 → ℕ) × (Fin 2 → ℕ) → ℝ),
      (∀ r ∈ R, r.1 ≠ r.2 ∧ 0 < κ r) ∧
      (∑ r ∈ R, κ r * monomial pt25 r.1 * ((r.2 0 : ℝ) - (r.1 0 : ℝ))) = 3 ∧
      ∀ x : Fin 2 → ℝ, (∀ j, 0 ≤ x j) →
        ∀ i, MvPolynomial.eval x (revLinearP i) =
          ∑ r ∈ R, κ r * monomial x r.1 * ((r.2 i : ℝ) - (r.1 i : ℝ)) := by
  obtain ⟨R, κ, hR, heval⟩ := (harsToth_massActionRealizable_iff revLinearP).mpr revLinearP_nce
  refine ⟨R, κ, hR, ?_, heval⟩
  have h25 := heval pt25 (fun j => by fin_cases j <;> norm_num [pt25]) 0
  rw [← h25]
  simp [revLinearP, pt25]
  norm_num

/-- Positive test for `harsToth_noNegativeCrossEffect_iff_substitution` on `P 0 = X 1 - X 0`,
`P 1 = X 0 - X 1`, verifying that substituting `X i = 0` into `P i` leaves only nonnegative
coefficients. -/
example :
    ∀ (i : Fin 2) (α : Fin 2 →₀ ℕ),
      0 ≤ (MvPolynomial.aeval
        (Function.update (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℝ) i 0)
        (revLinearP i)).coeff α :=
  (harsToth_noNegativeCrossEffect_iff_substitution revLinearP).mp revLinearP_nce

/-- Positive test for `harsToth_massActionRealizable_zero` with `n = 2`, checking that the
realizing mass-action network vanishes at `(2, 5)`. -/
example :
    ∃ (R : Finset ((Fin 2 → ℕ) × (Fin 2 → ℕ))) (κ : (Fin 2 → ℕ) × (Fin 2 → ℕ) → ℝ),
      (∀ r ∈ R, r.1 ≠ r.2 ∧ 0 < κ r) ∧
      (∑ r ∈ R, κ r * monomial pt25 r.1 * ((r.2 0 : ℝ) - (r.1 0 : ℝ))) = 0 := by
  obtain ⟨R, κ, hR, heval⟩ := harsToth_massActionRealizable_zero 2
  refine ⟨R, κ, hR, ?_⟩
  have h25 := heval pt25 (fun j => by fin_cases j <;> norm_num [pt25]) 0
  simpa using h25.symm

/-- Negative boundary test: `P 0 = -X 1`, `P 1 = 0` violates the no-negative-cross-effect
condition at `i = 0`, `α = single 1 1`, so `P` is not mass-action realizable. -/
example :
    ¬ ∃ (R : Finset ((Fin 2 → ℕ) × (Fin 2 → ℕ))) (κ : (Fin 2 → ℕ) × (Fin 2 → ℕ) → ℝ),
      (∀ r ∈ R, r.1 ≠ r.2 ∧ 0 < κ r) ∧
      ∀ x : Fin 2 → ℝ, (∀ j, 0 ≤ x j) →
        ∀ i, MvPolynomial.eval x
            ((fun k : Fin 2 => if k = 0 then -MvPolynomial.X 1 else 0) i) =
          ∑ r ∈ R, κ r * monomial x r.1 * ((r.2 i : ℝ) - (r.1 i : ℝ)) := by
  intro hreal
  have hnce := (harsToth_massActionRealizable_iff
    (fun k : Fin 2 => if k = 0 then -MvPolynomial.X 1 else 0)).mp hreal
  have h1 := hnce 0 (Finsupp.single 1 1) (by
    simp [MvPolynomial.coeff_X])
  simp at h1

end WantedExt.Chemistry.StoichiometricKinetics.Test
