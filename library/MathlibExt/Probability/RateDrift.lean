/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Weighted drift for finite rate matrices

`ProbabilityTheory.weighted_drift_coefficients` identifies the coefficients of a weighted sum
of first differences. `ProbabilityTheory.IsRateMatrix.zero_drift_iff_pure` tests vanishing on
the unit cube using only its coordinate vectors.
-/

open Finset Matrix

namespace ProbabilityTheory

/-- **Drift coefficients of a weighted deme frequency.** On a nonempty finite set of demes,
`Q i j` for `i ≠ j` is the nonnegative backward rate from `i` to `j`. Each diagonal entry is
minus the sum of the off-diagonal rates in its row. For frequencies `x` in the unit cube and
arbitrary real weights `w`, the drift of `∑ i, w i * x i` has coefficients given by the
weighted columns of `Q`.
Each coefficient is the weighted incoming rate minus the weighted outgoing rate. With one deme
the off-diagonal sums are empty and the drift vanishes. Nonemptiness and the rate and frequency
bounds specify the model but are not needed for the algebraic identities.

The continuous-time formula is derived here. The reference concerns only the discrete-time
backward migration convention.

Source: T. Nagylaki, *The strong-migration limit in geographically structured populations*,
J. Math. Biol. 9 (1980), 101–114, https://doi.org/10.1007/BF00275916 (not read; unverified). -/
public theorem weighted_drift_coefficients {S : Type*} [Fintype S] [_hne : Nonempty S]
    [DecidableEq S] (Q : Matrix S S ℝ) (_hoff : ∀ ⦃i j⦄, i ≠ j → 0 ≤ Q i j)
    (hdiag : ∀ i, Q i i = -∑ j ∈ univ.erase i, Q i j)
    (x : S → ℝ) (_hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (w : S → ℝ) :
    let b := fun i ↦ ∑ j ∈ univ.erase i, Q i j * (x j - x i)
    let c := fun j ↦ ∑ i, w i * Q i j
    (∑ i, w i * b i) = (∑ j, x j * c j) ∧
      (∀ j, c j = (∑ i ∈ univ.erase j, w i * Q i j) - w j * ∑ i ∈ univ.erase j, Q j i) ∧
      (Fintype.card S = 1 → (∀ i : S, univ.erase i = ∅) ∧ ∑ i, w i * b i = 0) := by
  intro b c
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = w ⬝ᵥ (Q *ᵥ x) := by
        refine sum_congr rfl fun i _ ↦ congrArg (w i * ·) ?_
        change b i = ∑ j, Q i j * x j
        rw [← sum_erase_add _ _ (mem_univ i), hdiag, neg_mul, ← sub_eq_add_neg]
        simp only [b, mul_sub, sum_sub_distrib, sum_mul]
      _ = _ := (dotProduct_mulVec w Q x).trans (dotProduct_comm _ _)
  · intro j
    dsimp only [c]
    rw [← sum_erase_add _ _ (mem_univ j), hdiag, mul_neg, sub_eq_add_neg]
  · intro hcard
    have he (i : S) : univ.erase i = ∅ := by rw [univ_eq_singleton_of_card_one i hcard]; simp
    exact ⟨he, by simp [b, he]⟩

/-- **Testing zero migration drift on pure deme configurations.** For a backward rate matrix
on a nonempty finite set of demes and any real weights `w`, vanishing of the weighted drift
on the unit cube is equivalent to vanishing at every single-deme indicator, which is equivalent
to `w` annihilating `Q` on the left. The rate matrix need not be irreducible, and the weights
may have either sign.
For nonnegative weights summing to one, the weighted frequency lies in the unit interval and
the same test applies. With one deme all three conditions hold for every choice of weights.

The continuous-time criterion is derived here. The reference concerns only the discrete-time
backward migration convention.

Source: T. Nagylaki, *The strong-migration limit in geographically structured populations*,
J. Math. Biol. 9 (1980), 101–114, https://doi.org/10.1007/BF00275916 (not read; unverified). -/
public theorem IsRateMatrix.zero_drift_iff_pure {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) (w : S → ℝ) :
    let D := fun x : S → ℝ ↦ ∑ i, w i * ∑ j ∈ univ.erase i, Q i j * (x j - x i)
    let onCube := ∀ x : S → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → D x = 0
    let onPure := ∀ j : S, D (Pi.single j 1) = 0
    let balanced := ∀ j, ∑ i, w i * Q i j = 0
    (onCube ↔ onPure) ∧ (onPure ↔ balanced) ∧
      ((∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (∀ x : S → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → (∑ i, w i * x i) ∈ Set.Icc (0 : ℝ) 1) ∧
          (onCube ↔ balanced)) ∧
      (Fintype.card S = 1 → onCube ∧ onPure ∧ balanced) := by
  intro D onCube onPure balanced
  have hsingle (j i : S) : (Pi.single j 1 : S → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : i = j <;> simp [h]
  have htest : onCube → onPure := fun h j ↦ h _ (hsingle j)
  have hcoeff : onPure ↔ balanced := by
    refine forall_congr' fun j ↦ ?_
    have h := weighted_drift_coefficients Q hQ.nonneg_of_ne hQ.diag_eq _ (hsingle j) w
    have he : D (Pi.single j 1) = ∑ i, w i * Q i j :=
      h.1.trans (single_one_dotProduct j (w ᵥ* Q))
    rw [he]
  have hzero : balanced → onCube := by
    intro h x hx
    dsimp only [balanced] at h
    exact (weighted_drift_coefficients Q hQ.nonneg_of_ne hQ.diag_eq x hx w).1.trans
      (by simp [h])
  refine ⟨⟨htest, hzero ∘ hcoeff.mp⟩, hcoeff, ?_, ?_⟩
  · intro hw hsum
    refine ⟨?_, ⟨hcoeff.mp ∘ htest, hzero⟩⟩
    intro x hx
    change w ⬝ᵥ x ∈ Set.Icc (0 : ℝ) 1
    have hw' : 0 ≤ w := hw
    refine ⟨dotProduct_nonneg_of_nonneg hw' (fun i ↦ (hx i).1), ?_⟩
    calc
      _ ≤ w ⬝ᵥ 1 := dotProduct_le_dotProduct_of_nonneg_left (fun i ↦ (hx i).2) hw'
      _ = 1 := (dotProduct_one w).trans hsum
  · intro hcard
    have h : onCube := fun x hx ↦
      ((weighted_drift_coefficients Q hQ.nonneg_of_ne hQ.diag_eq x hx w).2.2 hcard).2
    exact ⟨h, htest h, hcoeff.mp (htest h)⟩

end ProbabilityTheory
