/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Dyadic splitting of a sum

For `1 ≤ U₁` and `U ≤ 32 U₁`, a sum over `U₁ ≤ u < U` is a sum of at most five sums over
`m ≤ u < m'` with `m' ≤ 2m`, so a bound `D ≥ 0` for such dyadic sums bounds it by `5D`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset

/- For `1 ≤ U₁` and `U ≤ 32 U₁`: the bound `5D` for the sum over `U₁ ≤ u < U` from a bound
`D ≥ 0` for every sum over `m ≤ u < m'` with `U₁ ≤ m`, `m' ≤ 2m` and `m' ≤ U`. -/
public lemma norm_sum_dyadic_le {F : ℕ → ℂ} {U₁ U : ℕ} {D : ℝ} (hU₁ : 1 ≤ U₁) (hU : U ≤ 32 * U₁)
    (hD : ∀ m m' : ℕ, U₁ ≤ m → m' ≤ 2 * m → m' ≤ U → ‖∑ u ∈ Ico m m', F u‖ ≤ D) (hD0 : 0 ≤ D) :
    ‖∑ u ∈ Ico U₁ U, F u‖ ≤ 5 * D := by
  have key : ∀ j : ℕ, j ≤ 5 → ‖∑ u ∈ Ico U₁ (min U (U₁ * 2 ^ j)), F u‖ ≤ j * D := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have ih' := ih (by omega)
      have hle : min U (U₁ * 2 ^ j) ≤ min U (U₁ * 2 ^ (j + 1)) := by
        apply min_le_min le_rfl
        rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := j)]
      have hle1 : U₁ ≤ min U (U₁ * 2 ^ j) ∨ min U (U₁ * 2 ^ j) < U₁ := le_or_gt _ _
      rcases hle1 with h1 | h1
      · rw [← Finset.sum_Ico_consecutive _ h1 hle]
        refine (norm_add_le _ _).trans ?_
        have h2 : ‖∑ u ∈ Ico (min U (U₁ * 2 ^ j)) (min U (U₁ * 2 ^ (j + 1))), F u‖ ≤ D := by
          rcases le_total U (U₁ * 2 ^ j) with h3 | h3
          · rw [min_eq_left h3, min_eq_left (h3.trans (by rw [pow_succ]; nlinarith)),
              Finset.Ico_self, Finset.sum_empty, norm_zero]
            exact hD0
          · rw [min_eq_right h3]
            refine hD _ _ (by nlinarith [Nat.one_le_two_pow (n := j)]) ?_ (min_le_left _ _)
            refine (min_le_right _ _).trans (le_of_eq ?_)
            ring
        push_cast
        linarith
      · -- `U < U₁`: all sums are empty
        have hU1 : U < U₁ := by
          rcases le_total U (U₁ * 2 ^ j) with h3 | h3
          · rw [min_eq_left h3] at h1; exact h1
          · rw [min_eq_right h3] at h1; nlinarith [Nat.one_le_two_pow (n := j)]
        rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, norm_zero]
        positivity
  have h5 := key 5 le_rfl
  have hmin : min U (U₁ * 2 ^ 5) = U := min_eq_left (by norm_num; omega)
  rw [hmin] at h5
  exact_mod_cast h5

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
