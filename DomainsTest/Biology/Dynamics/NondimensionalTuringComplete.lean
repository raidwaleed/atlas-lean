/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.NondimensionalTuringComplete
import Domains.Biology.Dynamics.PlanarStability

/-!
# Tests for `Domains.Biology.Dynamics.NondimensionalTuringComplete`

Positive nonzero tests of `nondimensional_turing_conditions` at concrete parameters
`F = 4, G = 2, D = 20` (verifying Turing instability, the dispersion determinant formula,
existence of an unstable mode `k = 1 / 2`, critical diffusion ratio `D_c = (√2 + 2)² < 20`,
and existence of unstable Neumann modes on long intervals), plus a genuine negative boundary test
dropping `0 < D` at `F = 4, G = 2, D = -1`.
-/

namespace DomainsTest.Biology.Dynamics.NondimensionalTuringComplete

open Matrix MathlibExt.Biology.Dynamics.TuringPatterns
  WantedExt.Biology.NondimensionalTuringWanted

/-- Positive nonzero test for `nondimensional_turing_conditions` at `F = 4, G = 2, D = 20`:
`J` is Hurwitz, `D > D_c = (√2 + 2)²`, `det (J - k² diag(1, 20)) = 20 k⁴ - 18 k² + 2`,
the mode `k = 1 / 2` is unstable, and every sufficiently long interval admits an unstable
Neumann mode `n ≥ 1`. -/
example :
    (nondimJacobian 4 2).IsHurwitz ∧
    (modeMatrix (nondimJacobian 4 2) 1 20 (1 / 2)).det = -(5 / 4) ∧
    IsUnstableMode (nondimJacobian 4 2) 1 20 (1 / 2) ∧
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ n : ℕ, 1 ≤ n ∧
      IsUnstableMode (nondimJacobian 4 2) 1 20 (neumannWavenumber L n) := by
  obtain ⟨h1, h2, _, _, _, h6, h7⟩ :=
    nondimensional_turing_conditions (F := 4) (G := 2) (D := 20)
      (by norm_num) (by norm_num) (by norm_num)
  have hDc : (Real.sqrt (4 - 2) + Real.sqrt 4) ^ 2 < 20 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [show (4 : ℝ) - 2 = 2 by norm_num, h4]
    nlinarith
  have ht : 2 * Real.sqrt (20 * (4 - 2)) < 20 - 2 := (h6 (by norm_num) (by norm_num)).mpr hDc
  have hH : (nondimJacobian 4 2).IsHurwitz := (h1.mpr ⟨by norm_num, by norm_num, ht⟩).1
  have hdet : (modeMatrix (nondimJacobian 4 2) 1 20 (1 / 2)).det = -(5 / 4) := by
    rw [h2]; norm_num
  have hmode : IsUnstableMode (nondimJacobian 4 2) 1 20 (1 / 2) :=
    isUnstableMode_iff.mpr (Or.inr (by linarith))
  exact ⟨hH, hdet, hmode, (h7 (by norm_num) (by norm_num) hDc).2⟩

/-- Genuine negative boundary test: dropping ONLY `0 < D` by taking `F = 4, G = 2, D = -1`
makes the first equivalence of `nondimensional_turing_conditions` fail — `J` is Hurwitz and
`k = 2` is an unstable mode (`det = -2 < 0`), yet `2 √((-1)(4 - 2)) = 0 ≮ -3 = D - G`. -/
example :
    ¬(((nondimJacobian 4 2).IsHurwitz ∧
        ∃ k : ℝ, IsUnstableMode (nondimJacobian 4 2) 1 (-1) k) ↔
      (2 : ℝ) < 4 ∧ 1 < (2 : ℝ) ∧ 2 * Real.sqrt ((-1) * (4 - 2)) < (-1) - 2) := by
  intro hiff
  have hH : (nondimJacobian 4 2).IsHurwitz := by
    rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
    simp [nondimJacobian, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num
  have hmode : IsUnstableMode (nondimJacobian 4 2) 1 (-1) 2 := by
    rw [isUnstableMode_iff, det_modeMatrix]
    right
    simp [dispersionDet, nondimJacobian, Matrix.det_fin_two]
    norm_num
  have hrhs := hiff.mp ⟨hH, 2, hmode⟩
  have hsqrt : Real.sqrt ((-1 : ℝ) * (4 - 2)) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  linarith [hrhs.2.2]

end DomainsTest.Biology.Dynamics.NondimensionalTuringComplete
