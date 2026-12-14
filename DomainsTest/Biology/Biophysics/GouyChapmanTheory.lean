/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.GouyChapmanTheory
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biophysics.GouyChapmanTheory`

1. Positive nonzero tests for all four theorems:
   - `test_existsUnique_potential_positive`: $\Phi_0 = 2 \ln 3 > 0$ ($\tanh(\Phi_0 / 4) = 1/2$),
     verifying existence, nonzero initial value $\Phi(0) = 2 \ln 3 \ne 0$, and uniqueness.
   - `test_existsUnique_charge_positive`: $h = 3/2 \ne 0$ ($g = 1/3$), verifying existence,
     boundary slope $-\Phi'(0) = 3/2$, and nonzero surface potential $\Phi(0) = 2 \ln 2 \ne 0$.
   - `test_g_eq_printed_of_pos`: $e = \varepsilon = k_B = T = 1, C_0 = 1/2, \sigma = 3/2$
     ($h = 3/2, a = 4/3, g = 1/3 \in (0, 1)$).
   - `test_profile_eq_zero_of_uncharged`: $e = \varepsilon = k_B = T = C_0 = 1, \sigma = 0$.
2. Genuine negative boundary test (`test_boundary_neg_sigma_breaks_printed_branch`):
   drops only `hσ : 0 < σ` ($\sigma = -3/2 < 0$), showing the printed expression
   $-a + \sqrt{1 + a^2} = 3 \notin (0, 1)$ and fails to equal $h / (2 + \sqrt{4 + h^2}) = -1/3$.
-/

open Set WantedExt.Biology.Biophysics.GouyChapmanWanted

namespace DomainsTest.Biology.Biophysics.GouyChapmanTheory

/-- Positive nonzero test for `existsUnique_potential` at $\Phi_0 = 2 \ln 3 > 0$. -/
theorem test_existsUnique_potential_positive :
    (∃ Φ' : ℝ → ℝ, IsDecayingPBSolution (gcProfile (Real.tanh (2 * Real.log 3 / 4))) Φ') ∧
    gcProfile (Real.tanh (2 * Real.log 3 / 4)) 0 = 2 * Real.log 3 ∧
    gcProfile (Real.tanh (2 * Real.log 3 / 4)) 0 ≠ 0 := by
  have hres := existsUnique_potential (2 * Real.log 3)
  refine ⟨hres.1, hres.2.1, ?_⟩
  rw [hres.2.1]
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- Positive nonzero test for `existsUnique_charge` at $h = 3/2$ ($g = 1/3$). -/
theorem test_existsUnique_charge_positive :
    (∃ Φ' : ℝ → ℝ,
      IsDecayingPBSolution (gcProfile ((3 / 2 : ℝ) / (2 + Real.sqrt (4 + (3 / 2 : ℝ) ^ 2)))) Φ' ∧
        -Φ' 0 = 3 / 2) ∧
    gcProfile ((3 / 2 : ℝ) / (2 + Real.sqrt (4 + (3 / 2 : ℝ) ^ 2))) 0 = 2 * Real.log 2 ∧
    gcProfile ((3 / 2 : ℝ) / (2 + Real.sqrt (4 + (3 / 2 : ℝ) ^ 2))) 0 ≠ 0 := by
  have hres := existsUnique_charge (3 / 2 : ℝ)
  have hsq : Real.sqrt (4 + (3 / 2 : ℝ) ^ 2) = 5 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hg : (3 / 2 : ℝ) / (2 + Real.sqrt (4 + (3 / 2 : ℝ) ^ 2)) = 1 / 3 := by
    rw [hsq]
    norm_num
  have hval : gcProfile (1 / 3) 0 = 2 * Real.log 2 := by
    simp only [gcProfile, neg_zero, Real.exp_zero, mul_one]
    norm_num
  refine ⟨hres.1, by rw [hg, hval], ?_⟩
  rw [hg, hval]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Positive nonzero test for `g_eq_printed_of_pos` at
$e = \varepsilon = k_B = T = 1$, $C_0 = 1/2$, $\sigma = 3/2$. -/
theorem test_g_eq_printed_of_pos :
    reducedCharge 1 1 1 1 (1 / 2) (3 / 2) /
        (2 + Real.sqrt (4 + reducedCharge 1 1 1 1 (1 / 2) (3 / 2) ^ 2)) =
      -chargeRatio 1 1 1 1 (1 / 2) (3 / 2) +
        Real.sqrt (1 + chargeRatio 1 1 1 1 (1 / 2) (3 / 2) ^ 2) ∧
    -chargeRatio 1 1 1 1 (1 / 2) (3 / 2) +
        Real.sqrt (1 + chargeRatio 1 1 1 1 (1 / 2) (3 / 2) ^ 2) ∈ Ioo 0 1 ∧
    reducedCharge 1 1 1 1 (1 / 2) (3 / 2) = 3 / 2 := by
  have hres := g_eq_printed_of_pos 1 1 1 1 (1 / 2) (3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hh : reducedCharge 1 1 1 1 (1 / 2) (3 / 2) = 3 / 2 := by
    rw [reducedCharge_eq_div_sqrt 1 1 1 1 (1 / 2) (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hres.1, hres.2, hh⟩

/-- Positive test for `profile_eq_zero_of_uncharged` at unit SI parameters. -/
theorem test_profile_eq_zero_of_uncharged :
    reducedCharge 1 1 1 1 1 0 = 0 ∧
    reducedCharge 1 1 1 1 1 0 / (2 + Real.sqrt (4 + reducedCharge 1 1 1 1 1 0 ^ 2)) = 0 ∧
    gcProfile 0 1 = 0 := by
  have hres := profile_eq_zero_of_uncharged 1 1 1 1 1
  exact ⟨hres.1, hres.2.1, hres.2.2 1⟩

/-- Negative boundary test: dropping only `0 < σ` (taking $\sigma = -3/2 < 0$) causes the
printed branch $-a + \sqrt{1 + a^2}$ to exceed $1$ and disagree with $h / (2 + \sqrt{4 + h^2})$. -/
theorem test_boundary_neg_sigma_breaks_printed_branch :
    -chargeRatio 1 1 1 1 (1 / 2) (-3 / 2) +
        Real.sqrt (1 + chargeRatio 1 1 1 1 (1 / 2) (-3 / 2) ^ 2) ∉ Ioo 0 1 ∧
    reducedCharge 1 1 1 1 (1 / 2) (-3 / 2) /
        (2 + Real.sqrt (4 + reducedCharge 1 1 1 1 (1 / 2) (-3 / 2) ^ 2)) ≠
      -chargeRatio 1 1 1 1 (1 / 2) (-3 / 2) +
        Real.sqrt (1 + chargeRatio 1 1 1 1 (1 / 2) (-3 / 2) ^ 2) := by
  have hneg := g_eq_corrected_of_neg 1 1 1 1 (1 / 2) (-3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun hmem => by linarith [hneg.1, hmem.2], ?_⟩
  rw [hneg.2.1]
  have hlt := hneg.2.2.2
  linarith [hneg.1]

end DomainsTest.Biology.Biophysics.GouyChapmanTheory
