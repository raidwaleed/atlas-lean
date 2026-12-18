/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRIDistributedDelayRelapseStability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.NormNum

/-! # Tests for SIRI distributed-delay relapse stability theorems -/

open Set Domains.Biology.Epidemiology.SIRIDistributedDelayRelapse
open WantedExt.Biology.Epidemiology.SIRIDistributedDelayRelapseWanted

namespace DomainsTest.Biology.Epidemiology.SIRIDistributedDelayRelapseStability

private def rates (b : ℝ) (hb : 0 < b) : Rates :=
  ⟨1, 1, b, 1, 1, 1, by norm_num, by norm_num, hb, by norm_num, by norm_num, by norm_num⟩

private def massAction (z : ℝ × ℝ) : ℝ := z.1 * z.2

private theorem massAction_incidence : IsIncidence massAction where
  continuousOn := (continuous_fst.mul continuous_snd).continuousOn
  smooth := (contDiff_fst.mul contDiff_snd).contDiffOn
  nonneg _ hs _ hi := mul_nonneg hs hi
  zero_left _ _ := zero_mul _
  zero_right _ _ := mul_zero _
  susceptible _ hi _ _ _ _ hab := mul_lt_mul_of_pos_right hab hi
  infective _ hs _ _ _ _ hab := mul_le_mul_of_nonneg_left hab hs
  ratio_anti _ _ _ ha _ hb _ := by simp [massAction, ne_of_gt ha, ne_of_gt hb]
  ratio_bdd s _ := ⟨s, by rintro _ ⟨i, hi, rfl⟩; simp [massAction, ne_of_gt hi]⟩

private noncomputable def uniformKernel : Kernel where
  h := 1
  density := fun _ => 1
  horizon_pos := by norm_num
  continuousOn := continuousOn_const
  nonneg _ _ := by norm_num
  normalized := by simp

private theorem reproductionNumber_massAction (b : ℝ) (hb : 0 < b) :
    reproductionNumber (rates b hb) massAction = b / (5 / 2) := by
  have hd := (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  norm_num [reproductionNumber, diseaseFree, removal, rates, massAction, hd]

private noncomputable def histPos : ℝ → State := fun _ => (1 / 2, 1 / 4, 1 / 4)

private theorem histPos_admissible : AdmissibleHistory uniformKernel histPos :=
  ⟨fun _ _ => ⟨by norm_num [histPos], by norm_num [histPos], by norm_num [histPos]⟩,
    by norm_num [histPos], by norm_num [histPos], by norm_num [histPos]⟩

-- Positive test 1: `global_existence` produces a global solution matching the nonzero history.
example : ∃ x : ℝ → State,
    IsSolution (rates 1 (by norm_num)) uniformKernel massAction x ∧
      x 0 = (1 / 2, 1 / 4, 1 / 4) := by
  obtain ⟨x, h_eq, hx⟩ := global_existence (rates 1 (by norm_num)) uniformKernel massAction
    massAction_incidence histPos continuousOn_const histPos_admissible
  exact ⟨x, hx, by simpa [histPos] using h_eq ⟨by norm_num [uniformKernel], le_rfl⟩⟩

-- Positive test 2: `positive_invariant` keeps all compartments strictly positive and bounded.
example : ∃ x : ℝ → State,
    IsSolution (rates 1 (by norm_num)) uniformKernel massAction x ∧
      0 < (x 1).1 ∧ 0 < (x 1).2.1 ∧ 0 < (x 1).2.2 ∧
        (x 1).1 + (x 1).2.1 + (x 1).2.2 ≤ 1 := by
  obtain ⟨x, h_eq, hx⟩ := global_existence (rates 1 (by norm_num)) uniformKernel massAction
    massAction_incidence histPos continuousOn_const histPos_admissible
  have hx0 : x 0 = histPos 0 := h_eq ⟨by norm_num [uniformKernel], le_rfl⟩
  have hx_adm : AdmissibleHistory uniformKernel x :=
    ⟨fun t ht => h_eq ht ▸ histPos_admissible.1 t ht,
      hx0 ▸ histPos_admissible.2.1, hx0 ▸ histPos_admissible.2.2.1, hx0 ▸ histPos_admissible.2.2.2⟩
  have hpi := positive_invariant (rates 1 (by norm_num)) uniformKernel massAction
    massAction_incidence x hx hx_adm 1 (by norm_num)
  refine ⟨x, hx, hpi.1, hpi.2.1, hpi.2.2.1, ?_⟩
  have h_sum := hpi.2.2.2 (by rw [hx0]; norm_num [histPos, rates])
  simpa [rates] using h_sum

-- Positive test 3: `diseaseFree_stable_iff` gives GAS of the DFE when `R₀ ≤ 1`.
example : GloballyAsymptoticallyStable (rates 1 (by norm_num)) uniformKernel massAction
    (diseaseFree (rates 1 (by norm_num))) := by
  rw [diseaseFree_stable_iff (rates 1 (by norm_num)) uniformKernel massAction massAction_incidence]
  rw [reproductionNumber_massAction]
  norm_num

-- Positive test 4: `endemic_stable` gives GAS of the nonzero endemic equilibrium when `R₀ > 1`.
example : GloballyAsymptoticallyStable (rates 5 (by norm_num)) uniformKernel massAction
    (1 / 2, 1 / 5, 1 / 10) := by
  refine endemic_stable (rates 5 (by norm_num)) uniformKernel massAction massAction_incidence ?_
    (1 / 2, 1 / 5, 1 / 10) ?_
  · rw [reproductionNumber_massAction]; norm_num
  · norm_num [IsEndemic, IsEquilibrium, field, massAction, rates, Prod.ext_iff]

-- Negative boundary test: when `R₀ > 1`, the disease-free equilibrium is NOT GAS.
example : ¬ GloballyAsymptoticallyStable (rates 5 (by norm_num)) uniformKernel massAction
    (diseaseFree (rates 5 (by norm_num))) := by
  rw [diseaseFree_stable_iff (rates 5 (by norm_num)) uniformKernel massAction massAction_incidence]
  rw [reproductionNumber_massAction]
  norm_num

#print axioms global_existence
#print axioms positive_invariant
#print axioms diseaseFree_stable_iff
#print axioms endemic_stable

end DomainsTest.Biology.Epidemiology.SIRIDistributedDelayRelapseStability
