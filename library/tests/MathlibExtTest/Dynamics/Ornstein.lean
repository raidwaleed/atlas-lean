/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ornstein
import MathlibExt.Dynamics.Ornstein.Entropy

/-! # Tests for the isomorphism of two-sided Bernoulli shifts -/

namespace MathlibExtTest.Dynamics.Ornstein

open MeasureTheory InformationTheory
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy MathlibExt.Dynamics.Ergodic.BernoulliShift
open MathlibExt.Dynamics.KolmogorovSinaiWanted MathlibExt.Dynamics.Ornstein
open scoped ENNReal

-- Extra null letters do not matter, including in the zero-entropy case.
example : IsIsomorphicMod0 (Measure.infinitePi fun _ : ℤ => (PMF.pure (0 : Fin 1)).toMeasure)
    twoSidedShift (Measure.infinitePi fun _ : ℤ => (PMF.pure (1 : Fin 3)).toMeasure)
    twoSidedShift := by
  apply ornstein_isomorphism
  simp [ksEntropy_twoSidedShift]

private noncomputable def fair : PMF (Fin 4) :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 4)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]; norm_num)

private noncomputable def biased : PMF (Fin 5) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (if i = 0 then 1 / 2 else 1 / 8)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (by intros; split <;> positivity)]
    norm_num [Fin.sum_univ_succ])

-- Different numbers of fixed points rule out an everywhere conjugacy.
example : IsIsomorphicMod0 (Measure.infinitePi fun _ : ℤ => fair.toMeasure) twoSidedShift
    (Measure.infinitePi fun _ : ℤ => biased.toMeasure) twoSidedShift := by
  apply ornstein_isomorphism
  rw [ksEntropy_twoSidedShift, ksEntropy_twoSidedShift, PMF.toMeasure_toPMF,
    PMF.toMeasure_toPMF, ← shannonEntropyNats_eq_mul_log_two, ← shannonEntropyNats_eq_mul_log_two]
  apply congrArg ENNReal.ofReal
  have h4 := Real.log_pow 2 2
  have h8 := Real.log_pow 2 3
  norm_num at h4 h8
  norm_num [shannonEntropyNats, fair, biased, PMF.ofFintype_apply, Fin.sum_univ_succ,
    Real.negMulLog]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_one, h4, h8]
  ring

end MathlibExtTest.Dynamics.Ornstein
