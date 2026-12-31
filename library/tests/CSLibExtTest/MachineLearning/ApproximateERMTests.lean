/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ApproximateERM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Approximate selection without attainment and the zero-tolerance boundary -/

open ApproximateERM MeasureTheory Set Cslib.MachineLearning.PACLearning
open CSLibExt.MachineLearning.GeneralizationBounds (empiricalRisk risk)

namespace ApproximateERMTest

-- Every positive constant loss can be halved, yet a single rule works for all samples.
private def loss (h : Ioi (0 : ℝ)) (_ : ℝ) : ℝ := h.val

example (η : ℝ) (hη : 0 < η) :
    (∃ A : (Fin 1 → ℝ) → Ioi (0 : ℝ),
      ∀ S h, empiricalRisk loss S (A S) ≤ empiricalRisk loss S h + η) ∧
    (∀ (S : Fin 1 → ℝ) (h : Ioi (0 : ℝ)),
      ∃ g, empiricalRisk loss S g < empiricalRisk loss S h) := by
  refine ⟨exists_rule loss (fun h _ => h.property.le) 1 η hη, ?_⟩
  intro S h
  refine ⟨⟨h.val / 2, half_pos h.property⟩, ?_⟩
  simpa [empiricalRisk, Fin.sum_univ_one, loss] using half_lt_self h.property

-- The output loss is integrable for every input, even for a zero-probability tuple.
example (A : (Fin 1 → ℝ) → Bool) :
    let L := fun (_ : Bool) (_ : ℝ) => (0 : ℝ)
    let D := Measure.dirac (0 : ℝ)
    Integrable (L (A fun _ => 1)) D ∧
    (Measure.pi fun _ : Fin 1 => D)
      {S | (⨅ h, risk L D h) + 1 / 2 + 0 < risk L D (A S)} ≤ ENNReal.ofReal (1 / 3) := by
  intro L D
  have hN : IsUniformConvergenceBound L (fun _ _ => 1) := by
    intro ε δ hε hδ D _ m _ _
    have hr : {S : Fin m → ℝ | IsRepresentative L D S ε} = univ := by
      refine eq_univ_of_forall fun S h => ⟨integrable_const _, ?_⟩
      simpa [L, empiricalRisk, risk] using hε.1.le
    rw [hr, probReal_univ]
    exact ⟨MeasurableSet.univ, sub_le_self _ hδ.1.le⟩
  have h := failure_bound L (fun _ _ => 1) hN (fun _ _ => le_rfl)
    (ε := 1 / 2) (δ := 1 / 3) (η := 0) (by norm_num [mem_Ioo]) (by norm_num [mem_Ioo])
    le_rfl le_rfl A (by simp [L, empiricalRisk]) D
  exact ⟨h.2.1 (fun _ => 1), h.2.2⟩

end ApproximateERMTest
