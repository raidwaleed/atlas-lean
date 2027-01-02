/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.SingleCellPoissonSampling
import Mathlib.Tactic.NormNum

/-! # Tests for the Poisson sampling model of single-cell counts -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
open Domains.Biology.Omics.SingleCellPoissonSampling

namespace DomainsTest.Biology.Omics.SingleCellPoissonSampling

-- A budget of `100` cells at `1000` reads per cell is `10^5` reads.
example : budget 100 1000 = 100000 := by
  norm_num [budget]

variable {nCells G : ℕ}
  (P : ProbabilityMeasure {x : Fin G → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1})

-- The model is a law, and its expression vectors are independent with law `P_X`.
example (γ : Fin nCells → ℝ≥0) (nReads : ℝ≥0) :
    IsProbabilityMeasure (samplingLaw P γ nReads) := by
  unfold samplingLaw
  infer_instance

example (γ : Fin nCells → ℝ≥0) (nReads : ℝ≥0) :
    (samplingLaw P γ nReads).map Prod.fst = Measure.pi fun _ => (P : Measure _) :=
  Measure.fst_compProd _ _

-- A cell with size factor `0` has all its counts `0` almost surely: a count of mean `0` is `0`
-- almost surely.
example (γ : Fin nCells → ℝ≥0) (nReads : ℝ≥0) (c : Fin nCells)
    (hc : γ c = 0) (g : Fin G) :
    ∀ᵐ ω ∂samplingLaw P γ nReads, ω.2 (c, g) = 0 := by
  have hm : MeasurableSet {ω : (Fin nCells → {x : Fin G → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}) ×
      (Fin nCells × Fin G → ℕ) | ω.2 (c, g) = 0} :=
    measurableSet_eq_fun ((measurable_pi_apply (c, g)).comp measurable_snd) measurable_const
  rw [samplingLaw, Measure.ae_compProd_iff hm]
  refine ae_of_all _ fun X => ?_
  rw [Kernel.comap_apply, piPoissonKernel_apply]
  have hmap := (measurePreserving_eval (fun cg : Fin nCells × Fin G =>
    poissonMeasure (γ cg.1 * nReads * ⟨(X cg.1).1 cg.2, (X cg.1).2.1 cg.2⟩)) (c, g)).map_eq
  have h0 : ∀ᵐ n ∂poissonMeasure (γ c * nReads * ⟨(X c).1 g, (X c).2.1 g⟩), n = 0 := by
    have h : γ c * nReads * ⟨(X c).1 g, (X c).2.1 g⟩ = 0 := by
      rw [hc, zero_mul]
      exact zero_mul _
    rw [h, poissonMeasure_zero, Filter.Eventually, ae_dirac_eq, Filter.mem_pure]
    rfl
  rw [← hmap] at h0
  exact ae_of_ae_map (measurable_pi_apply (c, g)).aemeasurable h0

-- The marginal law of a gene is a law on `[0, 1]`, and the moments are the moments of the
-- coordinate under `P_X`.
example (g : Fin G) : IsProbabilityMeasure (marginalLaw P g) := by
  unfold marginalLaw
  infer_instance

example (g : Fin G) : ∀ᵐ y ∂marginalLaw P g, y ∈ Set.Icc (0 : ℝ) 1 := by
  have hf : Measurable fun x : {x : Fin G → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1} => x.1 g :=
    (measurable_pi_apply g).comp measurable_subtype_coe
  rw [marginalLaw]
  refine (ae_map_iff hf.aemeasurable (p := fun y => y ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc).2
    (ae_of_all _ fun x => ⟨x.2.1 g,
      (Finset.single_le_sum (fun i _ => x.2.1 i) (Finset.mem_univ g)).trans_eq x.2.2⟩)

example (k : ℕ) (g : Fin G) : moment P k g = ∫ x, x.1 g ^ k ∂P.toMeasure := by
  have hf : Measurable fun x : {x : Fin G → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1} => x.1 g :=
    (measurable_pi_apply g).comp measurable_subtype_coe
  rw [moment, marginalLaw, integral_map hf.aemeasurable (continuous_pow k).aestronglyMeasurable]

-- At a point mass on the vertex `(1, 0)` of the simplex in `ℝ²`, gene `0` has all its moments
-- equal to `1` and the pairwise moment of the two genes is `0`.
example (v : {x : Fin 2 → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}) (hv : v.1 = ![1, 0]) (k : ℕ) :
    moment ⟨Measure.dirac v, inferInstance⟩ k 0 = 1 := by
  have hf : Measurable fun x : {x : Fin 2 → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1} => x.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  unfold moment marginalLaw
  rw [ProbabilityMeasure.coe_mk,
    integral_map hf.aemeasurable (continuous_pow k).aestronglyMeasurable, integral_dirac, hv]
  simp

example (v : {x : Fin 2 → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}) (hv : v.1 = ![1, 0]) :
    pairMoment ⟨Measure.dirac v, inferInstance⟩ 0 1 = 0 := by
  unfold pairMoment
  rw [ProbabilityMeasure.coe_mk, integral_dirac, hv]
  simp

-- Such a vertex exists.
example : ∃ v : {x : Fin 2 → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}, v.1 = ![1, 0] :=
  ⟨⟨![1, 0], fun g => by fin_cases g <;> norm_num, by norm_num [Fin.sum_univ_two]⟩, rfl⟩

end DomainsTest.Biology.Omics.SingleCellPoissonSampling
