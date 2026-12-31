/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PatchIntake
import MathlibExt.Probability.Statistics.GoodnessOfFit.Pearson
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-! # Tests for patch intake with travel determined by the patch type -/

open Domains.Biology.Ecology.MarginalValue
open ProbabilityTheory MeasureTheory Filter
open ProbabilityTheory.PoissonProcess (arrivalTime count)
open scoped Topology

-- Each visit is equally likely to take no time or to have one unit of travel followed by
-- two units of residence. Test signed completed gains and a quadratic within-patch gain.
example :
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))
    let P := Measure.infinitePi fun _ : ℕ => μ
    let d (i : Fin 2) : ℝ := if i = 0 then 0 else 1
    let t (i : Fin 2) := 2 * d i
    let L (j : ℕ) (ω : ℕ → Fin 2) := d (ω j) + t (ω j)
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => arrivalTime L n ω / n) atTop (𝓝 (3 / 2)) ∧
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, -t (ω j)) / n) atTop (𝓝 (-1)) ∧
      (ω 0 = 0 → ω 1 = 0 → 2 ≤ count L 0 ω) ∧
      Tendsto (fun s : ℝ =>
        let n := count L s.toNNReal ω
        ((∑ j ∈ Finset.range n, t (ω j) ^ 2) +
          max 0 (s - arrivalTime L n ω - d (ω n)) ^ 2) / s) atTop (𝓝 (4 / 3)) := by
  intro μ P d t L
  have : IsProbabilityMeasure μ := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by norm_num) (ENNReal.natCast_ne_top _)⟩
  let x (i : Fin 2) := (d i, i)
  let X (j : ℕ) (ω : ℕ → Fin 2) := x (ω j)
  let p (_ : Fin 2) := (1 / 2 : ℝ)
  have mx : Measurable x := Measurable.of_discrete
  have hm (j) : Measurable (X j) := mx.comp (measurable_pi_apply j)
  have hn (j ω) : 0 ≤ (X j ω).1 := by simp [X, x, d]; split <;> simp
  have hi : iIndepFun X P := iIndepFun_infinitePi (X := fun _ => x) (fun _ => mx)
  have hd (j) : IdentDistrib (X j) (X 0) P P := by
    have eq (i : ℕ) : P.map (fun ω => ω i) = μ := Measure.infinitePi_map_eval _ i
    exact (IdentDistrib.mk (measurable_pi_apply j).aemeasurable
      (measurable_pi_apply 0).aemeasurable ((eq j).trans (eq 0).symm)).comp mx
  have hp (i) : P.real ((fun ω => ω 0) ⁻¹' {i}) = p i := by
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton i),
      Measure.infinitePi_map_eval]
    norm_num [μ, p]
  have hY : AEMeasurable (fun ω => ω 0) P := (measurable_pi_apply 0).aemeasurable
  have hT := (memLp_comp_of_discrete hY d).integrable (by norm_num)
  have hE : (∫ ω, d (ω 0) ∂P) = 1 / 2 := by
    rw [integral_comp_eq_sum_of_measureReal_preimage hY hp d]
    norm_num [Fin.sum_univ_two, d, p]
  have ht (i) : 0 ≤ t i := by unfold t d; split <;> norm_num
  let g (_ : Fin 2) (s : ℝ) := s ^ 2
  have hg (i) : g i 0 = 0 := by simp [g]
  have hpos (i s) (_ : 0 ≤ s) : 0 ≤ g i s := sq_nonneg _
  have hmono (i) : MonotoneOn (g i) (Set.Ici 0) := fun _ ha _ hb h => (sq_le_sq₀ ha hb).2 h
  have h₁ := (cycle_end_limits P X p _ t (fun _ s => -s) hm hn hi hd hp hT hE
    (by norm_num) ht).2.2
  have h₂ := ae_last_completed_patch P X p _ t g hm hn hi hd hp hT hE (by norm_num) ht hg hpos hmono
  have h₃ := continuous_intake_limit P X p _ t g hm hn hi hd hp hT hE (by norm_num) ht hg hpos hmono
  filter_upwards [h₁, h₂, h₃] with ω h₁ h₂ h₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert h₁.1 using 2
    rw [Fin.sum_univ_two]
    norm_num [p, t, d]
  · convert h₁.2 using 2
    rw [Fin.sum_univ_two]
    norm_num [p, t, d]
  · intro h₀ h₁'
    have h := (h₂ 0 le_rfl).1
    rw [Real.toNNReal_zero] at h
    exact h.2 (show arrivalTime L 2 ω ≤ 0 by
      norm_num [arrivalTime, L, Finset.sum_range_succ, h₀, h₁', t, d])
  · convert h₃ using 2
    rw [intakeRate, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [p, t, d, g]
