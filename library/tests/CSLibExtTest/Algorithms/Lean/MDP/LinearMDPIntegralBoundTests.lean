/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearMDPIntegralBound
import Mathlib.Tactic

/-!
# Tests for linear MDPs with an integral bound

One stage, the two states `false` and `true`, one action and the constant feature $1$ in
$\mathbb{R}^1$. The joint law gives reward $0$ with next state `false` or reward $1$ with next
state `true`, each with probability $1/2$. With the counting measure on the states, the vector of
the rewards $\theta = 1/2$ and the constant densities $\psi = 1/2$, the stage is linear and the
example is a linear MDP with an integral bound, though its joint law is not the product of its
marginals. The Bellman backup of the indicator of `true` is linear in the feature, with a weight
of norm at most $2$.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open Cslib.Algorithms.Lean.MarkovDecision.LinearPEVI

namespace CSLibExtTest.Algorithms.Lean.MDP.LinearMDPIntegralBoundTests

/-- **The joint law of the example: reward $0$ with next state `false`, or reward $1$ with next
state `true`, each with probability $1/2$.** -/
noncomputable def coupled : Measure (ℝ × Bool) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac ((0 : ℝ), false) + (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ), true)

instance : IsProbabilityMeasure coupled := ⟨by
  simp [coupled, ENNReal.inv_two_add_inv_two]⟩

/-- **The joint-law kernel of the example, `coupled` at every state, action and stage.** -/
noncomputable def J : Fin 1 → Kernel (Bool × Unit) (ℝ × Bool) := fun _ => Kernel.const _ coupled

/-- **The feature map of the example, with the constant feature $1$.** -/
noncomputable def φ : Bool × Unit → EuclideanSpace ℝ (Fin 1) := fun _ => WithLp.toLp 2 fun _ => 1

-- The joint law of `univ ×ˢ B`.
private theorem coupled_univ_prod (B : Set Bool) :
    coupled.real (univ ×ˢ B) = 2⁻¹ * (B.indicator 1 false) + 2⁻¹ * (B.indicator 1 true) := by
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  simp only [coupled, measureReal_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.univ.prod hB)]
  by_cases hf : false ∈ B <;> by_cases ht : true ∈ B <;>
    simp [hf, ht, ENNReal.inv_two_add_inv_two]; norm_num

-- The counting measure of a set of booleans.
private theorem count_real (B : Set Bool) :
    Measure.count.real B = B.indicator 1 false + B.indicator 1 true := by
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  rw [measureReal_def, Measure.count_apply_finite' (Set.toFinite B) hB]
  by_cases hf : false ∈ B <;> by_cases ht : true ∈ B
  · have : B = univ := by ext b; cases b <;> simp [hf, ht]
    subst this; simp; norm_num
  · have : B = {false} := by ext b; cases b <;> simp [hf, ht]
    subst this; simp
  · have : B = {true} := by ext b; cases b <;> simp [hf, ht]
    subst this; simp
  · have : B = ∅ := by ext b; cases b <;> simp [hf, ht]
    subst this; simp

/-- **The vector of the rewards of the example, $\theta = 1/2$.** -/
noncomputable def θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => 2⁻¹

/-- **The densities of the example with respect to the counting measure, $\psi = 1/2$.** -/
noncomputable def ψ : Bool → EuclideanSpace ℝ (Fin 1) := fun _ => WithLp.toLp 2 fun _ => 2⁻¹

/-- **The stage of the example is linear with the counting measure, $\theta = 1/2$ and
$\psi = 1/2$.** -/
theorem stage : IsIntegralBoundStage Measure.count (J 0) φ θ ψ where
  integrable i := integrable_const _
  transition_eq xa B hB := by
    rw [J, Kernel.const_apply, coupled_univ_prod, Fin.sum_univ_one]
    simp only [φ, ψ, PiLp.toLp_apply, one_mul]
    rw [withDensityᵥ_apply (integrable_const _) hB, setIntegral_const, smul_eq_mul]
    simp only [count_real]
    ring
  reward_eq xa := by
    have h1 : Integrable (fun p : ℝ × Bool => p.1)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac ((0 : ℝ), false)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (fun p : ℝ × Bool => p.1)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ), true)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [J, Kernel.const_apply, coupled, integral_add_measure h1 h2, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp [φ, θ, PiLp.inner_apply]
  norm_le := by
    rw [EuclideanSpace.norm_eq]
    simp [θ]
    norm_num
  integral_norm_le := by
    simp only [ψ, EuclideanSpace.norm_eq, integral_const, smul_eq_mul]
    rw [count_real]
    simp
    norm_num

/-- **The example is a linear MDP with an integral bound, with one stage, two states, one action
and the constant feature $1$.** -/
theorem isLinearMDPIntegralBound : IsLinearMDPIntegralBound J φ := by
  unfold IsLinearMDPIntegralBound
  refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ => ?_, Measure.count, fun h => ?_⟩
  · unfold J; infer_instance
  · simp [J, coupled, ENNReal.inv_two_add_inv_two]
  · simp [φ, EuclideanSpace.norm_eq]
  · fin_cases h; exact ⟨θ, ψ, stage⟩

/-- **The joint law of the example is not the product of its marginals: it gives the pair of reward
$0$ and next state `true` probability $0$, the product $1/4$.** -/
example : coupled ≠ (coupled.map Prod.fst).prod (coupled.map Prod.snd) := by
  intro h
  have h1 : coupled ({(0 : ℝ)} ×ˢ {true}) = 0 := by simp [coupled]
  have h2 : ((coupled.map Prod.fst).prod (coupled.map Prod.snd)) ({(0 : ℝ)} ×ˢ {true}) = 4⁻¹ := by
    rw [Measure.prod_prod, Measure.map_apply measurable_fst (measurableSet_singleton _),
      Measure.map_apply measurable_snd (measurableSet_singleton _)]
    simp [coupled]
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  rw [h, h2] at h1
  norm_num at h1

/-- **In the example, the Bellman backup of the indicator of the state `true` is linear in the
features, with a weight of norm at most $2$.** -/
example : (∀ xa, backup J 0 (fun b => if b then 1 else 0) xa =
      inner ℝ (φ xa) (backupWeight Measure.count θ ψ (fun b => if b then 1 else 0))) ∧
    ‖backupWeight Measure.count θ ψ (fun b : Bool => if b then (1 : ℝ) else 0)‖ ≤
      (1 + 1) * √(Fintype.card (Fin 1)) :=
  backup_eq_inner_and_norm_backupWeight_le isLinearMDPIntegralBound stage one_pos
    (measurable_of_countable _) fun b => by cases b <;> simp

end CSLibExtTest.Algorithms.Lean.MDP.LinearMDPIntegralBoundTests
