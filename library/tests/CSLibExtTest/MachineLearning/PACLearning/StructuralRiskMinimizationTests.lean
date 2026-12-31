/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PACLearning.StructuralRiskMinimization
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Tests for structural risk minimization over a countable union of classes

* The weights $6/(\pi^2 (n + 1)^2)$ lie in $(0, 1]$ and sum to $1$.
* With these weights, the samples on which every class of the union is representative at its
  accuracy form a measurable set of probability at least $1 - \delta$.

The second example assumes measurable misclassification sets, uniform convergence bounds $N_n$,
$\delta \in (0, 1)$ and accuracies $\varepsilon_n$ equal to $1$ or in $(0, 1)$ with
$N_n(\varepsilon_n, w_n \delta) \le m$; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.StructuralRiskMinimizationTests

open MeasureTheory Real Cslib.MachineLearning.PACLearning

-- The weights of structural risk minimization.
private theorem hasSum_weights : HasSum (fun n : ℕ ↦ 6 / (π ^ 2 * ((n : ℝ) + 1) ^ 2)) 1 := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  norm_num at h
  have h2 := h.mul_left (6 / π ^ 2)
  have hπ : π ^ 2 ≠ 0 := by positivity
  convert h2 using 1
  · funext n
    field_simp
  · field_simp

-- Each weight lies in `(0, 1]`.
private theorem weights_mem (n : ℕ) : 6 / (π ^ 2 * ((n : ℝ) + 1) ^ 2) ∈ Set.Ioc 0 1 := by
  have hπ : (3 : ℝ) < π := pi_gt_three
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  nlinarith

/-- The weights $6/(\pi^2 (n + 1)^2)$ sum to one. -/
example : ∑' n : ℕ, 6 / (π ^ 2 * ((n : ℝ) + 1) ^ 2) = 1 := hasSum_weights.tsum_eq

/-- With the weights $6/(\pi^2 (n + 1)^2)$, every class of the union is representative at its
accuracy with probability at least $1 - \delta$. -/
example {X : Type*} [MeasurableSpace X] (Hs : ℕ → ConceptClass X Bool)
    (hmeas : ∀ n, ∀ h ∈ Hs n, MeasurableSet {p : X × Bool | h p.1 ≠ p.2})
    (N : ℕ → ℝ → ℝ → ℕ)
    (hN : ∀ n, IsUniformConvergenceBound (fun h : Hs n ↦ zeroOneLoss (h : X → Bool)) (N n))
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (m : ℕ) [NeZero m] {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) {ε : ℕ → ℝ}
    (hε : ∀ n, ε n = 1 ∨
      (ε n ∈ Set.Ioo 0 1 ∧ N n (ε n) (6 / (π ^ 2 * ((n : ℝ) + 1) ^ 2) * δ) ≤ m)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real {S | ∀ n,
      IsRepresentative (fun h : Hs n ↦ zeroOneLoss (h : X → Bool)) D S (ε n)} :=
  (measureReal_forall_isRepresentative_ge Hs hmeas N hN D m hδ weights_mem
    hasSum_weights.summable hasSum_weights.tsum_eq.le hε).2

end CSLibExtTest.MachineLearning.StructuralRiskMinimizationTests
