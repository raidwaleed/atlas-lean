/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.UnprojectedSGD

/-!
# Tests for averaged unprojected stochastic gradient descent

* The second iterate is $-\eta v_0$.
* For a linear objective $f(w)=\langle a,w\rangle$, $B,\rho>0$, $T\ge 1$ and constant updates
  $a$ of norm at most $\rho$, the expected objective at the average from zero with step
  $B/(\rho\sqrt T)$ is at most $f(u)+B\rho/\sqrt T$ for $\|u\|\le B$.

Each example states its assumptions in its docstring.
-/

namespace CSLibExtTest.MachineLearning.UnprojectedSGDTests

open CSLibExt.MachineLearning.UnprojectedSGD MeasureTheory Finset
open scoped RealInnerProductSpace

/-- In a real inner product space, for any step size $\eta$ and update vectors $v$, the iterate
after one step is $-\eta\, v_0$. -/
example {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (η : ℝ) (v : ℕ → Ω → E)
    (ω : Ω) : sgdIter η v 1 ω = -(η • v 0 ω) := by
  rw [sgdIter_succ, sgdIter_zero, zero_sub]

/-- In a finite-dimensional real inner product space with the Borel σ-algebra, on a probability
space, for the linear objective $f(w) = \langle a, w\rangle$ with $\|a\| \le \rho$, $B, \rho > 0$
and $T \ge 1$, from zero with step $B/(\rho\sqrt T)$ the constant updates $v_t = a$ give
$\mathbb E[f(\bar w)] - f(u) \le B\rho/\sqrt T$ for every $u$ with $\|u\| \le B$, where $\bar w$ is
the average of the first $T$ pre-update iterates. -/
example {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (a : E) {B ρ : ℝ} (hB : 0 < B) (hρ : 0 < ρ) (ha : ‖a‖ ≤ ρ) {T : ℕ}
    (hT : 0 < T) {u : E} (hu : ‖u‖ ≤ B) :
    ∫ ω, ⟪a, (T : ℝ)⁻¹ • ∑ t ∈ range T, sgdIter (B / (ρ * √T)) (fun _ _ => a) t ω⟫ ∂μ -
      ⟪a, u⟫ ≤ B * ρ / √T := by
  have hconv : ConvexOn ℝ Set.univ fun w : E => ⟪a, w⟫ := by
    simpa using (innerₛₗ ℝ a).convexOn convex_univ
  refine integral_average_sub_le_of_condExp_iterate hconv hB hρ hT
    (fun _ => stronglyMeasurable_const) (fun _ _ => ha) (fun t _ => ?_) hu
  have hm : MeasurableSpace.comap (sgdIter (B / (ρ * √T)) (fun _ _ => a) t) inferInstance ≤
      ‹MeasurableSpace Ω› :=
    (measurable_const (a := ogdIter id (fun _ _ => a) (B / (ρ * √T)) (0 : E) t)).comap_le
  rw [condExp_const hm]
  exact Filter.Eventually.of_forall fun ω w => by
    change ⟪a, _⟫ + ⟪a, w - _⟫ ≤ ⟪a, w⟫
    rw [inner_sub_right]
    linarith

end CSLibExtTest.MachineLearning.UnprojectedSGDTests
