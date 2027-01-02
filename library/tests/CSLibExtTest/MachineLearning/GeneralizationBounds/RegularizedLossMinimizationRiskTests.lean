/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.RegularizedLossMinimizationRisk

/-!
# Tests for the expected risk of regularized loss minimization

For the absolute loss $\ell(w, z) = |w - z|$ on the real line, which is convex and $1$-Lipschitz in
$w$ (both proved in the file):

* with $\lambda = 1$, the expected risk of the regularized minimizer is at most the risk of the
  hypothesis $0$ plus $2/m$;
* with $\lambda = \sqrt{2/m}$, it is at most the risk of every $w \in [-1, 1]$ plus $\sqrt{8/m}$.

The examples assume a probability law $\nu$ on the real line under which $z \mapsto |z|$ is
integrable, $m \ge 1$, and a rule that returns a minimizer on every sample and whose losses
$(S, z) \mapsto |A(S) - z|$ are measurable.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.RegularizedLossMinimizationRisk

open MeasureTheory CSLibExt.MachineLearning.GeneralizationBounds

-- the absolute loss is convex in the hypothesis
private theorem convex_abs (z : ℝ) : ConvexOn ℝ Set.univ fun w : ℝ ↦ |w - z| := by
  convert (convexOn_univ_norm (E := ℝ)).translate_right (-z) using 1
  · simp
  · funext w
    simp [Real.norm_eq_abs, neg_add_eq_sub]

-- the absolute loss is `1`-Lipschitz in the hypothesis
private theorem lip_abs (z w w' : ℝ) : abs (|w - z| - |w' - z|) ≤ 1 * ‖w - w'‖ := by
  rw [one_mul, Real.norm_eq_abs]
  calc abs (|w - z| - |w' - z|) ≤ |(w - z) - (w' - z)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |w - w'| := by ring_nf

-- the absolute loss is measurable in the example
private theorem meas_abs (w : ℝ) : Measurable fun z : ℝ ↦ |w - z| := by fun_prop

/-- **Absolute-loss expected risk with unit regularization.** Let $\nu$ be a probability law on the
real line, let $m \ge 1$, and let $A$ return on every sample $S$ a minimizer of
$L_S(w)+\lVert w\rVert^2$ for the loss $|w-z|$, where $L_S$ is its empirical mean on $S$. Assume
$z \mapsto |z|$ is integrable under $\nu$ and $(S,z) \mapsto |A(S)-z|$ is measurable. Then the
expected risk under samples from $\nu^m$ is at most the risk of $0$ plus $2/m$. -/
example {m : ℕ} [NeZero m] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun z : ℝ ↦ |z|) ν) {A : (Fin m → ℝ) → ℝ}
    (hA : ∀ S, IsMinOn (fun w ↦ empiricalRisk (fun w z ↦ |w - z|) S w + 1 * ‖w‖ ^ 2)
      Set.univ (A S))
    (hmeas : Measurable fun p : (Fin m → ℝ) × ℝ ↦ |A p.1 - p.2|) :
    ∫ S, risk (fun w z : ℝ ↦ |w - z|) ν (A S) ∂(Measure.pi fun _ : Fin m ↦ ν) ≤
      risk (fun w z : ℝ ↦ |w - z|) ν 0 + 2 / m := by
  have h0 : Integrable (fun z : ℝ ↦ |0 - z|) ν := by simpa using hν
  have h := integral_risk_le_of_isMinOn_regularized ν convex_abs zero_le_one lip_abs one_pos hA
    hmeas meas_abs h0 0
  simpa using h

/-- **Tuned absolute-loss expected risk.** Let $\nu$ be a probability law on the real line, let
$m \ge 1$, and let $A$ return on every sample $S$ a minimizer of $L_S(v)+\sqrt{2/m}\lVert v\rVert^2$
for the loss $|v-z|$, where $L_S$ is its empirical mean on $S$. Assume $z \mapsto |z|$ is integrable
under $\nu$ and $(S,z) \mapsto |A(S)-z|$ is measurable. Then, for every $w \in [-1,1]$, the expected
risk under samples from $\nu^m$ is at most the risk of $w$ plus $\sqrt{8/m}$. -/
example {m : ℕ} [NeZero m] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun z : ℝ ↦ |z|) ν) {A : (Fin m → ℝ) → ℝ}
    (hA : ∀ S, IsMinOn (fun w ↦ empiricalRisk (fun w z ↦ |w - z|) S w +
      1 / 1 * √(2 / m) * ‖w‖ ^ 2) Set.univ (A S))
    (hmeas : Measurable fun p : (Fin m → ℝ) × ℝ ↦ |A p.1 - p.2|) {w : ℝ} (hw : |w| ≤ 1) :
    ∫ S, risk (fun w z : ℝ ↦ |w - z|) ν (A S) ∂(Measure.pi fun _ : Fin m ↦ ν) ≤
      risk (fun w z : ℝ ↦ |w - z|) ν w + √(8 / m) := by
  have h0 : Integrable (fun z : ℝ ↦ |0 - z|) ν := by simpa using hν
  have h := integral_risk_le_of_isMinOn_regularized_of_norm_le ν convex_abs one_pos lip_abs
    one_pos hA hmeas meas_abs h0 (w := w) (by simpa [Real.norm_eq_abs] using hw)
  simpa using h

end CSLibExtTest.MachineLearning.GeneralizationBounds.RegularizedLossMinimizationRisk
