/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.BorkarMeynHypotheses
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the Borkar–Meyn hypotheses

The examples on the drift take $E = $ `EuclideanSpace ℝ (Fin d)` for a natural number $d$ and
assume nothing else; the example on the noise assumes a filtration $\mathcal F$, a measure $\mu$,
random vectors $X_n$ adapted to $\mathcal F$ and a real $C_0 \ge 0$.

* The scaled fields of $h(x) = -x$ are $h$ itself, for $r \ne 0$.
* The drift condition (A1) holds for $h = h_\infty = -\mathrm{id}$.
* The steps $a_n = 1/(n + 1)$ satisfy (TS), and the constant steps $1/2$ satisfy (BS).
* Zero noise satisfies (A2) with any adapted iterates.
-/

@[expose] public section

namespace Cslib.MachineLearning.StochasticApproximation.BorkarMeynHypothesesTests

open MeasureTheory Filter Topology Set
open Cslib.MachineLearning.StochasticApproximation.BorkarMeyn

variable {d : ℕ}

/-- The scaled fields of $h(x) = -x$ are $h$ itself. -/
example (r : ℝ) (hr : r ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    scaledField (fun y ↦ -y) r x = -x := by
  simp [scaledField, smul_neg, smul_smul, inv_mul_cancel₀ hr]

-- forward solutions of `x' = -x` decay like `exp (-t)`
private theorem forward_neg (x : ℝ → EuclideanSpace ℝ (Fin d))
    (hx : MathlibExt.Analysis.ODE.IsForwardSolution (fun y ↦ -y) x) {t : ℝ} (ht : 0 ≤ t) :
    x t = Real.exp (-t) • x 0 := by
  have hg : ∀ s, 0 ≤ s → HasDerivAt (fun s ↦ Real.exp s • x s) 0 s := fun s hs ↦
    ((Real.hasDerivAt_exp s).smul (hx s hs)).congr_deriv (by simp)
  have hc := constant_of_has_deriv_right_zero (f := fun s ↦ Real.exp s • x s) (a := 0) (b := t)
    (fun s hs ↦ (hg s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hg s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [Real.exp_zero, one_smul] at hc
  rw [← hc, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- The drift condition (A1) holds for $h = h_\infty = -\mathrm{id}$. -/
example : Drift (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) (fun y ↦ -y) := by
  refine ⟨⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_neg_neg]⟩, fun x ↦ ?_,
    fun ε hε ↦ ⟨ε, hε, fun x hx h0 t ht ↦ ?_⟩, ⟨1, one_pos, fun x hx _ ↦ ?_⟩⟩
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun r hr ↦ ?_)
    simp [scaledField, smul_neg, smul_smul, inv_mul_cancel₀ hr.ne']
  · rw [forward_neg x hx ht, sub_zero, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    rw [sub_zero] at h0
    calc Real.exp (-t) * ‖x 0‖ ≤ 1 * ‖x 0‖ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by linarith)) (norm_nonneg _)
      _ < ε := by simpa using h0
  · have h : ∀ᶠ t in atTop, x t = Real.exp (-t) • x 0 :=
      (eventually_ge_atTop 0).mono fun t ht ↦ forward_neg x hx ht
    refine Tendsto.congr' (EventuallyEq.symm h) ?_
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.smul_const (x 0))

/-- The steps $a_n = 1/(n + 1)$ satisfy (TS). -/
example : TaperingSteps fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
  refine ⟨fun n ↦ by positivity, fun n ↦ ?_, Real.tendsto_sum_range_one_div_nat_succ_atTop, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine h.congr fun n ↦ ?_
    push_cast
    field_simp

/-- The constant steps $1/2$ satisfy (BS). -/
example : BoundedSteps fun _ : ℕ ↦ (1 / 2 : ℝ) :=
  ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Zero noise satisfies (A2) with any adapted iterates. -/
example {Ω : Type*} {m0 : MeasurableSpace Ω} (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hX : ∀ n, StronglyMeasurable[ℱ n] (X n)) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) : Noise ℱ μ X (fun _ _ ↦ 0) C₀ :=
  noise_zero hX hC₀

end Cslib.MachineLearning.StochasticApproximation.BorkarMeynHypothesesTests
