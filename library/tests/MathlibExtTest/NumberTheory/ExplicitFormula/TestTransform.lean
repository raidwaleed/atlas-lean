/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExplicitFormula.TestTransform

open MathlibExt.NumberTheory.ExplicitFormula Complex MeasureTheory
open scoped ComplexConjugate

/-- The sum of the two critical-line values uses opposite real frequencies. -/
example (k : ℝ → ℂ) (t : ℝ) :
    weilZetaTest k (1 / 2 + I * t) + weilZetaTest k (1 / 2 - I * t) =
      weilTest k t + weilTest k (-t) := by
  rw [weilZetaTest_criticalLine, weilZetaTest_criticalLine_neg]

/-- The zero test gives zero at every complex argument in either coordinate. -/
example (z : ℂ) : weilTest 0 z = 0 ∧ weilZetaTest 0 z = 0 := by
  simp [weilZetaTest, weilTest]

/-- Conjugating the value at the conjugate frequency reflects the original frequency. -/
example (k : ℝ → ℂ) (z : ℂ) :
    conj (weilTest k (conj z)) = weilTest (fun u => conj (k u)) (-z) := by
  rw [conj_weilTest, starRingEnd_self_apply]

/-- Continuous compactly supported tests can be added at any zeta argument. -/
example {k g : ℝ → ℂ} (hk : Continuous k) (hc : HasCompactSupport k)
    (hg : Continuous g) (hd : HasCompactSupport g) (s : ℂ) :
    weilZetaTest (fun u => k u + g u) s = weilZetaTest k s + weilZetaTest g s :=
  weilTest_add (integrable_weilTest_integrand hk hc ((s - 1 / 2) / I))
    (integrable_weilTest_integrand hg hd _)

/-- At frequency zero the constant test one is not integrable. Its transform is zero by
convention, also at the corresponding point `s = 1/2`. -/
example : weilTest (fun _ => 1) 0 = 0 ∧ weilZetaTest (fun _ => 1) (1 / 2) = 0 := by
  have h : ¬Integrable (fun _ : ℝ => (1 : ℂ)) := by
    rw [integrable_const_iff_isFiniteMeasure one_ne_zero]
    intro hfin
    exact (measure_lt_top volume (Set.univ : Set ℝ)).ne Real.volume_univ
  simp [weilZetaTest, weilTest, integral_undef h]
