/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radius selection for a square-root deviation bound

A localized analysis often bounds the deviation at radius $r$ by $A\sqrt r + C$ and then chooses
the radius where this bound meets the line $r/s$. Where does the largest such radius lie? For
$A > 0$, $C \ge 0$ and $s > 0$, the nonnegative solutions of $A\sqrt r + C = r/s$ have a largest
element $r_0$, given by a closed formula, and $s^2A^2/2 \le r_0 \le s^2A^2 + 2sC$.

* `CSLibExt.MachineLearning.GeneralizationBounds.isGreatest_sqrt_root`: the largest nonnegative
  solution is $r_0 = \big((sA + \sqrt{s^2A^2 + 4sC})/2\big)^2$.
* `CSLibExt.MachineLearning.GeneralizationBounds.exists_isGreatest_sqrt_root`: the equation has
  a largest nonnegative solution $r_0$, and $s^2A^2/2 \le r_0 \le s^2A^2 + 2sC$.

**Reading.** With $u = \sqrt r$ the equation becomes the quadratic $u^2 - sAu - sC = 0$, whose
larger root is $u_0 = (sA + \sqrt{s^2A^2 + 4sC})/2 \ge sA$. When $C = 0$, $r = 0$ is a second
nonnegative solution, so the largest one has to be singled out.

## References

* P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher complexities*, Ann. Statist.
  33(4) (2005), 1497–1537, <https://doi.org/10.1214/009053605000000282>.
-/

@[expose] public section

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **For real numbers $A > 0$, $C \ge 0$ and $s > 0$, the largest nonnegative solution $r$ of
$A\sqrt r + C = r/s$ is $r_0 = \big((sA + \sqrt{s^2A^2 + 4sC})/2\big)^2$.**

Source: derived here. -/
theorem isGreatest_sqrt_root {A C s : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (hs : 0 < s) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ A * √r + C = r / s}
      (((s * A + √(s ^ 2 * A ^ 2 + 4 * s * C)) / 2) ^ 2) := by
  set a := s * A with ha
  set c := s * C with hc
  have ha0 : 0 < a := mul_pos hs hA
  have hc0 : 0 ≤ c := mul_nonneg hs.le hC
  set D := √(s ^ 2 * A ^ 2 + 4 * s * C) with hD
  have hDsq : D ^ 2 = a ^ 2 + 4 * c := by
    rw [hD, Real.sq_sqrt (by positivity)]
    ring
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have haD : a ≤ D := by nlinarith
  set u := (a + D) / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hroot : u ^ 2 = a * u + c := by nlinarith
  -- `r` solves the equation exactly when `√r` solves the quadratic
  have key : ∀ r, 0 ≤ r → (A * √r + C = r / s ↔ √r ^ 2 = a * √r + c) := fun r hr ↦ by
    rw [Real.sq_sqrt hr, eq_div_iff hs.ne', ha, hc]
    constructor <;> intro h <;> linarith
  refine ⟨⟨by positivity, ?_⟩, fun r ⟨hr, hsol⟩ ↦ ?_⟩
  · rw [key _ (by positivity), Real.sqrt_sq hu0]
    exact hroot
  · have hv := (key r hr).1 hsol
    have hv0 := Real.sqrt_nonneg r
    have hvu : √r ≤ u := by
      have hprod : (√r - u) * (√r + u - a) = 0 := by linear_combination hv - hroot
      rcases mul_eq_zero.1 hprod with h | h
      · linarith
      · nlinarith
    calc r = √r ^ 2 := (Real.sq_sqrt hr).symm
      _ ≤ u ^ 2 := pow_le_pow_left₀ hv0 hvu 2

/-- **For real numbers $A > 0$, $C \ge 0$ and $s > 0$, the equation $A\sqrt r + C = r/s$ has a
largest nonnegative solution $r_0$, and $s^2A^2/2 \le r_0 \le s^2A^2 + 2sC$.**

Source: in substance, P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher
complexities*, Ann. Statist. 33(4) (2005), 1497–1537,
<https://doi.org/10.1214/009053605000000282>, Section 3.2. Derived here: the closed formula for
$r_0$. -/
theorem exists_isGreatest_sqrt_root {A C s : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (hs : 0 < s) :
    ∃ r₀, IsGreatest {r : ℝ | 0 ≤ r ∧ A * √r + C = r / s} r₀ ∧
      s ^ 2 * A ^ 2 / 2 ≤ r₀ ∧ r₀ ≤ s ^ 2 * A ^ 2 + 2 * s * C := by
  refine ⟨_, isGreatest_sqrt_root hA hC hs, ?_⟩
  set D := √(s ^ 2 * A ^ 2 + 4 * s * C) with hD
  have hDsq : D ^ 2 = s ^ 2 * A ^ 2 + 4 * s * C := Real.sq_sqrt (by positivity)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have ha0 : 0 < s * A := mul_pos hs hA
  have hc0 : 0 ≤ s * C := mul_nonneg hs.le hC
  have haD : s * A ≤ D := by nlinarith
  -- `aD ≤ a² + 2c`, from `(aD)² = a²(a² + 4c) ≤ (a² + 2c)²`
  have hmul : s * A * D ≤ s ^ 2 * A ^ 2 + 2 * (s * C) := by
    have hsq : (s * A * D) ^ 2 ≤ (s ^ 2 * A ^ 2 + 2 * (s * C)) ^ 2 := by
      rw [mul_pow, hDsq]
      nlinarith [sq_nonneg (s * C)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  constructor <;> nlinarith

end CSLibExt.MachineLearning.GeneralizationBounds
