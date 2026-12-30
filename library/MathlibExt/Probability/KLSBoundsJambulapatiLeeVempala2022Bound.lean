/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSLowerBound
public import MathlibExt.Probability.Geometry.KLSPoincareCheeger
public import MathlibExt.Probability.Geometry.StdGaussianInverseCheeger
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.Probability.KLSBoundsKlartag2023Bound

/-!
# A polylogarithmic bound on the KLS constant

This module proves `MathlibExt.Probability.KLS.jambulapatiLeeVempala2022_bound`: the dimensional
KLS constant $\psi_n$ is at most $C (\log n)^{\alpha}$ for all large $n$, where
$\alpha = 1 + \bigl(1 + 7\sqrt{2} + \sqrt{53 - 4\sqrt{2}}\bigr)/8$. It follows from Klartag's stronger
bound $C \sqrt{\log n}$ (`MathlibExt.Probability.KLS.klartag2023_bound`), because
$\alpha \ge 1/2$. The argument of the source is not formalized here.

## Main results

* `MathlibExt.Probability.KLS.jambulapatiLeeVempala2022_bound`: the bound above.

Source of the statement: A. Jambulapati, Y. T. Lee and S. S. Vempala, "A slightly improved bound for
the KLS constant", arXiv:2208.11644v1 (2022), Theorem 22 (not read; unverified).
-/

namespace MathlibExt.Probability.KLS

/-- **Jambulapati–Lee–Vempala polylogarithmic bound on the KLS constant.** Let
$\alpha = 1 + \bigl(1 + 7\sqrt{2} + \sqrt{53 - 4\sqrt{2}}\bigr)/8$. There are a real $C > 0$ and an
integer $N \ge 3$ such that for every $n \ge N$ the dimensional KLS constant
$\psi_n \in [0, \infty]$ satisfies $\psi_n \le C (\log n)^{\alpha}$.

The exponent is kept in exact algebraic form rather than as a rounded decimal.

Source: arXiv:2208.11644v1, Theorem 22 and the preceding KLS/thin-shell comparison.

It follows from the stronger bound `klartag2023_bound`. -/
public theorem jambulapatiLeeVempala2022_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      dimensionalKlsConstant n ≤ ENNReal.ofReal
        (C * Real.rpow (Real.log n)
          (1 + (1 + 7 * Real.sqrt 2 + Real.sqrt (53 - 4 * Real.sqrt 2)) / 8))
    := by
  obtain ⟨C, hC, h⟩ := klartag2023_bound
  refine ⟨C, hC, 3, le_rfl, fun n hn ↦ (h n (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hn₃ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  rw [Real.sqrt_eq_rpow]
  refine Real.rpow_le_rpow_of_exponent_le hlog ?_
  linarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (53 - 4 * √2)]

end MathlibExt.Probability.KLS
