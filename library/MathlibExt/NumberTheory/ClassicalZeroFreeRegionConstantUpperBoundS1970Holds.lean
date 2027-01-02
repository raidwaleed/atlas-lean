/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundDlVP1899Holds
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds

/-!
# The classical zero-free region constant is at most `9.64591`

The bound `C₈ ≤ 9.64591` for the classical zero-free region constant
(`classicalZeroFreeRegionConstant`) follows from the stronger bound `C₈ ≤ 8.463` of
`upperBound_F2002_holds`. Logan Luna also proved it in Lean, from the zero-free region with
constant `5.69693` of `MetaMathlibExt.kadiri_zero_free_region_refined`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

/-- The statement that `C₈ ≤ 9.64591`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_S1970 : Prop :=
  classicalZeroFreeRegionConstant ≤ 9.64591

/--
The statement that `classicalZeroFreeRegionConstant ≤ 9.64591` (`upperBound_S1970`). The constant
$C_8$ on the left is the infimum of the real numbers $R > 0$ such that $\zeta(\sigma + it) \ne 0$
whenever $|t| \ge 2$ and $\sigma > 1 - 1/(R \log |t|)$.

Record 8a of Optimization Constants in Mathematics (teorth/optimizationproblems at commit 2c1968cd,
26 September 2026) lists the bound $C_8 \le 9.64591$.

Mossinghoff and Trudgian (2015, §1 and Table 1) report that Stechkin obtained the zero-free region
$\sigma > 1 - 1/(R_0 \log |t|)$ with $R_0 = 9.65$ for $|t| > 12$, and list Rosser and Schoenfeld
(1975) with $R_0 = 9.64591$. Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract) prove
that the zeta function has no zero $\sigma + it$ with $|t| \ge 2$ and
$\sigma \ge 1 - 1/(5.558691 \log |t|)$.

Source: S. B. Stechkin, Zeros of the Riemann zeta-function, Math. Notes 8 (1970), 706–711,
https://doi.org/10.1007/BF01104369; J. B. Rosser and L. Schoenfeld, Sharper bounds for the Chebyshev
functions θ(x) and ψ(x), Math. Comp. 29 (1975), 243–269,
https://doi.org/10.1090/S0025-5718-1975-0457373-7; M. J. Mossinghoff and T. S. Trudgian, Nonnegative
trigonometric polynomials and a zero-free region for the Riemann zeta-function, J. Number Theory 157
(2015), 329–349, https://doi.org/10.1016/j.jnt.2015.05.010, §1 and Table 1 (paraphrased from
arXiv:1410.3926); M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the
Riemann zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11,
https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem upperBound_S1970_holds : upperBound_S1970 :=
  le_trans upperBound_F2002_holds (by norm_num)

end MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted
