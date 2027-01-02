/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundDlVP1899Holds
import MathlibExt.NumberTheory.PrimeCounting.KadiriZeroFreeRegionRefined
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

/-- The statement that `C₈ ≤ 19`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_RS1962 : Prop :=
  classicalZeroFreeRegionConstant ≤ 19

/--
The statement that `classicalZeroFreeRegionConstant ≤ 19` (`upperBound_RS1962`). The constant
$C_8$ on the left is the infimum of the real numbers $R > 0$ such that $\zeta(\sigma + it) \ne 0$
whenever $|t| \ge 2$ and $\sigma > 1 - 1/(R \log |t|)$.

Record 8a of Optimization Constants in Mathematics (teorth/optimizationproblems at commit 2c1968cd,
26 September 2026) lists the bound $C_8 \le 19$.

Mossinghoff and Trudgian (2015, Table 1) list Rosser and Schoenfeld (1962) with $R_0 = 17.51631$ for
the classical zero-free region $\sigma > 1 - 1/(R_0 \log |t|)$. Mossinghoff, Trudgian and Yang
(2024; arXiv:2212.06867, abstract) prove that the zeta function has no zero $\sigma + it$ with
$|t| \ge 2$ and $\sigma \ge 1 - 1/(5.558691 \log |t|)$.

Source: J. B. Rosser and L. Schoenfeld, Approximate formulas for some functions of prime numbers,
Illinois J. Math. 6 (1962), 64–94, https://doi.org/10.1215/ijm/1255631807; M. J. Mossinghoff and T.
S. Trudgian, Nonnegative trigonometric polynomials and a zero-free region for the Riemann
zeta-function, J. Number Theory 157 (2015), 329–349, https://doi.org/10.1016/j.jnt.2015.05.010,
Table 1 (paraphrased from arXiv:1410.3926); M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit
zero-free regions for the Riemann zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11,
https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem upperBound_RS1962_holds : upperBound_RS1962 := by
  have h : (5.69693 : ℝ) ∈ admissibleConstants := by
    refine ⟨by norm_num, ?_⟩
    rintro s ⟨ht, hσ⟩
    exact MetaMathlibExt.kadiri_zero_free_region_refined s ht hσ.le
  have hb : BddBelow admissibleConstants := ⟨0, fun _ hR => hR.1.le⟩
  exact (csInf_le hb h).trans (by norm_num : (5.69693 : ℝ) ≤ 19)

end MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted
