/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergSpectralGapSelbergUpperBoundWanted

/-!
# Selberg's 3/16 theorem

No congruence subgroup of `SL(2, ℤ)` has an eigenvalue of the hyperbolic Laplacian in `(0, 3/16)`,
in the smooth `L²` eigenfunction model of `MathlibExt.NumberTheory.SelbergSpectralGap.IsEigenvalue`:
`MathlibExt.NumberTheory.SelbergSpectralGap.selberg_threeSixteenths_wanted`.

The theorem was first proved by A. Selberg, *On the estimation of Fourier coefficients of modular
forms*, Proceedings of Symposia in Pure Mathematics 8 (1965), 1–15. Here it is derived from the
library's bound `selbergUpperBound_wanted` (`C₆₁ ≤ 1/4`), whose proof uses Poincaré series and
Weil's bound for Kloosterman sums. This formalization makes no claim of independence or priority.
-/

open scoped MatrixGroups

namespace MathlibExt.NumberTheory.SelbergSpectralGap

/-- **Selberg's 3/16 theorem.** Let $\Gamma$ be a congruence subgroup of
$\mathrm{SL}(2, \mathbb{Z})$ and let $\lambda$ be a real eigenvalue of the hyperbolic Laplacian
$\Delta$ for $\Gamma$, that is, $\Delta f = \lambda f$ for some nonzero, twice continuously
differentiable, $\Gamma$-invariant function $f$ on the upper half plane that is square-integrable
on $\Gamma \backslash \mathbb{H}$. Then $\lambda$ does not lie in the open interval
$(0, 3/16)$: either $\lambda \le 0$ or $\lambda \ge 3/16$.

Source: Selberg, as recorded in Luo--Rudnick--Sarnak (1995): every
eigenvalue of a congruence subgroup in the model is either `0`-side
excluded or at least `3/16`; stated here as the absence of eigenvalues in
`(0, 3/16)`. -/
public theorem selberg_threeSixteenths_wanted
    (Γ : Subgroup SL(2, ℤ)) (hΓ : IsCongruenceSubgroup Γ) (lam : ℝ)
    (hlam : IsEigenvalue Γ lam) :
    ¬ (0 < lam ∧ lam < 3 / 16) := by
  rintro ⟨h0, h1⟩
  have h2 := (sqrt_le_selbergConstant hΓ hlam h0 (by linarith)).trans selbergUpperBound_wanted
  rw [Real.sqrt_le_left (by norm_num)] at h2
  linarith

end MathlibExt.NumberTheory.SelbergSpectralGap
