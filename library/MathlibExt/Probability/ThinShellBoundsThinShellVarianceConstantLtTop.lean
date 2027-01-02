/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellCubeBound
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Uniform
public import MathlibExt.Probability.ThinShellBoundsUniformCubeIsotropicVariance

import MathlibExt.Probability.ThinShellBoundsKlartagLehec2025VarianceBound

/-!
# The thin-shell variance constant is finite

This file proves that the thin-shell variance constant, the supremum of the normalized radius
variances of all isotropic log-concave probability measures in all dimensions, is finite. It follows
from the uniform bound of Klartag and Lehec
(`MathlibExt.Probability.ThinShell.klartagLehec2025_variance_bound`).

## Main results

* `MathlibExt.Probability.ThinShell.thinShellVarianceConstant_lt_top`: the thin-shell variance
  constant is finite.

Source of the statement: B. Klartag and J. Lehec, "Thin-shell bounds via parallel coupling",
arXiv:2507.15495v1 (2025), Theorem 1.1 (not read; unverified).
-/

namespace MathlibExt.Probability.ThinShell

/-- **The thin-shell variance constant is finite.** The thin-shell variance constant, the
supremum in $[0, \infty]$ of the normalized radius variances
$\frac{1}{n} \int (|x|^2 - n)^2 \, d\mu(x)$ over all dimensions $n \ge 1$ and all isotropic
log-concave probability measures $\mu$ on $\mathbb{R}^n$, is finite.

Source: Klartag and Lehec, arXiv:2507.15495v1, Theorem 1.1.

It follows from `klartagLehec2025_variance_bound`. -/
public theorem thinShellVarianceConstant_lt_top :
    thinShellVarianceConstant < ⊤ := by
  obtain ⟨C, -, h⟩ := klartagLehec2025_variance_bound
  exact thinShellVarianceConstant_lt_top_of_bound h

end MathlibExt.Probability.ThinShell
