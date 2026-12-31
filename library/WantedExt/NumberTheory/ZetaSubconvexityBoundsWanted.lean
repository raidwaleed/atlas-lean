/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import MathlibExt.NumberTheory.ZetaSubconvexityBoundsRiemannZetaTwelfthMomentLe

namespace MetaMathlibExt

@[expose] public section

open Complex

/-- **Subconvexity bound for the Riemann zeta function.** For every $\varepsilon > 0$ there is
a constant $C$ such that for all real $\sigma$ and $t$ with $1/2 \le \sigma \le 1 + \varepsilon$
and $|t| \ge 1$,
$$|\zeta(\sigma + it)| \le C (1 + |t|)^{\max(13(1 - \sigma)/42,\, 0) + \varepsilon}.$$
The exponent comes from the exponent $13/84$ on the critical line; the truncation at $0$
follows both cited equations.

Source: Guodong Hua, *The General Divisor Problem of Cusp Form Coefficients over Arithmetic
Progressions*, INTEGERS 24 (2024), Article A3, Lemma 2.4, equation (10); Guodong Hua, *On
Higher Moments of Dirichlet Coefficients Attached to Symmetric Power L-Functions Over
Certain Sequences of Positive Integers*, INTEGERS 24 (2024), Article A28, Lemma 5,
equation (22). -/
public theorem_wanted riemannZeta_norm_le_subconvex {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ 1 + ε → 1 ≤ |t| →
      ‖riemannZeta (σ + t * I)‖ ≤ C * (1 + |t|) ^ (max (13 / 42 * (1 - σ)) 0 + ε)

end

end MetaMathlibExt
