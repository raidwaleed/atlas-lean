/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Lean.MDP.UCRL2RegretArithmetic

/-!
# Tests for the arithmetic of the regret bound of UCRL2

The first example assumes nothing; the others assume real numbers $S$, $A$, $D$, $\delta$ and a
number $T$ of steps with the conditions they state; every other hypothesis is proved.

* With $S = A = 2$, $D = 1$, $\delta = 1/2$ and $T = 3 < SA$: $3 < \sqrt{12}$, below the bound.
* For $S \ge 2$, $A \ge 1$, $D \ge 1$, $0 < \delta < 1$ and $2 \le T$ with $SA \le T$, the terms
  of the regret sum to at most $34 DS\sqrt{AT\log(T/\delta)}$.
* For $S\ge1$, $A\ge1$, $D\ge1$, $0<\delta<1$ and $\varepsilon>0$, assume $\Delta_T\le T$ for
  every natural $T$ and $\Delta_T\le34DS\sqrt{AT\log(T/\delta)}$ for $T>1$. Then
  $\Delta_T/T\le\varepsilon$ whenever
  $T\ge4\cdot34^2D^2S^2A/\varepsilon^2\cdot\log(34DSA/(\delta\varepsilon))$.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.UCRL2RegretArithmetic

open Cslib.Algorithms.Lean.MarkovDecision.UCRL2

/-- With two states, two actions, $D = 1$, $\delta = 1/2$ and $T = 3$ steps, fewer than $SA$:
$3 < \sqrt{12}$, and $\sqrt{12}$ is below the regret bound. -/
example : ((3 : ℕ) : ℝ) < √(2 * 2 * ((3 : ℕ) : ℝ)) ∧
    √(2 * 2 * ((3 : ℕ) : ℝ)) < 34 * 1 * 2 * √(2 * ((3 : ℕ) : ℝ) *
      Real.log (((3 : ℕ) : ℝ) / (1 / 2))) :=
  lt_regretBound_of_lt (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The terms of the regret sum to at most the bound, for $S \ge 2$, $A \ge 1$, $D \ge 1$,
$0 < \delta < 1$ and $T \ge 2$ with $SA \le T$. -/
example {S A D δ : ℝ} {T : ℕ} (hS : 2 ≤ S) (hA : 1 ≤ A) (hD : 1 ≤ D) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT : 2 ≤ T) (hSA : S * A ≤ T) :
    √(2 * T * Real.log (4 * T ^ 2 / δ)) + D * √(2 * T * Real.log (4 * T ^ 2 / δ)) +
        D * (S * A * Real.logb 2 (8 * T / (S * A))) +
        (D * √(14 * S * Real.log (2 * A * T / δ)) +
            2 * √(7 / 2 * Real.log (2 * S * A * T / δ)) + 1) *
          ((√2 + 1) * √(S * A * T)) ≤
      34 * D * S * √(A * T * Real.log (T / δ)) :=
  sum_le_regretBound hS hA hD hδ0 hδ1 hT hSA

/-- For $S\ge1$, $A\ge1$, $D\ge1$, $0<\delta<1$ and $\varepsilon>0$, suppose $\Delta_T\le T$ for
all natural $T$ and $\Delta_T\le34DS\sqrt{AT\log(T/\delta)}$ for $T>1$. Then
$\Delta_T/T\le\varepsilon$ whenever
$T\ge4\cdot34^2D^2S^2A/\varepsilon^2\cdot\log(34DSA/(\delta\varepsilon))$. -/
example {S A D δ ε : ℝ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hD : 1 ≤ D) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) {Δ : ℕ → ℝ} (hΔT : ∀ T, Δ T ≤ T)
    (hΔ : ∀ T : ℕ, 1 < T → Δ T ≤ 34 * D * S * √(A * T * Real.log (T / δ))) {T : ℕ}
    (hT : 4 * 34 ^ 2 * D ^ 2 * S ^ 2 * A / ε ^ 2 * Real.log (34 * D * S * A / (δ * ε)) ≤ T) :
    Δ T / T ≤ ε :=
  div_le_of_le_regretBound hS hA hD hδ0 hδ1 hΔT hΔ hε hT

end CSLibExtTest.Algorithms.Lean.MDP.UCRL2RegretArithmetic
