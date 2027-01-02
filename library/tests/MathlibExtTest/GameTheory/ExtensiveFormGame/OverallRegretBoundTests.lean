/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ExtensiveFormGame.OverallRegretBound

/-!
# Tests for the bound of the overall regret by the immediate counterfactual regrets

The examples hold in a finite extensive-form game $t$ with finite nonempty action sets in which
a player $i$ has finitely many information sets and perfect recall, for behavior profiles
$\sigma^1, \dots, \sigma^T$, with $R_i^T$ the average overall regret of $i$ and
$R_{i, \mathrm{imm}}^T(I)$ the immediate counterfactual regret of $i$ at an information set $I$,
both the number $0$ for $T = 0$:

* if $R_{i, \mathrm{imm}}^T(I) \le 0$ at every information set $I$ of $i$, then $R_i^T \le 0$;
* if $R_{i, \mathrm{imm}}^T(I) \le \varepsilon$ at every information set $I$ of $i$, for some
  $\varepsilon \ge 0$, then $R_i^T \le n \varepsilon$, with $n$ the number of information sets of
  $i$;
* if no terminal history records a move of $i$, then $R_{i, \mathrm{imm}}^T(I) \le 0$ at every
  information set $I$ of $i$; this example does not assume perfect recall.
-/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.OverallRegretBound

open MathlibExt.GameTheory ExtensiveFormGame Finset

variable {ι : Type} {I : ι → Type} {A : ∀ i, I i → Type} [DecidableEq ι] [∀ i, DecidableEq (I i)]
  [∀ i h, Fintype (A i h)] [∀ i h, Nonempty (A i h)]

/-- In a finite extensive-form game $t$ with finite nonempty action sets in which a player $i$ has
finitely many information sets and perfect recall, if the immediate counterfactual regret
$R_{i, \mathrm{imm}}^T(I)$ of $i$ over behavior profiles $\sigma^1, \dots, \sigma^T$ is at most
$0$ at every information set $I$ of $i$, then so is the average overall regret $R_i^T$ of $i$. -/
example (t : ExtensiveFormGame ι I A) (i : ι) [Fintype (I i)] (hr : t.PerfectRecall i) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j)
    (h0 : ∀ h, t.immediateCounterfactualRegret i σs h ≤ 0) : t.overallRegret i σs ≤ 0 := by
  have h := overallRegret_le_sum_immediateCounterfactualRegret hr σs
  simpa [max_eq_right (h0 _)] using h

/-- In a finite extensive-form game $t$ with finite nonempty action sets in which a player $i$ has
$n$ information sets and perfect recall, if the immediate counterfactual regret
$R_{i, \mathrm{imm}}^T(I)$ of $i$ over behavior profiles $\sigma^1, \dots, \sigma^T$ is at most
$\varepsilon \ge 0$ at every information set $I$ of $i$, then the average overall regret $R_i^T$
of $i$ is at most $n \varepsilon$. -/
example (t : ExtensiveFormGame ι I A) (i : ι) [Fintype (I i)] (hr : t.PerfectRecall i) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ h, t.immediateCounterfactualRegret i σs h ≤ ε) :
    t.overallRegret i σs ≤ Fintype.card (I i) * ε := by
  refine (overallRegret_le_sum_immediateCounterfactualRegret hr σs).trans ?_
  calc ∑ h, max (t.immediateCounterfactualRegret i σs h) 0 ≤ ∑ _h : I i, ε :=
        sum_le_sum fun h _ ↦ max_le (hb h) hε
    _ = Fintype.card (I i) * ε := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- In a finite extensive-form game $t$ with finite nonempty action sets in which a player $i$ has
finitely many information sets and no terminal history records a move of $i$, the immediate
counterfactual regret $R_{i, \mathrm{imm}}^T(I)$ of $i$ over behavior profiles
$\sigma^1, \dots, \sigma^T$ is at most $0$ at every information set $I$ of $i$. -/
example (t : ExtensiveFormGame ι I A) (i : ι) [Fintype (I i)] (htr : ∀ l, t.trace i l = [])
    {T : ℕ} (σs : Fin T → ∀ j, BehaviorStrategy A j) (h : I i) :
    t.immediateCounterfactualRegret i σs h ≤ 0 := by
  have hsum := (overallRegret_eq_zero_and_sum_eq_zero_of_trace_eq_nil htr σs).2
  have hh := (sum_eq_zero_iff_of_nonneg fun h _ ↦ le_max_right
    (t.immediateCounterfactualRegret i σs h) 0).1 hsum h (mem_univ h)
  exact (le_max_left _ _).trans hh.le

end MathlibExtTest.GameTheory.ExtensiveFormGame.OverallRegretBound
