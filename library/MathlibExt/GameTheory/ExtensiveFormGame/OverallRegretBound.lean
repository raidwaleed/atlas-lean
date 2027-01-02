/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.FirstInfoSetRegret
import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic

/-!
# Immediate counterfactual regrets bound the overall regret

Fix a finite extensive-form game, a player $i$ with perfect recall and behavior profiles
$\sigma^1, \dots, \sigma^T$ played in $T$ rounds. The average overall regret of $i$ is
$R_i^T = \frac{1}{T} \sup_{\tau} \sum_{t=1}^T (u_i(\tau, \sigma^t_{-i}) - u_i(\sigma^t))$, the
supremum running over the behavior strategies $\tau$ of $i$, with $u_i$ the expected terminal
payoff of $i$, and the number $0$ for $T = 0$. The immediate counterfactual regret at an
information set $I$ of $i$ is $R_{i, \mathrm{imm}}^T(I) = \frac{1}{T} \max_{a} C_i^T(I, a)$, the
maximum running over the actions at $I$ of their cumulative counterfactual regrets, also $0$ for
$T = 0$. Can $R_i^T$ be controlled by these regrets, measured separately at each information
set?

* `overallRegret_le_sum_immediateCounterfactualRegret`: with finite nonempty action sets, finitely
  many information sets of $i$ and perfect recall of $i$,
  $R_i^T \le \sum_I \max\{R_{i, \mathrm{imm}}^T(I), 0\}$, the sum running over the information sets
  of $i$; if $i$ has no information sets, both sides are $0$.
* `overallRegret_le_sum_immediateCounterfactualRegret_of_perfectRecall`: the bound for $T \ge 1$
  in a game in which every player has perfect recall, together with the value $0$ of both sides
  when no terminal history records a move of $i$.

**Reading.** The immediate counterfactual regret at an information set only involves the play at
that information set; keeping all of them small, separately, keeps the overall regret small.

## Conventions

The rounds are indexed by `Fin T`; for $T = 0$ both sides are $0$.

## References

* M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
  incomplete information*, Advances in Neural Information Processing Systems 20 (2007).
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

open Finset
open scoped ENNReal

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w}

variable [DecidableEq ι] [∀ i, DecidableEq (I i)] [∀ i h, Fintype (A i h)]

omit [DecidableEq ι] [∀ i, DecidableEq (I i)] [∀ i h, Fintype (A i h)] in
-- A weight in `[0, 1]` times a value is at most the positive part of the value.
private theorem mul_le_max_zero {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : p * m ≤ max m 0 := by
  rcases le_or_gt 0 m with hm | hm
  · exact (mul_le_of_le_one_left hm hp1).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos hp0 hm.le).trans (le_max_right _ _)

/-- **In a finite extensive-form game with finite nonempty action sets in which a player $i$ has
finitely many information sets and perfect recall, the average overall regret of $i$ over any
behavior profiles $\sigma^1, \dots, \sigma^T$ is at most the sum, over the information sets of
$i$, of the positive parts of the immediate counterfactual regrets of $i$ there.** In symbols,
let $R_i^T = \frac{1}{T} \sup_{\tau} \sum_{t=1}^T (u_i(\tau, \sigma^t_{-i}) - u_i(\sigma^t))$ be
the average overall regret of $i$, the supremum running over the behavior strategies $\tau$ of
$i$, with $u_i$ the expected terminal payoff of $i$, and let
$R_{i, \mathrm{imm}}^T(I) = \frac{1}{T} \max_{a} C_i^T(I, a)$ be the immediate counterfactual
regret at an information set $I$ of $i$, the maximum over the actions $a$ at $I$ of their
cumulative counterfactual regrets
$C_i^T(I, a) = \sum_{t=1}^T (v_i(\sigma^{t, I \to a}, I) - v_i(\sigma^t, I))$, with $v_i$ the
reach-weighted counterfactual value and $\sigma^{t, I \to a}$ the profile $\sigma^t$ in which $i$
plays $a$ at $I$; both regrets are the number $0$ for $T = 0$. Then

$$
R_i^T \le \sum_{I} \max\{R_{i, \mathrm{imm}}^T(I), 0\},
$$

the sum running over the information sets of $i$.

Source: M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
incomplete information*, Advances in Neural Information Processing Systems 20 (2007), in
substance. -/
theorem overallRegret_le_sum_immediateCounterfactualRegret [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} [Fintype (I i)] (hr : t.PerfectRecall i) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) :
    t.overallRegret i σs ≤ ∑ h, max (t.immediateCounterfactualRegret i σs h) 0 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [show t.overallRegret i σs = 0 by simp [overallRegret]]
    exact sum_nonneg fun h _ ↦ le_max_right _ _
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨s, hs, -⟩ := exists_pure_deviationGain_max hr σs
  set τ : BehaviorStrategy A i := fun h ↦ PMF.pure (s h)
  have hτ : ∀ τ', ∑ u, t.expectedPayoff (t.behaviorDistribution (Function.update (σs u) i τ')) i ≤
      ∑ u, t.expectedPayoff (t.behaviorDistribution (Function.update (σs u) i τ)) i := fun τ' ↦ by
    have := hs τ'
    simp only [deviationGain, sum_sub_distrib] at this
    linarith
  have heq := (mul_overallRegret_eq_sum_firstInfoSets hr σs τ hτ).2
  set M : I i → ℝ := fun h ↦ univ.sup' univ_nonempty fun a ↦
    t.cumulativeCounterfactualRegret i σs h a
  have hterm : ∀ h, (ownReach τ (t.ownPrefix i h)).toReal *
      ∑ a, (τ h a).toReal * t.cumulativeCounterfactualRegret i σs h a ≤ max (M h) 0 := by
    intro h
    have hp0 : 0 ≤ (ownReach τ (t.ownPrefix i h)).toReal := ENNReal.toReal_nonneg
    have hp1 : (ownReach τ (t.ownPrefix i h)).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (ownReach_le_one τ (t.ownPrefix i h))
      rwa [ENNReal.toReal_one] at this
    have hX : ∑ a, (τ h a).toReal * t.cumulativeCounterfactualRegret i σs h a ≤ M h := by
      calc ∑ a, (τ h a).toReal * t.cumulativeCounterfactualRegret i σs h a
          ≤ ∑ a, (τ h a).toReal * M h := sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (le_sup' (fun a ↦ t.cumulativeCounterfactualRegret i σs h a)
              (mem_univ a)) ENNReal.toReal_nonneg
        _ = M h := by
            rw [← sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]
    exact (mul_le_mul_of_nonneg_left hX hp0).trans (mul_le_max_zero hp0 hp1)
  have hbound : T * t.overallRegret i σs ≤ ∑ h, max (M h) 0 :=
    heq.le.trans (sum_le_sum fun h _ ↦ hterm h)
  have himm : ∀ h, max (t.immediateCounterfactualRegret i σs h) 0 = max (M h) 0 / T := by
    intro h
    have hmax := max_div_div_right hT'.le (M h) 0
    rw [zero_div] at hmax
    exact hmax
  rw [sum_congr rfl fun h _ ↦ himm h, ← sum_div, le_div_iff₀ hT', mul_comm]
  exact hbound

/-- **In a finite extensive-form game with finite nonempty action sets in which a player $i$ has
finitely many information sets and no terminal history records a move of $i$, both the average
overall regret of $i$ over any behavior profiles $\sigma^1, \dots, \sigma^T$ and the sum, over the
information sets of $i$, of the positive parts of the immediate counterfactual regrets of $i$ are
$0$.** Here the average overall regret is
$R_i^T = \frac{1}{T} \sup_{\tau} \sum_{t=1}^T (u_i(\tau, \sigma^t_{-i}) - u_i(\sigma^t))$, the
supremum running over the behavior strategies $\tau$ of $i$, with $u_i$ the expected terminal
payoff of $i$, and the immediate counterfactual regret at an information set $I$ of $i$ is
$R_{i, \mathrm{imm}}^T(I) = \frac{1}{T} \max_{a} C_i^T(I, a)$, the maximum over the actions $a$
at $I$ of their cumulative counterfactual regrets; both are the number $0$ for $T = 0$. Without
moves of $i$, no deviation of $i$ changes the payoff, and every reach-weighted counterfactual
value of $i$ is $0$.

Source: derived here. -/
theorem overallRegret_eq_zero_and_sum_eq_zero_of_trace_eq_nil [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} [Fintype (I i)] (htr : ∀ l, t.trace i l = [])
    {T : ℕ} (σs : Fin T → ∀ j, BehaviorStrategy A j) :
    t.overallRegret i σs = 0 ∧ ∑ h, max (t.immediateCounterfactualRegret i σs h) 0 = 0 := by
  refine ⟨overallRegret_eq_zero_of_trace_eq_nil htr σs, sum_eq_zero fun h _ ↦ ?_⟩
  simp [immediateCounterfactualRegret, cumulativeCounterfactualRegret,
    counterfactualValue_eq_zero_of_trace_eq_nil htr]

/-- **In a finite extensive-form game with finite nonempty action sets in which a player $i$ has no
information sets, both the average overall regret of $i$ over any behavior profiles
$\sigma^1, \dots, \sigma^T$ and the sum of the positive parts of the immediate counterfactual
regrets of $i$ are $0$.** A player without information sets has no move, so no terminal history
records one; here the average overall regret and the immediate counterfactual regrets are those
of the theorem for games without moves of $i$, both the number $0$ for $T = 0$.

Source: derived here. -/
theorem overallRegret_eq_zero_and_sum_eq_zero_of_isEmpty [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} [Fintype (I i)] [IsEmpty (I i)] {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) :
    t.overallRegret i σs = 0 ∧ ∑ h, max (t.immediateCounterfactualRegret i σs h) 0 = 0 :=
  overallRegret_eq_zero_and_sum_eq_zero_of_trace_eq_nil (fun l ↦ by
    cases hl : t.trace i l with
    | nil => rfl
    | cons x _ => exact isEmptyElim x.1) σs

/-- **In a finite extensive-form game with finite nonempty action sets in which every player has
perfect recall, let $i$ be a player with finitely many information sets and
$\sigma^1, \dots, \sigma^T$ behavior profiles with $T \ge 1$. Let
$R_i^T = \frac{1}{T} \sup_{\tau} \sum_{t=1}^T (u_i(\tau, \sigma^t_{-i}) - u_i(\sigma^t))$ be the
average overall regret of $i$, the supremum running over the behavior strategies $\tau$ of $i$,
with $u_i$ the expected terminal payoff of $i$ and $\sigma^t_{-i}$ the strategies of the other
players in round $t$, and let $R_{i, \mathrm{imm}}^T(I) = \frac{1}{T} \max_{a} C_i^T(I, a)$ be the
immediate counterfactual regret at an information set $I$ of $i$, the maximum over the actions $a$
at $I$ of their cumulative counterfactual regrets
$C_i^T(I, a) = \sum_{t=1}^T (v_i(\sigma^{t, I \to a}, I) - v_i(\sigma^t, I))$, with $v_i$ the
reach-weighted counterfactual value and $\sigma^{t, I \to a}$ the profile $\sigma^t$ in which $i$
plays $a$ at $I$. Then $R_i^T \le \sum_{I} \max\{R_{i, \mathrm{imm}}^T(I), 0\}$, the sum running
over the information sets of $i$; if $i$ has no decision to make, that is, if no terminal history
records a move of $i$, both sides are $0$.** The assumption $T \ge 1$ is part of the problem and
the proof does not use it, nor the perfect recall of the players other than $i$.

Source: M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
incomplete information*, Advances in Neural Information Processing Systems 20 (2007), in
substance. -/
theorem overallRegret_le_sum_immediateCounterfactualRegret_of_perfectRecall
    [∀ i h, Nonempty (A i h)] {t : ExtensiveFormGame ι I A} (hpr : ∀ j, t.PerfectRecall j)
    {i : ι} [Fintype (I i)] {T : ℕ} (_hT : 1 ≤ T) (σs : Fin T → ∀ j, BehaviorStrategy A j) :
    t.overallRegret i σs ≤ ∑ h, max (t.immediateCounterfactualRegret i σs h) 0 ∧
      ((∀ l, t.trace i l = []) →
        t.overallRegret i σs = 0 ∧ ∑ h, max (t.immediateCounterfactualRegret i σs h) 0 = 0) :=
  ⟨overallRegret_le_sum_immediateCounterfactualRegret (hpr i) σs,
    fun htr ↦ overallRegret_eq_zero_and_sum_eq_zero_of_trace_eq_nil htr σs⟩

end ExtensiveFormGame

end MathlibExt.GameTheory
