/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.CounterfactualDescendants
public import MathlibExt.GameTheory.ExtensiveFormGame.ImmediateCounterfactualRegret
import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic

/-!
# Decomposition of the full counterfactual regret

Fix a finite extensive-form game with finite action sets, a player $i$ with perfect recall,
behavior profiles $\sigma^1, \dots, \sigma^T$ played in $T$ rounds and a behavior strategy $\tau$
of $i$. Write $v_i(\sigma, I)$ for the reach-weighted counterfactual value of a behavior profile
$\sigma$ at an information set $I$ of $i$: the sum over the histories $h$ of $I$ of the
probability that chance and the other players lead to $h$ times the expected payoff of $i$ from
$h$ on under $\sigma$. How does the gain in counterfactual value at $I$ from playing $\tau$
throughout split into the regrets of single actions at the information sets below $I$?

* `fullCounterfactualRegret`: the full cumulative counterfactual regret
  $F_i^T(I, \tau) = \sum_{t=1}^T \bigl(v_i((\tau, \sigma^t_{-i}), I) - v_i(\sigma^t, I)\bigr)$.
* `fullCounterfactualRegret_eq_sum`: with finite nonempty action sets, finitely many information
  sets of $i$ and perfect recall of $i$,
  $F_i^T(I, \tau) = \sum_{J \in D(I)} p_\tau(I, J) \sum_{a \in A(J)} \tau(J)(a)\, C_i^T(J, a)$,
  where $D(I)$ is the set of the information sets $J$ of $i$ for which some history in $J$
  extends a history in $I$, together with $I$, $p_\tau(I, J)$ the product of the probabilities
  that $\tau$ gives to the own moves of $i$ from $I$ up to $J$, and
  $C_i^T(J, a) = \sum_{t=1}^T \bigl(v_i(\sigma^{t, J \to a}, J) - v_i(\sigma^t, J)\bigr)$ the
  cumulative counterfactual regret of the action $a$ at $J$, with $\sigma^{t, J \to a}$ the
  profile $\sigma^t$ in which $i$ plays $a$ at $J$.
* `fullCounterfactualRegret_eq_sum_of_perfectRecall`: the same identity for $T \ge 1$ in a game in
  which every player has perfect recall.

**Reading.** Along each terminal history through $I$, replacing the own moves of $\sigma^t$ by
those of $\tau$ one at a time, from the last to the first, changes the product of their
probabilities by a telescoping sum; each term is the regret of one action at one descendant,
weighted by the probability that $\tau$ leads there.

## Conventions

The rounds are indexed by `Fin T`; for $T = 0$ both sides are $0$.

## References

* R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer Computer
  Poker-Playing Agents*, PhD thesis, University of Alberta (2014).
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

open Finset
open scoped ENNReal

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w} [DecidableEq ι]
  [∀ i, DecidableEq (I i)] [∀ i h, Fintype (A i h)]

/-- **The full cumulative counterfactual regret: the sum over the rounds of the gain in
reach-weighted counterfactual value at an information set of a player from playing a behavior
strategy in place of the player's strategy of the round.** In a finite extensive-form game with
finite action sets, let $\sigma^1, \dots, \sigma^T$ be behavior profiles, $i$ a player, $\tau$ a
behavior strategy of $i$ and $I$ an information set of $i$. With $\sigma^t_{-i}$ the strategies of
the other players in round $t$ and $v_i(\sigma, I)$ the reach-weighted counterfactual value of a
profile $\sigma$ at $I$, the sum over the histories $h$ of $I$ of the probability that chance and
the other players lead to $h$ times the expected payoff of $i$ from $h$ on under $\sigma$,

$$
F_i^T(I, \tau) = \sum_{t=1}^T \bigl(v_i((\tau, \sigma^t_{-i}), I) - v_i(\sigma^t, I)\bigr),
$$

the number $0$ for $T = 0$.

Source: R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer
Computer Poker-Playing Agents*, PhD thesis, University of Alberta (2014), in substance. -/
noncomputable def fullCounterfactualRegret (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i) (h : I i) : ℝ :=
  ∑ s, (t.counterfactualValue i (Function.update (σs s) i τ) h - t.counterfactualValue i (σs s) h)

omit [∀ i, DecidableEq (I i)] [∀ i h, Fintype (A i h)] in
-- The change of a first own move, followed by the moves of `σ`.
private noncomputable def stepGap {i : ι} (τ σ : BehaviorStrategy A i) :
    List (OwnMove A i) → ℝ
  | [] => 0
  | x :: q => ((τ x.1 x.2).toReal - (σ x.1 x.2).toReal) * (ownReach σ q).toReal

omit [DecidableEq ι] [∀ i h, Fintype (A i h)] in
-- Changing a behavior strategy at an information set that no move of the list visits does not
-- change the probability of the list.
private theorem ownReach_update_of_notMem {i : ι} (σ : BehaviorStrategy A i) (J : I i)
    (p : PMF (A i J)) : ∀ q : List (OwnMove A i), J ∉ q.map Sigma.fst →
      ownReach (Function.update σ J p) q = ownReach σ q
  | [] => fun _ ↦ rfl
  | x :: q => fun hq ↦ by
    simp only [List.map_cons, List.mem_cons, not_or] at hq
    rw [ownReach_cons, ownReach_cons, ownReach_update_of_notMem σ J p q hq.2,
      Function.update_of_ne (Ne.symm hq.1)]

omit [DecidableEq ι] [∀ i, DecidableEq (I i)] [∀ i h, Fintype (A i h)] in
-- The probability of a list followed by one move.
private theorem ownReach_append_singleton {i : ι} (τ : BehaviorStrategy A i)
    (c : List (OwnMove A i)) (x : OwnMove A i) :
    (ownReach τ (c ++ [x])).toReal = (ownReach τ c).toReal * (τ x.1 x.2).toReal := by
  rw [ownReach_append, ownReach_cons, ownReach_nil, mul_one, ENNReal.toReal_mul]

omit [∀ i h, Fintype (A i h)] in
-- The probability that the strategy with a pure action at `J` chooses the own moves of a terminal
-- history from `J` on.
private theorem ownReach_update_pure {t : ExtensiveFormGame ι I A} {i : ι}
    (hr : t.PerfectRecall i) (σ : BehaviorStrategy A i) {J : I i} (a b : A i J)
    {l : t.Leaf} {q : List (OwnMove A i)} (hq : t.trace i l = t.ownPrefix i J ++ ⟨J, b⟩ :: q) :
    (ownReach (Function.update σ J (PMF.pure a))
        ((t.trace i l).drop (t.ownPrefix i J).length)).toReal =
      (PMF.pure a b).toReal * (ownReach σ q).toReal := by
  have hnd := hr.nodup_trace l
  rw [hq, List.map_append, List.nodup_append] at hnd
  have hJ : J ∉ q.map Sigma.fst := (List.nodup_cons.1 hnd.2.1).1
  rw [hq, List.drop_left, ownReach_cons, ownReach_update_of_notMem σ J _ q hJ,
    Function.update_self, ENNReal.toReal_mul]

open scoped Classical in
-- The weighted regrets of the actions at `J` in one round, along the terminal histories.
private theorem sum_mul_counterfactualValue_update_sub [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} (hr : t.PerfectRecall i)
    (σ : ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i) (J : I i) :
    ∑ a, (τ J a).toReal * (t.counterfactualValue i
        (Function.update σ i (Function.update (σ i) J (PMF.pure a))) J -
      t.counterfactualValue i σ J) =
    ∑ l, (t.otherReach i σ l).toReal * t.leafPayoff l i *
      (if t.PassesThrough i J l then
        stepGap τ (σ i) ((t.trace i l).drop (t.ownPrefix i J).length) else 0) := by
  classical
  have hother : ∀ a l, t.otherReach i (Function.update σ i (Function.update (σ i) J (PMF.pure a)))
      l = t.otherReach i σ l := fun a l ↦
    otherReach_congr i (fun j hj ↦ Function.update_of_ne hj _ _) t l
  simp only [counterfactualValue_eq_sum_trace hr, hother, Function.update_self, ← sum_sub_distrib,
    mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  split_ifs with hp
  · obtain ⟨b, q, hq⟩ := hp
    have hσ : (ownReach (σ i) ((t.trace i l).drop (t.ownPrefix i J).length)).toReal =
        (σ i J b).toReal * (ownReach (σ i) q).toReal := by
      rw [hq, List.drop_left, ownReach_cons, ENNReal.toReal_mul]
    have hsum : ∑ a, (τ J a).toReal * (PMF.pure a b).toReal = (τ J b).toReal := by
      rw [sum_eq_single b (fun a _ hab ↦ by
        rw [PMF.pure_apply_of_ne _ _ (Ne.symm hab), ENNReal.toReal_zero, mul_zero])
        (fun hb ↦ absurd (mem_univ b) hb), PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
    have hone : ∑ a, (τ J a).toReal = 1 :=
      MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one (τ J)
    have hgap : stepGap τ (σ i) ((t.trace i l).drop (t.ownPrefix i J).length) =
        ((τ J b).toReal - (σ i J b).toReal) * (ownReach (σ i) q).toReal := by
      rw [hq, List.drop_left]
      rfl
    simp only [ownReach_update_pure hr (σ i) _ b hq, hσ, hgap]
    have e : ∀ a, (τ J a).toReal * ((t.otherReach i σ l).toReal * ((PMF.pure a b).toReal *
        (ownReach (σ i) q).toReal) * t.leafPayoff l i - (t.otherReach i σ l).toReal *
          ((σ i J b).toReal * (ownReach (σ i) q).toReal) * t.leafPayoff l i) =
        (t.otherReach i σ l).toReal * (ownReach (σ i) q).toReal * t.leafPayoff l i *
            ((τ J a).toReal * (PMF.pure a b).toReal) -
          (t.otherReach i σ l).toReal * (ownReach (σ i) q).toReal * t.leafPayoff l i *
            (σ i J b).toReal * (τ J a).toReal := fun a ↦ by ring
    simp only [e, sum_sub_distrib, ← mul_sum, hsum, hone]
    ring
  · simp

omit [∀ i, DecidableEq (I i)] [∀ i h, Fintype (A i h)] in
-- Along a terminal history through `I`, the weighted gaps of the own moves after the moves `c`
-- add up to the change of the product of the probabilities of the remaining moves.
private theorem sum_ownReachBetween_mul_stepGap [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} (hr : t.PerfectRecall i) (σ τ : BehaviorStrategy A i)
    (I₀ : I i) (l : t.Leaf) :
    ∀ (s c : List (OwnMove A i)), t.trace i l = t.ownPrefix i I₀ ++ c ++ s →
      ((s.map Sigma.fst).map fun J ↦ (t.ownReachBetween i τ I₀ J).toReal *
          stepGap τ σ ((t.trace i l).drop (t.ownPrefix i J).length)).sum =
        (ownReach τ c).toReal * ((ownReach τ s).toReal - (ownReach σ s).toReal)
  | [], c, _ => by simp
  | x :: s, c, hs => by
    have hx : t.ownPrefix i x.1 = t.ownPrefix i I₀ ++ c :=
      hr.ownPrefix_eq (show t.trace i l = (t.ownPrefix i I₀ ++ c) ++ ⟨x.1, x.2⟩ :: s by
        simp [hs])
    have ih := sum_ownReachBetween_mul_stepGap hr σ τ I₀ l s (c ++ [x]) (by rw [hs]; simp)
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, ownReach_append_singleton,
      ownReachBetween, hx, List.drop_left, hs, List.drop_left]
    simp only [stepGap, ownReach_cons, ENNReal.toReal_mul]
    ring

/-- **In a finite extensive-form game with finite nonempty action sets in which a player $i$ has
finitely many information sets and perfect recall, for behavior profiles
$\sigma^1, \dots, \sigma^T$, a behavior strategy $\tau$ of $i$ and an information set $I$ of $i$,
the full cumulative counterfactual regret of $\tau$ at $I$ is the sum, over the information sets
$J$ of $i$ below $I$ or equal to it, of the probability that $\tau$ chooses the own moves of $i$
from $I$ up to $J$ times the mean under $\tau(J)$ of the cumulative counterfactual regrets of the
actions at $J$.** In symbols, let $D(I)$ be the set of the information sets $J$ of $i$ for which
some history in $J$ extends a history in $I$, together with $I$, and let $p_\tau(I, J)$ be the
product of the probabilities that $\tau$ gives to the own moves of $i$ from $I$ up to, and not
including, the move at $J$, with $p_\tau(I, I) = 1$. Let
$F_i^T(I, \tau) = \sum_{t=1}^T \bigl(v_i((\tau, \sigma^t_{-i}), I) - v_i(\sigma^t, I)\bigr)$
be the full cumulative counterfactual regret and
$C_i^T(J, a) = \sum_{t=1}^T \bigl(v_i(\sigma^{t, J \to a}, J) - v_i(\sigma^t, J)\bigr)$ the
cumulative counterfactual regret of the action $a$ at $J$, where $v_i$ is the reach-weighted
counterfactual value and $\sigma^{t, J \to a}$ the profile $\sigma^t$ in which $i$ plays $a$ at
$J$. Then

$$
F_i^T(I, \tau) = \sum_{J \in D(I)} p_\tau(I, J) \sum_{a \in A(J)} \tau(J)(a)\, C_i^T(J, a).
$$

Source: R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer
Computer Poker-Playing Agents*, PhD thesis, University of Alberta (2014), in substance. -/
theorem fullCounterfactualRegret_eq_sum [∀ i h, Nonempty (A i h)] {t : ExtensiveFormGame ι I A}
    {i : ι} [Fintype (I i)] (hr : t.PerfectRecall i) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i) (I₀ : I i) :
    t.fullCounterfactualRegret i σs τ I₀ =
      ∑ J ∈ t.descendants i I₀, (t.ownReachBetween i τ I₀ J).toReal *
        ∑ a, (τ J a).toReal * t.cumulativeCounterfactualRegret i σs J a := by
  classical
  rw [fullCounterfactualRegret]
  simp only [cumulativeCounterfactualRegret, mul_sum]
  rw [sum_congr rfl fun J _ ↦ sum_comm, sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  set σ := σs s
  have hround : ∀ J, ∑ a, (t.ownReachBetween i τ I₀ J).toReal * ((τ J a).toReal *
      (t.counterfactualValue i (Function.update σ i (Function.update (σ i) J (PMF.pure a))) J -
        t.counterfactualValue i σ J)) =
      (t.ownReachBetween i τ I₀ J).toReal * ∑ l, (t.otherReach i σ l).toReal * t.leafPayoff l i *
        (if t.PassesThrough i J l then
          stepGap τ (σ i) ((t.trace i l).drop (t.ownPrefix i J).length) else 0) := by
    intro J
    rw [← mul_sum, sum_mul_counterfactualValue_update_sub hr σ τ J]
  simp only [hround, mul_sum]
  rw [sum_comm]
  have hother : ∀ l, t.otherReach i (Function.update σ i τ) l = t.otherReach i σ l := fun l ↦
    otherReach_congr i (fun j hj ↦ Function.update_of_ne hj _ _) t l
  rw [counterfactualValue_eq_sum_trace hr, counterfactualValue_eq_sum_trace hr, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [hother, Function.update_self]
  have hfac : ∀ J ∈ t.descendants i I₀, (t.ownReachBetween i τ I₀ J).toReal *
      ((t.otherReach i σ l).toReal * t.leafPayoff l i * (if t.PassesThrough i J l then
        stepGap τ (σ i) ((t.trace i l).drop (t.ownPrefix i J).length) else 0)) =
      (t.otherReach i σ l).toReal * t.leafPayoff l i *
        (if t.PassesThrough i J l then (t.ownReachBetween i τ I₀ J).toReal *
          stepGap τ (σ i) ((t.trace i l).drop (t.ownPrefix i J).length) else 0) := by
    intro J _
    split_ifs <;> ring
  rw [sum_congr rfl hfac, ← mul_sum]
  split_ifs with hp
  · obtain ⟨a, q, hq⟩ := hp
    have hset : (t.descendants i I₀).filter (fun J ↦ t.PassesThrough i J l) =
        (((t.trace i l).drop (t.ownPrefix i I₀).length).map Sigma.fst).toFinset := by
      ext J
      rw [mem_filter, mem_descendants, List.mem_toFinset]
      exact isDescendant_and_passesThrough_iff hr ⟨a, q, hq⟩ J
    have hnd : (((t.trace i l).drop (t.ownPrefix i I₀).length).map Sigma.fst).Nodup := by
      rw [List.map_drop]
      exact (hr.nodup_trace l).sublist (List.drop_sublist _ _)
    rw [← sum_filter, hset, List.sum_toFinset _ hnd,
      sum_ownReachBetween_mul_stepGap hr (σ i) τ I₀ l _ [] (by rw [List.append_nil, hq,
        List.drop_left]), ownReach_nil,
      ENNReal.toReal_one, one_mul]
    ring
  · rw [sum_eq_zero fun J hJ ↦ ite_eq_right_iff.2 fun hJl ↦
      absurd (PassesThrough.of_isDescendant hr (mem_descendants.1 hJ) hJl) hp]
    ring

/-- **In a finite extensive-form game with finite nonempty action sets in which every player has
perfect recall, let $i$ be a player with finitely many information sets, let
$\sigma^1, \dots, \sigma^T$ be behavior profiles with $T \ge 1$, let $\tau$ be a behavior strategy
of $i$ and $I$ an information set of $i$. Let $D(I)$ be the set of the information sets $J$ of
$i$ for which some history in $J$ extends a history in $I$, together with $I$, and let
$p_\tau(I, J)$ be the product of the probabilities that $\tau$ gives to the own moves of $i$ from
$I$ up to, and not including, the move at $J$, so that $p_\tau(I, I) = 1$. Let
$F_i^T(I, \tau) = \sum_{t=1}^T \bigl(v_i((\tau, \sigma^t_{-i}), I) - v_i(\sigma^t, I)\bigr)$
be the full cumulative counterfactual regret of $\tau$ at $I$ and
$C_i^T(J, a) = \sum_{t=1}^T \bigl(v_i(\sigma^{t, J \to a}, J) - v_i(\sigma^t, J)\bigr)$ the
cumulative counterfactual regret of an action $a$ at $J$, where $\sigma^t_{-i}$ are the strategies
of the other players in round $t$, $v_i$ is the reach-weighted counterfactual value and
$\sigma^{t, J \to a}$ is the profile $\sigma^t$ in which $i$ plays $a$ at $J$. Then
$F_i^T(I, \tau) = \sum_{J \in D(I)} p_\tau(I, J) \sum_{a \in A(J)} \tau(J)(a)\, C_i^T(J, a)$.**
The assumption $T \ge 1$ is part of the problem and the proof does not use it, nor the perfect
recall of the players other than $i$.

Source: R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer
Computer Poker-Playing Agents*, PhD thesis, University of Alberta (2014), in substance. -/
theorem fullCounterfactualRegret_eq_sum_of_perfectRecall [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} (hpr : ∀ j, t.PerfectRecall j) {i : ι} [Fintype (I i)]
    {T : ℕ} (_hT : 1 ≤ T) (σs : Fin T → ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i)
    (I₀ : I i) :
    t.fullCounterfactualRegret i σs τ I₀ =
      ∑ J ∈ t.descendants i I₀, (t.ownReachBetween i τ I₀ J).toReal *
        ∑ a, (τ J a).toReal * t.cumulativeCounterfactualRegret i σs J a :=
  fullCounterfactualRegret_eq_sum (hpr i) σs τ I₀

end ExtensiveFormGame

end MathlibExt.GameTheory
