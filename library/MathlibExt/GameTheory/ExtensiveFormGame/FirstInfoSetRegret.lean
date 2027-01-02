/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.CounterfactualRegretDecomposition
public import MathlibExt.GameTheory.ExtensiveFormGame.OverallRegret
import Mathlib.Tactic

/-!
# Overall regret from the first information sets

Fix a finite extensive-form game, a player $i$ with perfect recall, behavior profiles
$\sigma^1, \dots, \sigma^T$ played in $T$ rounds and a behavior strategy $\tau$ of $i$ that
maximizes $\sum_{t=1}^T u_i(\tau, \sigma^t_{-i})$, with $u_i$ the expected terminal payoff of $i$
and $\sigma^t_{-i}$ the strategies of the other players in round $t$. The average overall regret
of $i$ is
$R_i^T = \frac{1}{T} \sup_{\tau'} \sum_{t=1}^T (u_i(\tau', \sigma^t_{-i}) - u_i(\sigma^t))$, the
supremum running over the behavior strategies $\tau'$ of $i$, and the number $0$ for $T = 0$.
How does $R_i^T$ read in terms of counterfactual regrets?

* `IsFirstInfoSet`, `firstInfoSets`: the information sets of $i$ with no earlier move of $i$ on any
  history leading to them; with finitely many information sets of $i$, as a finite set
  $\mathcal I_i^0$.
* `mul_overallRegret_eq_sum_firstInfoSets`: with finite nonempty action sets, finitely many
  information sets of $i$, perfect recall of $i$ and such a maximizing $\tau$,
  $T R_i^T = \sum_{I \in \mathcal I_i^0} F_i^T(I, \tau)$, the sum of the full cumulative
  counterfactual regrets $F_i^T(I, \tau)$ of $\tau$ at the first information sets, and
  $T R_i^T = \sum_I \pi_i^\tau(I) \sum_{a \in A(I)} \tau(I)(a)\, C_i^T(I, a)$, the sum over all
  information sets of $i$ of the cumulative counterfactual regrets $C_i^T(I, a)$ of the actions,
  weighted by $\tau$ and by the own reach $\pi_i^\tau(I)$.
* `overallRegret_eq_zero_of_isEmpty`: for finite action sets, if $i$ has no information sets, then
  $R_i^T = 0$ for every $T$.
* `mul_overallRegret_eq_sum_firstInfoSets_of_perfectRecall`: both identities for $T \ge 1$ in a
  game in which every player has perfect recall, together with the value $0$ of both sums and of
  $R_i^T$ when $i$ has no information sets.

**Reading.** Every terminal history that records a move of $i$ passes through exactly one first
information set, so the counterfactual values at the first information sets add up to the expected
payoff up to the terminal histories without moves of $i$, which no strategy of $i$ affects.

## Conventions

The rounds are indexed by `Fin T`. The own reach $\pi_i^\tau(I)$ is the product of the
probabilities that $\tau$ gives to the own prefix of $I$.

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

/-- **First information sets: in a finite extensive-form game, an information set $I$ of a player
$i$ is a first information set when no history leading to a history of $I$ contains a move of $i$:
the sequence of the own moves of $i$ on the path to every history of $I$ is empty.** An
information set with no history is a first information set.

Source: R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer
Computer Poker-Playing Agents*, PhD thesis, University of Alberta (2014), in substance. -/
def IsFirstInfoSet (t : ExtensiveFormGame ι I A) (i : ι) (h : I i) : Prop :=
  ∀ o, t.InCell ⟨i, h⟩ o → t.ownPast i o = []

open scoped Classical in
/-- **The finite set of first information sets: in a finite extensive-form game in which player
$i$ has finitely many information sets, the set $\mathcal I_i^0$ of the first information sets of
$i$: those with no move of $i$ on any history leading to them.**

Source: R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer
Computer Poker-Playing Agents*, PhD thesis, University of Alberta (2014), in substance. -/
noncomputable def firstInfoSets (t : ExtensiveFormGame ι I A) (i : ι) [Fintype (I i)] :
    Finset (I i) :=
  univ.filter (t.IsFirstInfoSet i)

/-- **In a finite extensive-form game in which a player $i$ has finitely many information sets,
an information set $I$ of $i$ lies in the finite set $\mathcal I_i^0$ of the first information
sets of $i$ exactly when no history leading to a history of $I$ contains a move of $i$.**

Source: derived here. -/
theorem mem_firstInfoSets {t : ExtensiveFormGame ι I A} {i : ι} [Fintype (I i)] {h : I i} :
    h ∈ t.firstInfoSets i ↔ t.IsFirstInfoSet i h := by
  classical
  simp [firstInfoSets]

-- A first information set has an empty own prefix.
private theorem ownPrefix_eq_nil_of_isFirstInfoSet {t : ExtensiveFormGame ι I A} {i : ι}
    {h : I i} (hf : t.IsFirstInfoSet i h) : t.ownPrefix i h = [] := by
  unfold ownPrefix
  split_ifs with hx
  · obtain ⟨l, q, a, hl⟩ := hx.choose_spec
    obtain ⟨o, ho, hp⟩ := exists_occurrence_of_occursAfter (occursAfter_of_trace_eq hl)
    rw [← hp]
    exact hf o ho
  · rfl

-- Under perfect recall, the information set of the first own move of a terminal history is a
-- first information set.
private theorem isFirstInfoSet_of_trace_eq [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} (hr : t.PerfectRecall i) {l : t.Leaf} {h : I i}
    {a : A i h} {q : List (OwnMove A i)} (hl : t.trace i l = ⟨h, a⟩ :: q) :
    t.IsFirstInfoSet i h := fun o ho ↦ by
  rw [ownPast_eq_ownPrefix hr ho]
  exact hr.ownPrefix_eq (p := []) (by simpa using hl)

-- Every history of an information set lies on the path of a terminal history through it.
private theorem exists_passesThrough [∀ i h, Nonempty (A i h)] {t : ExtensiveFormGame ι I A}
    {i : ι} (hr : t.PerfectRecall i) {h : I i} {o : t.Occurrence} (ho : t.InCell ⟨i, h⟩ o) :
    ∃ l, t.PassesThrough i h l := by
  obtain ⟨l, q, a, hl⟩ := exists_trace_eq_of_occursAfter (occursAfter_ownPast t o ho)
  exact ⟨l, a, q, by rw [hl, ownPast_eq_ownPrefix hr ho]⟩

variable [∀ i h, Fintype (A i h)]

open scoped Classical in
-- The counterfactual values at the first information sets add up to the expected payoff from the
-- terminal histories that record a move of `i`.
private theorem sum_firstInfoSets_counterfactualValue [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} [Fintype (I i)] (hr : t.PerfectRecall i)
    (σ : ∀ j, BehaviorStrategy A j) :
    ∑ h ∈ t.firstInfoSets i, t.counterfactualValue i σ h =
      ∑ l, if t.trace i l = [] then 0 else (t.reach σ l).toReal * t.leafPayoff l i := by
  simp only [counterfactualValue_eq_sum_trace hr]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  have hpt : ∀ h ∈ t.firstInfoSets i, (if t.PassesThrough i h l then
      (t.otherReach i σ l).toReal * (ownReach (σ i) ((t.trace i l).drop
        (t.ownPrefix i h).length)).toReal * t.leafPayoff l i else 0) =
      if ∃ (a : A i h) (q : List (OwnMove A i)), t.trace i l = ⟨h, a⟩ :: q then
        (t.reach σ l).toReal * t.leafPayoff l i else 0 := by
    intro h hh
    have h0 := ownPrefix_eq_nil_of_isFirstInfoSet (mem_firstInfoSets.1 hh)
    simp only [PassesThrough, h0, List.nil_append, List.length_nil, List.drop_zero,
      reach_eq_otherReach_mul_ownReach i σ t l, ENNReal.toReal_mul]
  rw [sum_congr rfl hpt]
  rcases hl : t.trace i l with _ | ⟨⟨h₀, a₀⟩, q₀⟩
  · simp
  · rw [ite_eq_right (List.cons_ne_nil _ _), sum_eq_single_of_mem h₀
      (mem_firstInfoSets.2 (isFirstInfoSet_of_trace_eq hr hl)), ite_eq_left ⟨a₀, q₀, rfl⟩]
    intro h _ hne
    rw [ite_eq_right_iff]
    rintro ⟨a, q, haq⟩
    exact absurd (congrArg Sigma.fst (List.cons.inj haq).1).symm hne

open scoped Classical in
-- With a maximizing strategy, `T` times the average overall regret is the sum of the full
-- counterfactual regrets at the first information sets.
private theorem mul_overallRegret_eq_sum_full [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} [Fintype (I i)] (hr : t.PerfectRecall i) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i)
    (hτ : ∀ τ', t.deviationGain i σs τ' ≤ t.deviationGain i σs τ) :
    T * t.overallRegret i σs = ∑ h ∈ t.firstInfoSets i, t.fullCounterfactualRegret i σs τ h := by
  have hgain : T * t.overallRegret i σs = t.deviationGain i σs τ := by
    refine le_antisymm ?_ (t.deviationGain_le_mul_overallRegret i σs τ)
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp [deviationGain]
    · rw [overallRegret, mul_div_cancel₀ _ (by positivity)]
      exact ciSup_le hτ
  rw [hgain, deviationGain]
  simp only [fullCounterfactualRegret]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_sub_distrib, sum_firstInfoSets_counterfactualValue hr,
    sum_firstInfoSets_counterfactualValue hr, ← sum_sub_distrib, expectedPayoff, expectedPayoff,
    ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [behaviorDistribution_apply, behaviorDistribution_apply]
  split_ifs with hl
  · rw [reach_eq_otherReach_mul_ownReach i _ t l, reach_eq_otherReach_mul_ownReach i _ t l, hl,
      otherReach_congr i (fun j hj ↦ Function.update_of_ne hj τ (σs s)) t l, ownReach_nil,
      ownReach_nil]
    ring
  · ring

/-- **In a finite extensive-form game with finite nonempty action sets in which a player $i$ has
finitely many information sets and perfect recall, for behavior profiles
$\sigma^1, \dots, \sigma^T$ and a behavior strategy $\tau$ of $i$ that maximizes the total
expected payoff of $i$ against the other players' strategies of the rounds, $T$ times the average
overall regret of $i$ is both the sum of the full cumulative counterfactual regrets of $\tau$ at
the first information sets of $i$ and the sum, over all information sets of $i$, of the
cumulative counterfactual regrets of the actions weighted by $\tau$ and by the probability that
$\tau$ chooses the own moves of $i$ before the information set.** In symbols, let $u_i$ be the
expected terminal payoff of $i$ and $\sigma^t_{-i}$ the strategies of the other players in round
$t$, so that $\tau$ maximizes $\sum_{t=1}^T u_i(\tau, \sigma^t_{-i})$. Let
$R_i^T = \frac{1}{T} \sup_{\tau'} \sum_{t=1}^T (u_i(\tau', \sigma^t_{-i}) - u_i(\sigma^t))$ be
the average overall regret of $i$, the number $0$ for $T = 0$; let $\mathcal I_i^0$ be the set of
the first information sets of $i$, those with no move of $i$ on any history leading to them; let
$F_i^T(I, \tau) = \sum_{t=1}^T (v_i((\tau, \sigma^t_{-i}), I) - v_i(\sigma^t, I))$ be the full
cumulative counterfactual regret of $\tau$ at $I$, with $v_i$ the reach-weighted counterfactual
value; let $\pi_i^\tau(I)$ be the product of the probabilities that $\tau$ gives to the own prefix
of $I$, and $C_i^T(I, a) = \sum_{t=1}^T (v_i(\sigma^{t, I \to a}, I) - v_i(\sigma^t, I))$ the
cumulative counterfactual regret of the action $a$ at $I$, with $\sigma^{t, I \to a}$ the profile
$\sigma^t$ in which $i$ plays $a$ at $I$. Then

$$
T R_i^T = \sum_{I \in \mathcal I_i^0} F_i^T(I, \tau)
  = \sum_{I} \pi_i^\tau(I) \sum_{a \in A(I)} \tau(I)(a)\, C_i^T(I, a),
$$

the last sum running over all information sets of $i$.

Source: R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer
Computer Poker-Playing Agents*, PhD thesis, University of Alberta (2014), in substance. -/
theorem mul_overallRegret_eq_sum_firstInfoSets [∀ i h, Nonempty (A i h)]
    [∀ i, DecidableEq (I i)] {t : ExtensiveFormGame ι I A} {i : ι} [Fintype (I i)]
    (hr : t.PerfectRecall i) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i)
    (hτ : ∀ τ',
      ∑ s, t.expectedPayoff (t.behaviorDistribution (Function.update (σs s) i τ')) i ≤
      ∑ s, t.expectedPayoff (t.behaviorDistribution (Function.update (σs s) i τ)) i) :
    T * t.overallRegret i σs = ∑ h ∈ t.firstInfoSets i, t.fullCounterfactualRegret i σs τ h ∧
      T * t.overallRegret i σs = ∑ h, (ownReach τ (t.ownPrefix i h)).toReal *
        ∑ a, (τ h a).toReal * t.cumulativeCounterfactualRegret i σs h a := by
  classical
  have hτ' : ∀ τ', t.deviationGain i σs τ' ≤ t.deviationGain i σs τ := fun τ' ↦ by
    simp only [deviationGain, sum_sub_distrib]
    linarith [hτ τ']
  have h1 := mul_overallRegret_eq_sum_full hr σs τ hτ'
  refine ⟨h1, h1.trans ?_⟩
  set X : I i → ℝ := fun J ↦ ∑ a, (τ J a).toReal * t.cumulativeCounterfactualRegret i σs J a
  simp only [fullCounterfactualRegret_eq_sum hr]
  -- the own reach from a first information set is the own reach from the root
  have hp : ∀ h ∈ t.firstInfoSets i, ∀ J,
      t.ownReachBetween i τ h J = ownReach τ (t.ownPrefix i J) := fun h hh J ↦ by
      rw [ownReachBetween, ownPrefix_eq_nil_of_isFirstInfoSet (mem_firstInfoSets.1 hh),
        List.length_nil, List.drop_zero]
  rw [sum_congr rfl fun h hh ↦ sum_congr rfl fun J _ ↦ by rw [hp h hh J]]
  -- exchange the two sums
  have hswap : ∑ h ∈ t.firstInfoSets i, ∑ J ∈ t.descendants i h,
      (ownReach τ (t.ownPrefix i J)).toReal * X J =
      ∑ J, ((t.firstInfoSets i).filter fun h ↦ J ∈ t.descendants i h).card *
        ((ownReach τ (t.ownPrefix i J)).toReal * X J) := by
    rw [sum_comm' (t' := univ) (s' := fun J ↦ (t.firstInfoSets i).filter
      fun h ↦ J ∈ t.descendants i h) (fun h J ↦ by simp)]
    exact sum_congr rfl fun J _ ↦ by rw [sum_const, nsmul_eq_mul]
  rw [hswap]
  refine sum_congr rfl fun J _ ↦ ?_
  by_cases hX : X J = 0
  · simp only [X] at hX ⊢
    simp [hX]
  -- an information set with a nonzero regret has a history
  obtain ⟨o, ho⟩ : ∃ o, t.InCell ⟨i, J⟩ o := by
    by_contra hno
    simp only [not_exists] at hno
    apply hX
    have hv : ∀ σ, t.counterfactualValue i σ J = 0 := fun σ ↦
      sum_eq_zero fun o ho' ↦ absurd (mem_cellOccurrences.1 ho') (hno o)
    simp [X, cumulativeCounterfactualRegret, hv]
  obtain ⟨l, b, q, hq⟩ := exists_passesThrough hr ho
  -- the unique first information set above `J`
  obtain ⟨h₀, hh₀, hd₀⟩ : ∃ h₀, t.IsFirstInfoSet i h₀ ∧ t.IsDescendant i h₀ J ∧
      ∀ h, t.IsFirstInfoSet i h → t.IsDescendant i h J → h = h₀ := by
    rcases hpre : t.ownPrefix i J with _ | ⟨⟨h₁, a₁⟩, X₁⟩
    · rw [hpre, List.nil_append] at hq
      refine ⟨J, isFirstInfoSet_of_trace_eq hr hq, Or.inl rfl, fun h hf hd ↦ ?_⟩
      obtain ⟨a, q', hq'⟩ := PassesThrough.of_isDescendant hr hd ⟨b, q, by rw [hq, hpre]; rfl⟩
      rw [ownPrefix_eq_nil_of_isFirstInfoSet hf, List.nil_append, hq] at hq'
      exact (congrArg Sigma.fst (List.cons.inj hq').1).symm
    · rw [hpre, List.cons_append] at hq
      have hf₁ := isFirstInfoSet_of_trace_eq hr hq
      have hpt₁ : t.PassesThrough i h₁ l :=
        ⟨a₁, _, by rw [hq, ownPrefix_eq_nil_of_isFirstInfoSet hf₁, List.nil_append]⟩
      refine ⟨h₁, hf₁, ((isDescendant_and_passesThrough_iff hr hpt₁ J).2 ?_).1,
        fun h hf hd ↦ ?_⟩
      · rw [ownPrefix_eq_nil_of_isFirstInfoSet hf₁, List.length_nil, List.drop_zero, hq]
        simp
      · obtain ⟨a, q', hq'⟩ := PassesThrough.of_isDescendant hr hd
          ⟨b, q, by rw [hq, hpre]; rfl⟩
        rw [ownPrefix_eq_nil_of_isFirstInfoSet hf, List.nil_append, hq] at hq'
        exact (congrArg Sigma.fst (List.cons.inj hq').1).symm
  have hcard : ((t.firstInfoSets i).filter fun h ↦ J ∈ t.descendants i h) = {h₀} := by
    ext h
    simp only [mem_filter, mem_firstInfoSets, mem_descendants, mem_singleton]
    exact ⟨fun ⟨hf, hd⟩ ↦ hd₀.2 h hf hd, fun he ↦ he ▸ ⟨hh₀, hd₀.1⟩⟩
  rw [hcard, card_singleton, Nat.cast_one, one_mul]

omit [∀ i h, Fintype (A i h)] in
-- When no terminal history records a move of `i`, the law of the terminal history does not depend
-- on the strategy of `i`.
private theorem behaviorDistribution_update_of_trace_eq_nil {t : ExtensiveFormGame ι I A} {i : ι}
    (htr : ∀ l, t.trace i l = []) (σ : ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i) :
    t.behaviorDistribution (Function.update σ i τ) = t.behaviorDistribution σ := by
  ext l
  rw [behaviorDistribution_apply, behaviorDistribution_apply, reach_eq_otherReach_mul_ownReach i,
    reach_eq_otherReach_mul_ownReach i, htr l, ownReach_nil, ownReach_nil,
    otherReach_congr i (fun j hj ↦ Function.update_of_ne hj τ σ)]

/-- **In a finite extensive-form game with finite action sets in which no terminal history records
a move of a player $i$, the average overall regret of $i$ over any behavior profiles
$\sigma^1, \dots, \sigma^T$ is $0$.** Here the average overall regret is
$R_i^T = \frac{1}{T} \sup_{\tau} \sum_{t=1}^T (u_i(\tau, \sigma^t_{-i}) - u_i(\sigma^t))$, the
supremum running over the behavior strategies $\tau$ of $i$, with $u_i$ the expected terminal
payoff of $i$; it is the number $0$ for $T = 0$. Without moves of $i$ the law of the terminal
history does not depend on the strategy of $i$, so no deviation changes the payoff.

Source: derived here. -/
theorem overallRegret_eq_zero_of_trace_eq_nil {t : ExtensiveFormGame ι I A} {i : ι}
    (htr : ∀ l, t.trace i l = []) {T : ℕ} (σs : Fin T → ∀ j, BehaviorStrategy A j) :
    t.overallRegret i σs = 0 := by
  have h0 : ∀ τ, t.deviationGain i σs τ = 0 := fun τ ↦ by
    refine sum_eq_zero fun s _ ↦ ?_
    rw [behaviorDistribution_update_of_trace_eq_nil htr, sub_self]
  simp [overallRegret, h0]

/-- **In a finite extensive-form game with finite nonempty action sets in which no terminal
history records a move of a player $i$, the reach-weighted counterfactual value of every behavior
profile at every information set of $i$ is $0$.** Here the reach-weighted counterfactual value
$v_i(\sigma, I)$ is the sum over the histories $h$ of $I$ of the probability that chance and the
other players lead to $h$ times the expected payoff of $i$ from $h$ on under $\sigma$; with
nonempty action sets a history of $I$ would lead to a terminal history that records a move of
$i$ there, so $I$ has no history.

Source: derived here. -/
theorem counterfactualValue_eq_zero_of_trace_eq_nil [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} (htr : ∀ l, t.trace i l = [])
    (σ : ∀ j, BehaviorStrategy A j) (h : I i) : t.counterfactualValue i σ h = 0 := by
  have hnone : ∀ o, ¬ t.InCell ⟨i, h⟩ o := fun o ho ↦ by
    obtain ⟨l, q, a, hl⟩ := exists_trace_eq_of_occursAfter (occursAfter_ownPast t o ho)
    rw [htr l] at hl
    simp at hl
  rw [counterfactualValue]
  exact sum_eq_zero fun o ho ↦ absurd (mem_cellOccurrences.1 ho) (hnone o)

open scoped Classical in
/-- **In a finite extensive-form game with finite nonempty action sets in which a player $i$ has
finitely many information sets and no terminal history records a move of $i$, for behavior
profiles $\sigma^1, \dots, \sigma^T$ and every behavior strategy $\tau$ of $i$, the sum of the
full cumulative counterfactual regrets of $\tau$ at the first information sets of $i$ and the sum
over all information sets of $i$ of the cumulative counterfactual regrets weighted by $\tau$ and
by the own reach are both $0$.** In symbols, with
$F_i^T(I, \tau) = \sum_{t=1}^T (v_i((\tau, \sigma^t_{-i}), I) - v_i(\sigma^t, I))$,
$C_i^T(I, a) = \sum_{t=1}^T (v_i(\sigma^{t, I \to a}, I) - v_i(\sigma^t, I))$ and $\pi_i^\tau(I)$
the product of the probabilities that $\tau$ gives to the own prefix of $I$,

$$
\sum_{I \in \mathcal I_i^0} F_i^T(I, \tau) = 0
  = \sum_{I} \pi_i^\tau(I) \sum_{a \in A(I)} \tau(I)(a)\, C_i^T(I, a),
$$

since every reach-weighted counterfactual value $v_i$ of $i$ is $0$.

Source: derived here. -/
theorem sum_eq_zero_of_trace_eq_nil [∀ i h, Nonempty (A i h)] [∀ i, DecidableEq (I i)]
    {t : ExtensiveFormGame ι I A} {i : ι} [Fintype (I i)] (htr : ∀ l, t.trace i l = [])
    {T : ℕ} (σs : Fin T → ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i) :
    ∑ h ∈ t.firstInfoSets i, t.fullCounterfactualRegret i σs τ h = 0 ∧
      ∑ h, (ownReach τ (t.ownPrefix i h)).toReal *
        ∑ a, (τ h a).toReal * t.cumulativeCounterfactualRegret i σs h a = 0 := by
  constructor
  · refine sum_eq_zero fun h _ ↦ ?_
    simp [fullCounterfactualRegret, counterfactualValue_eq_zero_of_trace_eq_nil htr]
  · refine sum_eq_zero fun h _ ↦ ?_
    simp [cumulativeCounterfactualRegret, counterfactualValue_eq_zero_of_trace_eq_nil htr]

omit [DecidableEq ι] in
/-- **In a finite extensive-form game with finite action sets in which a player $i$ has no
information sets, the average overall regret of $i$ over any behavior profiles
$\sigma^1, \dots, \sigma^T$ is $0$.** Here the average overall regret is
$R_i^T = \frac{1}{T} \sup_{\tau} \sum_{t=1}^T (u_i(\tau, \sigma^t_{-i}) - u_i(\sigma^t))$, the
supremum running over the behavior strategies $\tau$ of $i$, with $u_i$ the expected terminal
payoff of $i$; it is the number $0$ for $T = 0$.

Source: derived here. -/
theorem overallRegret_eq_zero_of_isEmpty [DecidableEq ι] {t : ExtensiveFormGame ι I A} {i : ι}
    [IsEmpty (I i)] {T : ℕ} (σs : Fin T → ∀ j, BehaviorStrategy A j) :
    t.overallRegret i σs = 0 :=
  overallRegret_eq_zero_of_trace_eq_nil (fun l ↦ by
    cases hl : t.trace i l with
    | nil => rfl
    | cons x _ => exact isEmptyElim x.1) σs

open scoped Classical in
/-- **In a finite extensive-form game with finite nonempty action sets in which every player has
perfect recall, let $i$ be a player with finitely many information sets, let
$\sigma^1, \dots, \sigma^T$ be behavior profiles with $T \ge 1$ and let $\tau$ be a behavior
strategy of $i$ maximizing $\sum_{t=1}^T u_i(\tau, \sigma^t_{-i})$, with $u_i$ the expected
terminal payoff of $i$ and $\sigma^t_{-i}$ the strategies of the other players in round $t$. Let
$R_i^T = \frac{1}{T} \sup_{\tau'} \sum_{t=1}^T (u_i(\tau', \sigma^t_{-i}) - u_i(\sigma^t))$ be
the average overall regret of $i$; let $\mathcal I_i^0$ be the set of the first information sets
of $i$, those with no move of $i$ on any history leading to them; let
$F_i^T(I, \tau) = \sum_{t=1}^T (v_i((\tau, \sigma^t_{-i}), I) - v_i(\sigma^t, I))$ be the full
cumulative counterfactual regret of $\tau$ at $I$, with $v_i$ the reach-weighted counterfactual
value; let $\pi_i^\tau(I)$ be the product of the probabilities that $\tau$ gives to the own moves
of $i$ before $I$, and $C_i^T(I, a) = \sum_{t=1}^T (v_i(\sigma^{t, I \to a}, I) - v_i(\sigma^t, I))$
the cumulative counterfactual regret of an action $a$ at $I$, with $\sigma^{t, I \to a}$ the
profile $\sigma^t$ in which $i$ plays $a$ at $I$. Then
$T R_i^T = \sum_{I \in \mathcal I_i^0} F_i^T(I, \tau)$ and
$T R_i^T = \sum_{I} \pi_i^\tau(I) \sum_{a \in A(I)} \tau(I)(a)\, C_i^T(I, a)$, the last sum
running over all information sets of $i$; if $i$ has no information sets, both sums and
$R_i^T$ are $0$.** The assumption $T \ge 1$ is part of the problem and the proof does not use it,
nor the perfect recall of the players other than $i$.

Source: R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer
Computer Poker-Playing Agents*, PhD thesis, University of Alberta (2014), in substance. -/
theorem mul_overallRegret_eq_sum_firstInfoSets_of_perfectRecall [∀ i h, Nonempty (A i h)]
    [∀ i, DecidableEq (I i)] {t : ExtensiveFormGame ι I A} (hpr : ∀ j, t.PerfectRecall j)
    {i : ι} [Fintype (I i)] {T : ℕ} (_hT : 1 ≤ T) (σs : Fin T → ∀ j, BehaviorStrategy A j)
    (τ : BehaviorStrategy A i)
    (hτ : ∀ τ',
      ∑ s, t.expectedPayoff (t.behaviorDistribution (Function.update (σs s) i τ')) i ≤
      ∑ s, t.expectedPayoff (t.behaviorDistribution (Function.update (σs s) i τ)) i) :
    (T * t.overallRegret i σs = ∑ h ∈ t.firstInfoSets i, t.fullCounterfactualRegret i σs τ h ∧
      T * t.overallRegret i σs = ∑ h, (ownReach τ (t.ownPrefix i h)).toReal *
        ∑ a, (τ h a).toReal * t.cumulativeCounterfactualRegret i σs h a) ∧
    (IsEmpty (I i) →
      ∑ h ∈ t.firstInfoSets i, t.fullCounterfactualRegret i σs τ h = 0 ∧
      ∑ h, (ownReach τ (t.ownPrefix i h)).toReal *
        ∑ a, (τ h a).toReal * t.cumulativeCounterfactualRegret i σs h a = 0 ∧
      t.overallRegret i σs = 0) := by
  refine ⟨mul_overallRegret_eq_sum_firstInfoSets (hpr i) σs τ hτ, fun _ ↦ ?_⟩
  have htr : ∀ l, t.trace i l = [] := fun l ↦ by
    cases hl : t.trace i l with
    | nil => rfl
    | cons x _ => exact isEmptyElim x.1
  obtain ⟨h1, h2⟩ := sum_eq_zero_of_trace_eq_nil htr σs τ
  exact ⟨h1, h2, overallRegret_eq_zero_of_trace_eq_nil htr σs⟩

end ExtensiveFormGame

end MathlibExt.GameTheory
