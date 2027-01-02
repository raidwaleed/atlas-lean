/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.CounterfactualReach
import Mathlib.Tactic

/-!
# Descendant information sets and the counterfactual value along terminal histories

Fix a finite extensive-form game, a player $i$ and an information set $I$ of $i$. Which
information sets of $i$ lie below $I$, with which own moves of $i$ in between, and how does the
reach-weighted counterfactual value $v_i(\sigma, I)$ of a behavior profile $\sigma$, the sum
over the histories $h$ of $I$ of the probability that chance and the other players lead to $h$
times the expected payoff of $i$ from $h$ on under $\sigma$, read along the terminal histories
through $I$? The own moves of $i$ on a path are the pairs of an information set of $i$ and the
action taken there, in the order of the path; the own prefix of $I$ is the sequence of own moves
recorded before $I$, the same for every history of $I$ when $i$ has perfect recall.

* `IsDescendant`, `descendants`: the information sets $J$ of $i$ for which some history in $J$
  extends a history in $I$, together with $I$ itself; with finitely many information sets of $i$,
  as a finite set $D(I)$.
* `ownReachBetween`, `ownReachBetween_self`, `ownReachBetween_eq_ownReach_ownPast`: the product
  $p_\tau(I, J)$ of the probabilities that a behavior strategy $\tau$ of $i$ gives to the own moves
  from $I$ up to $J$; it is $1$ for $J = I$, and, under perfect recall with nonempty action sets,
  it is the product of the probabilities of the own moves on the path from any history of $I$ to
  any history of $J$ that extends it.
* `PassesThrough`, `PassesThrough.of_isDescendant`, `isDescendant_and_passesThrough_iff`: a
  terminal history passes through $J$ when its own trace is the own prefix of $J$ followed by a
  move at $J$; under perfect recall with nonempty action sets, a terminal history through a
  descendant $J$ of $I$ passes through $I$, and the descendants of $I$ through which a terminal
  history through $I$ passes are the information sets of its own moves from $I$ on.
* `counterfactualValue_eq_sum_trace`: under perfect recall with finite nonempty action sets, the
  reach-weighted counterfactual value $v_i(\sigma, J)$ is the sum, over the terminal histories $z$
  whose own trace passes through $J$, of the factor of chance and the other players on $z$, times
  the probability that $\sigma_i$ chooses the own moves of $z$ from $J$ on, times the payoff of $i$
  at $z$.

**Reading.** Under perfect recall every terminal history passes through an information set at most
once and after the same own moves, so the counterfactual value only sees the strategy of $i$ from
$J$ on.

## Conventions

The own moves from $I$ up to $J$ are read off the own pasts: they are the own past of $J$ with the
own past of $I$ removed from its front. For $J$ not a descendant of $I$ the same formula still gives
a number, which the theorems here do not use.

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

/-! ### Histories and own traces -/

-- A history of an information set on the path of a terminal history marks a position of the
-- own trace, after the own past of the history.
private theorem exists_trace_eq_of_isBelow {i : ι} {J : I i} :
    ∀ (t : ExtensiveFormGame ι I A) (o : t.Occurrence) (l : t.Leaf),
      t.InCell ⟨i, J⟩ o → t.IsBelow o (t.leafOccurrence l) →
        ∃ (a : A i J) (q : List (OwnMove A i)), t.trace i l = t.ownPast i o ++ ⟨J, a⟩ :: q
  | .terminal _, _, _, ho, _ => by simp [InCell, subtreeAt, rootLabel] at ho
  | .chance _ _, none, _, ho, _ => by simp [InCell, subtreeAt, rootLabel] at ho
  | .chance law next, some ⟨a, r⟩, ⟨b, l⟩, ho, hb => by
    obtain rfl := eq_of_isBelow_chance_some_some hb
    exact exists_trace_eq_of_isBelow (next a) r l ho (isBelow_chance_some_some_iff.1 hb)
  | .decision j h next, none, ⟨b, l⟩, ho, _ => by
    simp only [InCell, subtreeAt, rootLabel, Option.some.injEq, Sigma.mk.injEq] at ho
    obtain ⟨rfl, hh⟩ := ho
    obtain rfl := eq_of_heq hh
    exact ⟨b, (next b).trace j l, by simp [trace, ownPast, ownMove_self]⟩
  | .decision j h next, some ⟨a, r⟩, ⟨b, l⟩, ho, hb => by
    obtain rfl := eq_of_isBelow_decision_some_some hb
    obtain ⟨c, q, hq⟩ :=
      exists_trace_eq_of_isBelow (next a) r l ho (isBelow_decision_some_some_iff.1 hb)
    exact ⟨c, q, by simp [trace, ownPast, hq]⟩

-- Conversely, every position of the own trace of a terminal history is a history of its
-- information set on the path, with the trace prefix as own past.
private theorem exists_isBelow_of_trace_eq {i : ι} {J : I i} :
    ∀ (t : ExtensiveFormGame ι I A) (l : t.Leaf) (p : List (OwnMove A i)) (a : A i J)
      (q : List (OwnMove A i)), t.trace i l = p ++ ⟨J, a⟩ :: q →
        ∃ o, t.InCell ⟨i, J⟩ o ∧ t.IsBelow o (t.leafOccurrence l) ∧ t.ownPast i o = p
  | .terminal _, _, p, a, q, hl => by simp [trace] at hl
  | .chance law next, ⟨b, l⟩, p, a, q, hl => by
    obtain ⟨o, ho, hb, hp⟩ := exists_isBelow_of_trace_eq (next b) l p a q hl
    exact ⟨some ⟨b, o⟩, ho, isBelow_chance_some_some_iff.2 hb, hp⟩
  | .decision j h next, ⟨b, l⟩, p, a, q, hl => by
    by_cases hj : j = i
    · subst hj
      rw [trace_decision, ownMove_self] at hl
      rcases p with _ | ⟨x, p⟩
      · simp only [List.nil_append, List.singleton_append, List.cons.injEq, Sigma.mk.injEq]
          at hl
        obtain ⟨⟨rfl, -⟩, -⟩ := hl
        exact ⟨none, rfl, (decision j h next).isBelow_root _, rfl⟩
      · simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, hl⟩ := hl
        obtain ⟨o, ho, hb, hp⟩ := exists_isBelow_of_trace_eq (next b) l p a q hl
        exact ⟨some ⟨b, o⟩, ho, isBelow_decision_some_some_iff.2 hb,
          by simp [ownPast, ownMove_self, hp]⟩
    · rw [trace_decision, ownMove_of_ne hj, List.nil_append] at hl
      obtain ⟨o, ho, hb, hp⟩ := exists_isBelow_of_trace_eq (next b) l p a q hl
      exact ⟨some ⟨b, o⟩, ho, isBelow_decision_some_some_iff.2 hb,
        by simp [ownPast, ownMove_of_ne hj, hp]⟩

-- The factor of chance and the others up to a history, times the probability of the moves from
-- it to a terminal history below it, is the factor of chance and the others on the terminal
-- history times the probability of the own moves after the own past of the history.
private theorem occurrenceOtherReach_mul_pathReach (i : ι) (σ : ∀ j, BehaviorStrategy A j) :
    ∀ (t : ExtensiveFormGame ι I A) (o : t.Occurrence) (l : t.Leaf),
      t.IsBelow o (t.leafOccurrence l) →
        t.occurrenceOtherReach i σ o * t.pathReach σ o l =
          t.otherReach i σ l * ownReach (σ i) ((t.trace i l).drop (t.ownPast i o).length)
  | .terminal _, _, _, _ => by simp [occurrenceOtherReach, pathReach, otherReach, trace]
  | .chance law next, none, l, _ => by
    simp only [occurrenceOtherReach, pathReach, ownPast, List.length_nil, List.drop_zero,
      one_mul]
    exact reach_eq_otherReach_mul_ownReach i σ _ l
  | .chance law next, some ⟨a, r⟩, ⟨b, l⟩, hb => by
    obtain rfl := eq_of_isBelow_chance_some_some hb
    have hpath : (ExtensiveFormGame.chance law next).pathReach σ (some ⟨a, r⟩) ⟨a, l⟩ =
        (next a).pathReach σ r l := by
      simp [pathReach]
    rw [hpath]
    simp only [occurrenceOtherReach, otherReach, trace_chance, ownPast]
    rw [mul_assoc, occurrenceOtherReach_mul_pathReach i σ (next a) r l
      (isBelow_chance_some_some_iff.1 hb), mul_assoc]
  | .decision j h next, none, l, _ => by
    simp only [occurrenceOtherReach, pathReach, ownPast, List.length_nil, List.drop_zero,
      one_mul]
    exact reach_eq_otherReach_mul_ownReach i σ _ l
  | .decision j h next, some ⟨a, r⟩, ⟨b, l⟩, hb => by
    obtain rfl := eq_of_isBelow_decision_some_some hb
    have hpath : (ExtensiveFormGame.decision j h next).pathReach σ (some ⟨a, r⟩) ⟨a, l⟩ =
        (next a).pathReach σ r l := by
      simp [pathReach]
    rw [hpath]
    simp only [occurrenceOtherReach, otherReach, trace_decision, ownPast, List.length_append,
      List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
      Nat.add_sub_cancel_left]
    rw [mul_assoc, occurrenceOtherReach_mul_pathReach i σ (next a) r l
      (isBelow_decision_some_some_iff.1 hb), mul_assoc]

/-! ### Descendants and own moves in between -/

/-- **Descendant information sets: in a finite extensive-form game, for a player $i$ and
information sets $I$ and $J$ of $i$, the information set $J$ is a descendant of $I$ when $J = I$
or some history in $J$ extends a history in $I$.**

Source: R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer
Computer Poker-Playing Agents*, PhD thesis, University of Alberta (2014), in substance. -/
def IsDescendant (t : ExtensiveFormGame ι I A) (i : ι) (I₀ J : I i) : Prop :=
  J = I₀ ∨ ∃ o o', t.InCell ⟨i, I₀⟩ o ∧ t.InCell ⟨i, J⟩ o' ∧ t.IsBelow o o'

open scoped Classical in
/-- **The finite set of descendants: in a finite extensive-form game in which player $i$ has
finitely many information sets, the set $D(I)$ of the descendants of an information set $I$ of $i$:
the information sets $J$ of $i$ for which some history in $J$ extends a history in $I$, together
with $I$.**

Source: R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer
Computer Poker-Playing Agents*, PhD thesis, University of Alberta (2014), in substance. -/
noncomputable def descendants (t : ExtensiveFormGame ι I A) (i : ι) [Fintype (I i)] (I₀ : I i) :
    Finset (I i) :=
  univ.filter (t.IsDescendant i I₀)

omit [DecidableEq ι] in
/-- **In a finite extensive-form game in which a player $i$ has finitely many information sets,
an information set $J$ of $i$ lies in the finite set $D(I)$ of the descendants of an information
set $I$ of $i$ exactly when $J = I$ or some history in $J$ extends a history in $I$.**

Source: derived here. -/
theorem mem_descendants {t : ExtensiveFormGame ι I A} {i : ι} [Fintype (I i)] {I₀ J : I i} :
    J ∈ t.descendants i I₀ ↔ t.IsDescendant i I₀ J := by
  classical
  simp [descendants]

/-- **Own reach between two information sets: in a finite extensive-form game, for a player $i$,
a behavior strategy $\tau$ of $i$ and information sets $I$ and $J$ of $i$, the own reach
$p_\tau(I, J)$ is the product of the probabilities that $\tau$ gives to the own moves of $i$ from
$I$ up to, and not including, the move at $J$: the own prefix of $J$ with as many moves removed
from its front as the own prefix of $I$ has.** It is $1$ for $J = I$; for $J$ not a descendant
of $I$ it is the number given by the same formula.

Source: R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer
Computer Poker-Playing Agents*, PhD thesis, University of Alberta (2014), in substance. -/
noncomputable def ownReachBetween (t : ExtensiveFormGame ι I A) (i : ι)
    (τ : BehaviorStrategy A i) (I₀ J : I i) : ℝ≥0∞ :=
  ownReach τ ((t.ownPrefix i J).drop (t.ownPrefix i I₀).length)

/-- **In a finite extensive-form game, for a player $i$, a behavior strategy $\tau$ of $i$ and an
information set $I$ of $i$, the own reach $p_\tau(I, I)$ from $I$ to itself, the product of the
probabilities that $\tau$ gives to the own moves of $i$ from $I$ up to $I$, is $1$.**

Source: derived here. -/
theorem ownReachBetween_self (t : ExtensiveFormGame ι I A) (i : ι) (τ : BehaviorStrategy A i)
    (I₀ : I i) : t.ownReachBetween i τ I₀ I₀ = 1 := by
  simp [ownReachBetween]

/-- **In a finite extensive-form game with nonempty action sets in which a player $i$ has perfect
recall, for a behavior strategy $\tau$ of $i$, information sets $I$ and $J$ of $i$, a history $h$
in $I$ and a history $h'$ in $J$ that extends $h$, the own reach $p_\tau(I, J)$ is the product
of the probabilities that $\tau$ gives to the own moves of $i$ on the path from $h$ to $h'$.**

Source: derived here. -/
theorem ownReachBetween_eq_ownReach_ownPast [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} (hr : t.PerfectRecall i) (τ : BehaviorStrategy A i)
    {I₀ J : I i} {o : t.Occurrence} (ho : t.InCell ⟨i, I₀⟩ o) (s : (t.subtreeAt o).Occurrence)
    (hs : t.InCell ⟨i, J⟩ (t.graft o s)) :
    t.ownReachBetween i τ I₀ J = ownReach τ ((t.subtreeAt o).ownPast i s) := by
  rw [ownReachBetween, ← ownPast_eq_ownPrefix hr ho, ← ownPast_eq_ownPrefix hr hs,
    ownPast_graft, List.drop_left]

/-- **A terminal history passes through an information set: in a finite extensive-form game, for
a player $i$, an information set $J$ of $i$ and a terminal history $z$, the history $z$ passes
through $J$ when its own trace, the sequence of the own moves of $i$ along $z$, is the own prefix
of $J$ followed by a move at $J$ and further own moves.**

Source: introduced here as notation. -/
def PassesThrough (t : ExtensiveFormGame ι I A) (i : ι) (J : I i) (l : t.Leaf) : Prop :=
  ∃ (a : A i J) (q : List (OwnMove A i)), t.trace i l = t.ownPrefix i J ++ ⟨J, a⟩ :: q

/-- **In a finite extensive-form game with nonempty action sets in which a player $i$ has perfect
recall, a terminal history that passes through a descendant $J$ of an information set $I$ of $i$
passes through $I$.** A terminal history passes through an information set of $i$ when the own
moves of $i$ along it are the own prefix of that information set, a move there and further own
moves.

Source: derived here. -/
theorem PassesThrough.of_isDescendant [∀ i h, Nonempty (A i h)] {t : ExtensiveFormGame ι I A}
    {i : ι} (hr : t.PerfectRecall i) {I₀ J : I i} (hd : t.IsDescendant i I₀ J) {l : t.Leaf}
    (hJ : t.PassesThrough i J l) : t.PassesThrough i I₀ l := by
  rcases hd with rfl | ⟨o, o', ho, ho', s, rfl⟩
  · exact hJ
  obtain ⟨b, q, hq⟩ := hJ
  by_cases hs : s = (t.subtreeAt o).root
  · subst hs
    rw [graft_root] at ho'
    have h' : (⟨i, I₀⟩ : Σ i, I i) = ⟨i, J⟩ := Option.some.inj (ho.symm.trans ho')
    obtain rfl := eq_of_heq (Sigma.mk.inj h').2
    exact ⟨b, q, hq⟩
  obtain ⟨a, X, hX⟩ := exists_ownPast_eq_cons (t.subtreeAt o) s ho hs
  refine ⟨a, X ++ ⟨J, b⟩ :: q, ?_⟩
  rw [hq, ← ownPast_eq_ownPrefix hr ho', ownPast_graft, hX, ownPast_eq_ownPrefix hr ho]
  simp

/-- **In a finite extensive-form game with nonempty action sets in which a player $i$ has perfect
recall, for an information set $I$ of $i$ and a terminal history $z$ that passes through $I$, an
information set $J$ of $i$ is a descendant of $I$ through which $z$ passes exactly when $J$ is the
information set of one of the own moves of $i$ along $z$ from the move at $I$ on.** A terminal
history passes through an information set of $i$ when the own moves of $i$ along it are the own
prefix of that information set, a move there and further own moves.

Source: derived here. -/
theorem isDescendant_and_passesThrough_iff [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} (hr : t.PerfectRecall i) {I₀ : I i} {l : t.Leaf}
    (hI : t.PassesThrough i I₀ l) (J : I i) :
    t.IsDescendant i I₀ J ∧ t.PassesThrough i J l ↔
      J ∈ ((t.trace i l).drop (t.ownPrefix i I₀).length).map Sigma.fst := by
  obtain ⟨a, q, hq⟩ := hI
  have hdrop : (t.trace i l).drop (t.ownPrefix i I₀).length = ⟨I₀, a⟩ :: q := by
    rw [hq, List.drop_left]
  rw [hdrop]
  constructor
  · rintro ⟨hd, b, q', hq'⟩
    rcases hd with rfl | ⟨o, o', ho, ho', s, rfl⟩
    · simp
    by_cases hs : s = (t.subtreeAt o).root
    · subst hs
      rw [graft_root] at ho'
      have h' : (⟨i, I₀⟩ : Σ i, I i) = ⟨i, J⟩ := Option.some.inj (ho.symm.trans ho')
      obtain rfl := eq_of_heq (Sigma.mk.inj h').2
      simp
    obtain ⟨c, X, hX⟩ := exists_ownPast_eq_cons (t.subtreeAt o) s ho hs
    rw [← ownPast_eq_ownPrefix hr ho', ownPast_graft, hX, ownPast_eq_ownPrefix hr ho, hq]
      at hq'
    rw [List.append_assoc] at hq'
    have h2 := List.append_cancel_left hq'
    rw [h2]
    simp
  · intro hJ
    obtain ⟨⟨J', b⟩, hmem, rfl⟩ := List.mem_map.1 hJ
    obtain ⟨s₁, s₂, hs⟩ := List.mem_iff_append.1 hmem
    have htr : t.trace i l = (t.ownPrefix i I₀ ++ s₁) ++ ⟨J', b⟩ :: s₂ := by
      rw [hq, hs, List.append_assoc]
    have hpre : t.ownPrefix i J' = t.ownPrefix i I₀ ++ s₁ := hr.ownPrefix_eq htr
    refine ⟨?_, b, s₂, by rw [htr, hpre]⟩
    rcases s₁ with _ | ⟨x, s₁⟩
    · simp only [List.nil_append, List.cons.injEq, Sigma.mk.injEq] at hs
      obtain ⟨⟨rfl, -⟩, -⟩ := hs
      exact Or.inl rfl
    right
    obtain ⟨o, ho, hb, hp⟩ := exists_isBelow_of_trace_eq t l _ a q hq
    obtain ⟨o', ho', hb', hp'⟩ := exists_isBelow_of_trace_eq t l _ b s₂ htr
    rcases isBelow_total_of_common_extension hb hb' with h' | ⟨s, rfl⟩
    · exact ⟨o, o', ho, ho', h'⟩
    · have := congrArg List.length (ownPast_graft i t o' s)
      rw [hp, hp'] at this
      simp only [List.length_append, List.length_cons] at this
      omega

/-! ### The counterfactual value along terminal histories -/

variable [∀ i h, Fintype (A i h)]

open scoped Classical in
/-- **In a finite extensive-form game with finite nonempty action sets in which a player $i$ has
perfect recall, for a behavior profile $\sigma$ and an information set $J$ of $i$, the
reach-weighted counterfactual value $v_i(\sigma, J)$ is the sum, over the terminal histories $z$
that pass through $J$, of the probability $\pi_{-i}^\sigma(z)$ of the moves of chance and of the
other players along $z$, times the probability $\pi_i^{\sigma}(z \mid J)$ that $\sigma_i$ chooses
the own moves of $i$ along $z$ from the move at $J$ on, times the payoff $u_i(z)$ of $i$ at $z$.**

$$
v_i(\sigma, J) = \sum_{z \text{ through } J}
  \pi_{-i}^\sigma(z)\, \pi_i^{\sigma}(z \mid J)\, u_i(z) .
$$

Here $v_i(\sigma, J)$ is the sum over the histories $h$ of $J$ of the probability that chance and
the other players lead to $h$ times the expected payoff of $i$ from $h$ on under $\sigma$, and a
terminal history passes through $J$ when the own moves of $i$ along it are the own prefix of $J$,
a move at $J$ and further own moves.

Source: R. Gibson, *Regret Minimization in Games and the Development of Champion Multiplayer
Computer Poker-Playing Agents*, PhD thesis, University of Alberta (2014), in substance; the proof
is derived here. -/
theorem counterfactualValue_eq_sum_trace [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {i : ι} (hr : t.PerfectRecall i) (σ : ∀ j, BehaviorStrategy A j)
    (J : I i) :
    t.counterfactualValue i σ J =
      ∑ l, if t.PassesThrough i J l then
        (t.otherReach i σ l).toReal *
          (ownReach (σ i) ((t.trace i l).drop (t.ownPrefix i J).length)).toReal *
            t.leafPayoff l i
      else 0 := by
  have hpt : ∀ o l, t.InCell ⟨i, J⟩ o →
      (t.occurrenceOtherReach i σ o).toReal * (t.pathReach σ o l).toReal =
        if t.IsBelow o (t.leafOccurrence l) then
          (t.otherReach i σ l).toReal *
            (ownReach (σ i) ((t.trace i l).drop (t.ownPrefix i J).length)).toReal
        else 0 := by
    intro o l ho
    split_ifs with hb
    · rw [← ENNReal.toReal_mul, occurrenceOtherReach_mul_pathReach i σ t o l hb,
        ownPast_eq_ownPrefix hr ho, ENNReal.toReal_mul]
    · rw [(pathReach_spec σ t o l).1 hb, ENNReal.toReal_zero, mul_zero]
  rw [counterfactualValue]
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  have hterm : ∀ o ∈ t.cellOccurrences ⟨i, J⟩,
      (t.occurrenceOtherReach i σ o).toReal * (t.pathReach σ o l).toReal * t.leafPayoff l i =
        if t.IsBelow o (t.leafOccurrence l) then
          (t.otherReach i σ l).toReal *
            (ownReach (σ i) ((t.trace i l).drop (t.ownPrefix i J).length)).toReal *
              t.leafPayoff l i
        else 0 := by
    intro o ho
    rw [hpt o l (mem_cellOccurrences.1 ho)]
    split_ifs <;> simp
  rw [sum_congr rfl hterm]
  split_ifs with hp
  · obtain ⟨a, q, hq⟩ := hp
    obtain ⟨o₀, ho₀, hb₀, -⟩ := exists_isBelow_of_trace_eq t l _ a q hq
    rw [sum_eq_single_of_mem o₀ (mem_cellOccurrences.2 ho₀), ite_eq_left_iff.2
      (fun hb ↦ absurd hb₀ hb)]
    intro o ho hne
    rw [ite_eq_right_iff]
    intro hb
    refine absurd ?_ hne
    rcases isBelow_total_of_common_extension hb hb₀ with h' | h'
    · exact (noAbsentmindedness_of_perfectRecall hr J o o₀ (mem_cellOccurrences.1 ho) ho₀ h')
    · exact (noAbsentmindedness_of_perfectRecall hr J o₀ o ho₀ (mem_cellOccurrences.1 ho)
        h').symm
  · refine sum_eq_zero fun o ho ↦ ?_
    rw [ite_eq_right_iff]
    intro hb
    refine absurd ?_ hp
    obtain ⟨a, q, hq⟩ := exists_trace_eq_of_isBelow t o l (mem_cellOccurrences.1 ho) hb
    exact ⟨a, q, by rw [hq, ownPast_eq_ownPrefix hr (mem_cellOccurrences.1 ho)]⟩

end ExtensiveFormGame

end MathlibExt.GameTheory
