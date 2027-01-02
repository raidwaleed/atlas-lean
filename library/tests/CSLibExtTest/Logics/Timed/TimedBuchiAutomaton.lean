/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Timed.TimedBuchiAutomaton
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Timed Büchi automata and timed regular languages: tests

The tests check

* a constraint with a constant that is no integer, a strict bound, and that there is no clock
  constraint without clocks;
* runs with the events numbered from `1`, and acceptance by a state that occurs at infinitely many
  indices;
* an automaton that takes an edge only if its clock is at most `1 / 2`. If each edge resets the
  clock, the automaton accepts the timed words whose events are at most `1 / 2` apart, the first one
  at most `1 / 2` after time `0`. If no edge resets the clock, it accepts no timed word;
* the Büchi condition, for which one visit of an accepting state is not enough;
* that the empty timed language and the set of all timed words are timed regular, in both time
  conventions.
-/

namespace CSLibExtTest.Logics.Timed.TimedBuchiAutomaton

open Cslib Cslib.Timed
open scoped Cslib.ωSequence

variable {strict : Bool}

/-! ### Clock constraints -/

example (ν : Unit → ℝ) :
    (RationalClockConstraint.and (.le () (1 / 2)) (.ge () (1 / 2))).Sat ν ↔ ν () = 1 / 2 := by
  simp [RationalClockConstraint.Sat, le_antisymm_iff]

example (ν : Unit → ℝ) : (RationalClockConstraint.not (.ge () 3)).Sat ν ↔ ν () < 3 := by
  simp [RationalClockConstraint.Sat]

example : IsEmpty (RationalClockConstraint Empty) :=
  ⟨fun δ => by induction δ <;> first | assumption | exact Empty.elim ‹_›⟩

/-! ### Runs and acceptance -/

-- The letters are `σ 1, σ 2, …` at the times `τ 1, τ 2, …`, and `τ 0 = 0`.
open scoped Classical in
example {α S C : Type*} [Finite α] [Finite S] [Finite C] (T : TimedTransitionTable α S C)
    (w : TimedWord α strict) (s : ωSequence S) (ν : ωSequence (C → ℝ)) {σ : ℕ → α} {τ : ℕ → ℝ}
    (hσ : ∀ i ≥ 1, σ i = w.letters (i - 1)) (hτ₀ : τ 0 = 0)
    (hτ : ∀ i ≥ 1, τ i = w.time.stamp (i - 1)) :
    T.Run w s ν ↔ s 0 ∈ T.start ∧ (∀ x, ν 0 x = 0) ∧ ∀ i ≥ 1, ∃ r δ,
      (s (i - 1), s i, σ i, r, δ) ∈ T.edges ∧
      δ.Sat (fun x => ν (i - 1) x + τ i - τ (i - 1)) ∧
      ∀ x, ν i x = if x ∈ r then 0 else ν (i - 1) x + τ i - τ (i - 1) := by
  have h (i : ℕ) : (0 ::ω w.time.stamp : ωSequence ℝ) i = τ i := by
    cases i with
    | zero => exact hτ₀.symm
    | succ i => exact (hτ (i + 1) i.succ_pos).symm
  have key (i : ℕ) := hσ (i + 1) i.succ_pos
  constructor
  · rintro ⟨hs, hν, hr⟩
    refine ⟨hs, hν, fun i hi => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simpa only [h, key, Nat.add_sub_cancel, add_sub_assoc, funext_iff] using hr i
  · rintro ⟨hs, hν, hr⟩
    refine ⟨hs, hν, fun i => ?_⟩
    simpa only [h, key, Nat.add_sub_cancel, add_sub_assoc, funext_iff] using hr (i + 1) i.succ_pos

example {α S C : Type*} [Finite α] [Finite S] [Finite C] (A : TimedBuchiAutomaton α S C)
    (w : TimedWord α strict) :
    A.Accepts w ↔ ∃ s ν, A.Run w s ν ∧ ∃ q ∈ A.accept, {i | s i = q}.Infinite := by
  simp only [← Nat.frequently_atTop_iff_infinite]
  exact exists₂_congr fun s ν => and_congr_right fun _ => exists_congr fun q => and_comm

/-! ### Elapsed time and resets -/

/-- One state, and one edge, taken if the only clock is at most `1 / 2` and resetting it if it is
in `r`. -/
private def atMostHalf (r : Set Unit) : TimedBuchiAutomaton Unit Unit Unit where
  start := Set.univ
  edges := {((), (), (), r, .le () (1 / 2))}
  finite_edges := Set.finite_singleton _
  accept := Set.univ

private theorem atMostHalf_univ_accepts_iff {w : TimedWord Unit strict} :
    (atMostHalf Set.univ).Accepts w ↔
      ∀ i, w.time.stamp i - (0 ::ω w.time.stamp : ωSequence ℝ) i ≤ 1 / 2 := by
  constructor
  · rintro ⟨s, ν, h, -⟩ i
    have h0 : ν i () = 0 := by
      cases i with
      | zero => exact h.zero ()
      | succ i =>
        obtain ⟨r, δ, he, -, hν⟩ := h.step i
        cases he
        rw [hν]
        exact ite_eq_left trivial
    obtain ⟨r, δ, he, hδ, -⟩ := h.step i
    cases he
    simpa [RationalClockConstraint.Sat, h0] using hδ
  · intro h
    refine ⟨.const (), .const 0, ⟨trivial, fun _ => rfl, fun i => ⟨_, _, rfl, ?_, ?_⟩⟩, (), ?_,
      trivial⟩
    · have := h i
      simpa [RationalClockConstraint.Sat] using this
    · funext x
      exact (ite_eq_left trivial).symm
    · exact Filter.Frequently.of_forall fun _ => rfl

/-- One letter, at the times `c`, `2 * c`, `3 * c`, and so on. -/
private def periodic (c : ℝ) (hc : 0 < c) : TimedWord Unit where
  letters := .const ()
  time :=
    { stamp := fun n => c * (n + 1)
      positive := fun n => by positivity
      ordered := fun m n hmn => mul_lt_mul_of_pos_left (by simpa using hmn) hc
      unbounded := fun r => by
        obtain ⟨n, hn⟩ := exists_nat_gt (r / c)
        exact ⟨n, ((div_lt_iff₀' hc).1 hn).trans (by linarith)⟩ }

-- The clock shows the time since the previous event, and at first the time since `0`.
example {c : ℝ} (hc : 0 < c) : (atMostHalf Set.univ).Accepts (periodic c hc) ↔ c ≤ 1 / 2 := by
  rw [atMostHalf_univ_accepts_iff]
  constructor
  · intro h
    simpa [periodic] using h 0
  · intro h i
    refine le_trans (le_of_eq ?_) h
    cases i with
    | zero => simp [periodic]
    | succ i =>
      change c * (((i + 1 : ℕ) : ℝ) + 1) - c * ((i : ℝ) + 1) = c
      push_cast
      ring

-- Without resets, the clock shows the time of the event, and time is unbounded.
example (w : TimedWord Unit strict) : ¬ (atMostHalf ∅).Accepts w := by
  rintro ⟨s, ν, h, -⟩
  have hν (i : ℕ) : ν i () = (0 ::ω w.time.stamp : ωSequence ℝ) i := by
    induction i with
    | zero => exact h.zero ()
    | succ i ih =>
      obtain ⟨r, δ, he, -, hν⟩ := h.step i
      cases he
      rw [hν]
      simp [ih]
  obtain ⟨i, hi⟩ := w.time.unbounded (1 / 2)
  obtain ⟨r, δ, he, hδ, -⟩ := h.step i
  cases he
  refine hi.not_ge ?_
  simpa [RationalClockConstraint.Sat, hν] using hδ

/-! ### The Büchi condition and timed regular languages -/

/-- Every run starts in `true`, moves to `false` at the first event and stays there. -/
private def leave (F : Set Bool) : TimedBuchiAutomaton Unit Bool Unit where
  start := {true}
  edges := Set.range fun q => (q, false, (), ∅, .ge () 0)
  finite_edges := Set.finite_range _
  accept := F

private theorem not_leave_true_accepts (w : TimedWord Unit strict) :
    ¬ (leave {true}).Accepts w := by
  rintro ⟨s, ν, h, q, hq, rfl⟩
  obtain ⟨i, hi, hs⟩ := Filter.frequently_atTop.1 hq 1
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨r, δ, ⟨q, hq⟩, -, -⟩ := h.step i
  exact Bool.false_ne_true ((congrArg (fun e => e.2.1) hq).trans hs)

private theorem leave_false_accepts (w : TimedWord Unit strict) : (leave {false}).Accepts w := by
  rw [TimedBuchiAutomaton.accepts_iff_frequently]
  refine ⟨true ::ω .const false, ⟨fun i _ => (0 ::ω w.time.stamp : ωSequence ℝ) i⟩,
    ⟨rfl, fun _ => rfl, fun i => ⟨∅, _, ⟨_, rfl⟩, ?_, ?_⟩⟩, ?_⟩
  · simpa [RationalClockConstraint.Sat] using (w.time.positive i).le
  · simp
  · exact Filter.frequently_atTop.2 fun i => ⟨i + 1, i.le_succ, rfl⟩

example : TimedLanguage.IsTimedRegular (∅ : TimedLanguage Unit strict) :=
  ⟨Bool, Unit, inferInstance, inferInstance, leave {true},
    Set.eq_empty_of_forall_notMem not_leave_true_accepts⟩

example : TimedLanguage.IsTimedRegular (Set.univ : TimedLanguage Unit strict) :=
  ⟨Bool, Unit, inferInstance, inferInstance, leave {false},
    Set.eq_univ_of_forall leave_false_accepts⟩

end CSLibExtTest.Logics.Timed.TimedBuchiAutomaton
