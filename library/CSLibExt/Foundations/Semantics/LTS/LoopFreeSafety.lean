/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.LoopFreePaths
public import Mathlib.Logic.Relator
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Safety of finite systems by induction over loop-free paths

The theorem `loopFree_induction_decides_safety` is about a procedure that decides whether every
state reachable from an initial set `I` lies in a property `P`, for a finite transition system in
which every state has a successor. At the lengths `i = 0, 1, 2, …` the procedure answers safe if no
loop-free path of length `i` starts in `I`, or none ends outside `P`; otherwise it returns a path of
length `i` from `I` to a state outside `P`, if there is one.

The procedure stops at a length that is at most the number of states, since a loop-free path visits
different states. If the system is not safe, then a shortest path from `I` to a state outside `P`
is loop-free. Its first `i` steps and its last `i` steps are loop-free paths, for every `i` up to
its length, so the procedure does not answer safe at such an `i`.

## References

* M. Sheeran, S. Singh and G. Stålmarck, *Checking safety properties using induction and a
  SAT-solver*, FMCAD 2000, LNCS 1954, Springer, §§2 and 3 (not read; unverified).
-/

public section

namespace Cslib.LTS

variable {State : Type*} {T : LTS State Unit} {I P : Set State}

/-- A loop-free path in a finite state space visits at most as many states as there are. -/
private theorem LoopFreePath.succ_le_card [Finite State] {s : ℕ → State} {n : ℕ}
    (h : T.LoopFreePath s n) : n + 1 ≤ Nat.card State := by
  simpa using Nat.card_le_card_of_injective _ h.2

/-- If the system is not `P`-safe from `I`, then a loop-free path of some length `n` starts in `I`
and ends outside `P`, and no finite run from `I` to a state outside `P` is shorter. -/
private theorem exists_shortest_counterexample (h : ¬T.IsPSafe I P) :
    ∃ s n, T.LoopFreePath s n ∧ s 0 ∈ I ∧ s n ∉ P ∧
      ∀ t m, T.FiniteRun t m → t 0 ∈ I → t m ∉ P → n ≤ m := by
  classical
  have hex : ∃ n, ∃ s, T.FiniteRun s n ∧ s 0 ∈ I ∧ s n ∉ P := by
    rw [isPSafe_iff_forall_finiteRun] at h
    push Not at h
    obtain ⟨s, n, h0, hr, hn⟩ := h
    exact ⟨n, s, hr, h0, hn⟩
  obtain ⟨s, hr, h0, hn⟩ := Nat.find_spec hex
  have hmin (t : ℕ → State) (m : ℕ) (ht : T.FiniteRun t m) (h0 : t 0 ∈ I) (hm : t m ∉ P) :
      Nat.find hex ≤ m := Nat.find_min' hex ⟨t, ht, h0, hm⟩
  exact ⟨s, _, shortest_loopFreePath hr fun t m ht h1 h2 => hmin t m ht (h1 ▸ h0) (h2 ▸ hn), h0, hn,
    hmin⟩

/-- **Induction over loop-free paths decides safety.** Consider a finite state space with a
transition relation giving every state a successor, an initial set $I$ and a property $P$.
At each length $i$ starting at zero, answer safe if no loop-free path of that length starts
in $I$ or none ends outside $P$. Otherwise return any path of that length from $I$ to outside
$P$ if one exists, and advance to the next length if not. A path of length $i$ uses the first
$i+1$ states of a sequence. Only the safety test requires distinct states.

A loop-free path visits at most the number of states. The first return occurs by the length
equal to that number, even for an empty state space or initial set. The answer is safe exactly
when every state reachable from $I$ belongs to $P$. Every returned path is a shortest
counterexample. From each state there are unrestricted paths of every length. Dropping both
loop-free restrictions loses completeness: some finite system with a successor at each state
is safe yet has, at every length, a path starting in its initial set and a possibly different
path ending outside its property.

Source: [M. Sheeran, S. Singh and G. Stålmarck, *Checking safety properties using induction
and a SAT-solver* (author's copy, §§2, 2.1 and 2.2, pp. 1–4 for paths and safety; §3,
Algorithm 1 and its analysis, pp. 5–6 for the tests, shortest trace, termination and need
for loop freedom)][sheeran2000safetyAuthor]. Published in FMCAD 2000, LNCS 1954, Springer,
§3, Algorithm 1 (not read; unverified). -/
theorem loopFree_induction_decides_safety {State : Type*} [hfin : Finite State]
    (T : LTS State Unit) (htotal : Relator.LeftTotal T.UnlabelledTr) (I P : Set State) :
    let safeAt (i : ℕ) :=
      (¬ ∃ s, T.LoopFreePath s i ∧ s 0 ∈ I) ∨ (¬ ∃ s, T.LoopFreePath s i ∧ s i ∉ P)
    let counterexample (i : ℕ) (s : ℕ → State) := T.FiniteRun s i ∧ s 0 ∈ I ∧ s i ∉ P
    let returns (i : ℕ) (result : Option (ℕ → State)) :=
      match result with
      | none => safeAt i
      | some s => ¬ safeAt i ∧ counterexample i s
    (∀ s n, T.LoopFreePath s n → n + 1 ≤ Nat.card State) ∧
    (∃ i ≤ Nat.card State, (∀ j < i, ¬ ∃ result, returns j result) ∧
      (∃ result, returns i result) ∧
      (returns i none ↔ T.IsPSafe I P) ∧
      ∀ s, returns i (some s) → ∀ n t, counterexample n t → i ≤ n) ∧
    (∀ x : State, ∀ n : ℕ, ∃ s, T.FiniteRun s n ∧ s 0 = x) ∧
    ∃ (S : Type) (U : LTS S Unit) (J Q : Set S),
      Finite S ∧ Relator.LeftTotal U.UnlabelledTr ∧ U.IsPSafe J Q ∧
      ∀ n : ℕ, (∃ s, U.FiniteRun s n ∧ s 0 ∈ J) ∧ (∃ t, U.FiniteRun t n ∧ t n ∉ Q) := by
  classical
  intro safeAt counterexample returns
  have hcard (s : ℕ → State) (n : ℕ) (h : T.LoopFreePath s n) : n + 1 ≤ Nat.card State :=
    h.succ_le_card
  -- At `Nat.card State` the local `safeAt` test holds, so a return exists by then.
  have hex : ∃ i, ∃ result, returns i result :=
    ⟨Nat.card State, none, Or.inl fun ⟨s, hs, _⟩ => by have := hcard s _ hs; omega⟩
  have hle : Nat.find hex ≤ Nat.card State :=
    Nat.find_min' hex ⟨none, Or.inl fun ⟨s, hs, _⟩ => by have := hcard s _ hs; omega⟩
  -- A counterexample of length `n` forces the first return to occur no later than `n`.
  have hmin (n : ℕ) (t : ℕ → State) (ht : counterexample n t) : Nat.find hex ≤ n := by
    refine Nat.find_min' hex ?_
    by_cases h : safeAt n
    · exact ⟨none, h⟩
    · exact ⟨some t, h, ht⟩
  refine ⟨hcard, ⟨Nat.find hex, hle, fun j hj => Nat.find_min hex hj, Nat.find_spec hex, ?_,
    fun s _ => hmin⟩, fun x n => ?_, ?_⟩
  · constructor
    · intro hsafe
      by_contra hP
      obtain ⟨s, n, hs, h0, hn, -⟩ := exists_shortest_counterexample hP
      have hin : Nat.find hex ≤ n := hmin n s ⟨hs.finiteRun, h0, hn⟩
      -- The first and the last `Nat.find hex` steps of a shortest counterexample are loop-free.
      rcases hsafe with h | h
      · exact h ⟨fun i => s (i + 0), hs.subpath (j := 0) (by omega), h0⟩
      · refine h ⟨fun i => s (i + (n - Nat.find hex)), hs.subpath (by omega), ?_⟩
        change s (Nat.find hex + (n - Nat.find hex)) ∉ P
        rwa [Nat.add_sub_cancel' hin]
    · intro hP
      obtain ⟨result, hresult⟩ := Nat.find_spec hex
      cases result with
      | none => exact hresult
      | some s =>
        exact absurd (isPSafe_iff_forall_finiteRun.1 hP s _ hresult.2.2.1 hresult.2.1)
          hresult.2.2.2
  · choose next hnext using htotal
    refine ⟨fun k => next^[k] x, fun k _ => ?_, rfl⟩
    change T.UnlabelledTr (next^[k] x) (next^[k + 1] x)
    rw [Function.iterate_succ_apply']
    exact hnext _
  · -- Two states, each with a loop; the second is not initial and lies outside the property.
    refine ⟨Bool, ⟨fun a _ b => a = b⟩, {false}, {false}, inferInstance,
      fun a => ⟨a, (), rfl⟩, ?_, fun n => ⟨⟨fun _ => false, fun _ _ => ⟨(), rfl⟩, rfl⟩,
        fun _ => true, fun _ _ => ⟨(), rfl⟩, by simp⟩⟩
    rw [isPSafe_iff_forall_finiteRun]
    intro s n h0 hr
    induction n with
    | zero => exact h0
    | succ n ih =>
      obtain ⟨_, h⟩ := hr n (by omega)
      have := ih fun k hk => hr k (by omega)
      exact h ▸ this

end Cslib.LTS
