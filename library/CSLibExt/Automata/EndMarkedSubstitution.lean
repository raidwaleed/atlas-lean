/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.RationalRelation
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype

/-!
# Recognizing finite word substitutions on two tapes

The first tape carries indices and the second carries bits. Both alphabets use `none` for
an extra end marker. The transducer is given by a finite table of instructions, each of
which reads one symbol on just one tape. The construction is derived here.
-/

@[expose] public section

namespace Cslib.Automata.EndMarkedSubstitution

variable {m : ℕ} (h : Fin m → List Bool)

/-- The states for the family `h` of binary words. Only positions inside a word occur. -/
inductive State where
  /-- Read an index, remembering whether any index has been read. -/
  | read (started : Bool)
  /-- Compare the bit at a position in the current word. -/
  | check (pos : Σ i, Fin (h i).length)
  /-- Read the second marker after seeing the first. -/
  | finish
  /-- The sole accepting state, with no outgoing edges. -/
  | done
  deriving DecidableEq, Fintype

/-- Start checking `h i` at offset `j`, or return to the index tape if no bits remain. -/
def enter (i : Fin m) (j : ℕ) : State h :=
  if hj : j < (h i).length then .check ⟨i, j, hj⟩ else .read true

/-- The instruction at each state. A left instruction gives the partial successor function
on the first tape. A right instruction allows just the specified symbol on the second tape
and gives its successor. An empty block needs only the step reading its index. -/
def instruction : State h → (Option (Fin m) → Option (State h)) ⊕ (Option Bool × State h)
  | .read started => .inl fun
    | some i => some (enter h i 0)
    | none => if started then some .finish else none
  | .check ⟨i, j⟩ => .inr (some (h i)[j.val], enter h i (j.val + 1))
  | .finish => .inr (none, .done)
  | .done => .inl fun _ => none

/-- The deterministic two-tape transducer for `h`. Each edge reads one letter or marker
on the tape designated by its source state and nothing on the other tape. -/
def machine : WordTransducer (State h) (Option (Fin m)) (Option Bool) where
  automaton := {
    start := {.read false}
    accept := {.done}
    Tr p l q := match instruction h p with
      | .inl f => ∃ a, f a = some q ∧ l = (FreeMonoid.of a, 1)
      | .inr (b, r) => q = r ∧ l = (1, FreeMonoid.of b) }
  unique_start := ⟨.read false, rfl, fun _ hp => hp⟩
  finite_edges := by
    let label : Option (Fin m) ⊕ Option Bool →
        FreeMonoid (Option (Fin m)) × FreeMonoid (Option Bool)
      | .inl a => (FreeMonoid.of a, 1)
      | .inr b => (1, FreeMonoid.of b)
    refine (Set.finite_range (fun e : State h × (Option (Fin m) ⊕ Option Bool) × State h =>
      (e.1, label e.2.1, e.2.2))).subset ?_
    rintro ⟨p, l, q⟩ hp
    simp only [Set.mem_ofPred_eq] at hp
    split at hp
    · obtain ⟨a, _, rfl⟩ := hp
      exact ⟨(p, .inl a, q), rfl⟩
    · rename_i b r _
      obtain ⟨_, rfl⟩ := hp
      exact ⟨(p, .inr b, q), rfl⟩

private def Runs (p : State h) (xs : List (Option (Fin m))) (ys : List (Option Bool)) : Prop :=
  ∃ ls, (machine h).automaton.MTr p ls .done ∧ xs = ls.prod.1.toList ∧ ys = ls.prod.2.toList

private theorem runs_iff (p : State h) (xs : List (Option (Fin m))) (ys : List (Option Bool)) :
    Runs h p xs ys ↔ (p = .done ∧ xs = [] ∧ ys = []) ∨
      ∃ l q, (machine h).automaton.Tr p l q ∧ ∃ u v,
        xs = l.1.toList ++ u ∧ ys = l.2.toList ++ v ∧ Runs h q u v := by
  constructor
  · rintro ⟨_ | ⟨l, ls⟩, path, rfl, rfl⟩
    · exact .inl ⟨path.nil_eq, rfl, rfl⟩
    · obtain ⟨q, step, tail⟩ := LTS.MTr.cons_iff.mp path
      exact .inr ⟨l, q, step, _, _, rfl, rfl, ls, tail, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨l, q, step, u, v, rfl, rfl, ls, tail, rfl, rfl⟩)
    · exact ⟨[], .refl, rfl, rfl⟩
    · exact ⟨l :: ls, .stepL step tail, rfl, rfl⟩

private theorem runs_check (i : Fin m) (j : Fin (h i).length) (xs : List (Option (Fin m)))
    (ys : List (Option Bool)) :
    Runs h (.check ⟨i, j⟩) xs ys ↔
      ∃ v, ys = some (h i)[j.val] :: v ∧ Runs h (enter h i (j.val + 1)) xs v := by
  rw [runs_iff]
  simp [machine, instruction, and_assoc]

private theorem runs_enter (i : Fin m) (j : ℕ) (xs : List (Option (Fin m)))
    (ys : List (Option Bool)) :
    Runs h (enter h i j) xs ys ↔
      ∃ v, ys = ((h i).drop j).map some ++ v ∧ Runs h (.read true) xs v := by
  by_cases hj : j < (h i).length
  · rw [enter, dite_eq_left hj, runs_check, List.drop_eq_getElem_cons hj]
    simp only [List.map_cons, List.cons_append]
    constructor
    · rintro ⟨v, rfl, hv⟩
      obtain ⟨t, rfl, ht⟩ := (runs_enter i (j + 1) xs v).mp hv
      exact ⟨t, rfl, ht⟩
    · rintro ⟨t, rfl, ht⟩
      exact ⟨_, rfl, (runs_enter i (j + 1) xs _).mpr ⟨t, rfl, ht⟩⟩
  · simp [enter, hj, List.drop_eq_nil_of_le (not_lt.mp hj)]
termination_by (h i).length - j

private theorem runs_done (xs : List (Option (Fin m))) (ys : List (Option Bool)) :
    Runs h .done xs ys ↔ xs = [] ∧ ys = [] := by
  rw [runs_iff]
  simp [machine, instruction]

private theorem runs_finish (ys : List (Option Bool)) :
    Runs h .finish [] ys ↔ ys = [none] := by
  rw [runs_iff]
  simp [machine, instruction, and_assoc, runs_done]

private theorem runs_read (started : Bool) (w : List (Fin m)) (ys : List (Option Bool)) :
    Runs h (.read started) (w.map some ++ [none]) ys ↔
      (started = true ∨ w ≠ []) ∧ ys = (w.flatMap h).map some ++ [none] := by
  induction w generalizing started ys with
  | nil =>
    rw [runs_iff]
    cases started <;> simp [machine, instruction, and_assoc, runs_finish]
  | cons i w ih =>
    rw [runs_iff]
    simp [machine, instruction, and_assoc, runs_enter, ih]

/-- For any finite family `h` of binary words, `machine h` accepts the two words with
fresh end markers exactly when the index word is nonempty and the bit word is the
concatenation of the corresponding blocks. Indices may repeat and blocks may be empty.
In particular no pair is accepted when `m = 0`. -/
theorem transducer_graph (w : List (Fin m)) (v : List Bool) :
    Transducer.Translates (machine h) (w.map some ++ [none]) (v.map some ++ [none]) ↔
      w ≠ [] ∧ v = w.flatMap h := by
  change FreeMonoid.ofList _ ∈ (machine h).realized (FreeMonoid.ofList _) ↔ _
  rw [WordTransducer.mem_realized_iff]
  have start (q) : q ∈ (machine h).automaton.start ↔ q = .read false := Iff.rfl
  have final (q) : q ∈ (machine h).automaton.accept ↔ q = .done := Iff.rfl
  simp only [start, final, exists_eq_left]
  have hread := runs_read h false w (v.map some ++ [none])
  simp only [Bool.false_eq_true, false_or, List.append_left_inj,
    List.map_inj_right (fun _ _ => Option.some.inj)] at hread
  rw [← hread]
  constructor
  · rintro ⟨ls, path, he⟩
    exact ⟨ls, path, by rw [he], by rw [he]⟩
  · rintro ⟨ls, path, hx, hy⟩
    exact ⟨ls, path, by rw [hx, hy]⟩

end Cslib.Automata.EndMarkedSubstitution
