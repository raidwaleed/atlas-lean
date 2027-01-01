/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.Datalog.ConstantFreeQuery
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Tests for constant-free Datalog queries

* **Transitive closure.** With its rules in this order, the program `T(x, y) ← E(x, y)`,
  `T(x, y) ← E(x, z), T(z, y)` answers with the transitive closure of `E` on every structure,
  finite, infinite or empty.
* **A variable that occurs twice.** The program `H(x) ← E(x, x)` answers with the loops of `E`.
* **A head variable outside the body.** The program `H(x) ←` answers with every element.
* **A nullary atom on the empty universe.** The program `G() ←` answers with the empty tuple.

The proofs use only the property that the definition carries, not its construction.
-/

namespace Cslib.Databases.DatalogTests.ConstantFreeQuery

open WantedExt.Logic.ConstantFreeDatalogQueryWanted

universe v

/-- The rules over the symbols `Bool` whose arities are given by `arity`. -/
abbrev Rule (arity : Bool → ℕ) : Type :=
  (Σ s : Bool, Fin (arity s) → ℕ) × List (Σ s : Bool, Fin (arity s) → ℕ)

/-- `T(x, y) ← E(x, y)`, with `T = true` and `E = false`. -/
def tcBase : Rule fun _ => 2 := (⟨true, ![0, 1]⟩, [⟨false, ![0, 1]⟩])

/-- `T(x, y) ← E(x, z), T(z, y)`, with `z = 2`. -/
def tcStep : Rule fun _ => 2 := (⟨true, ![0, 1]⟩, [⟨false, ![0, 2]⟩, ⟨true, ![2, 1]⟩])

/-- The transitive closure program. -/
def tc : Finset (Rule fun _ => 2) := {tcBase, tcStep}

/-- The answer of the transitive closure program on the structure `(A, E)`, with its rules in the
order `tcBase`, `tcStep`. -/
noncomputable def tcAnswer {A : Type v} (E : Set (Fin 2 → A)) : Set (Fin 2 → A) :=
  (constantFreeDatalogQuery Bool (fun _ => 2) {false}
    ⟨(tc, true), by simp [tc, tcBase, tcStep]⟩).1 A (fun _ _ => E) 2 ![tcBase, tcStep]

/-- The transitive closure program answers with the transitive closure of `E`. -/
theorem tcAnswer_eq {A : Type v} (E : Set (Fin 2 → A)) :
    tcAnswer E = {a | Relation.TransGen (fun x y => ![x, y] ∈ E) (a 0) (a 1)} := by
  have heta (a : Fin 2 → A) : ![a 0, a 1] = a := by
    ext p
    fin_cases p <;> rfl
  obtain ⟨S, h0, hstep, -, hans⟩ := (constantFreeDatalogQuery Bool (fun _ => 2) {false}
    ⟨(tc, true), by simp [tc, tcBase, tcStep]⟩).2 A (fun _ _ => E) 2 ![tcBase, tcStep]
      (by intro i j; fin_cases i <;> fin_cases j <;> simp [tcBase, tcStep])
      (by intro ρ; simp [tc, Fin.exists_fin_two, eq_comm])
  have hzero : S 0 true = ∅ := h0 true (by simp [tc, tcBase])
  have hbase : ∀ i, i % 2 = 0 → S (i + 1) true = S i true ∪ E := by
    intro i hi
    refine (hstep i 0 hi.symm).trans (congrArg (S i true ∪ ·) (Set.ext fun a => ⟨?_, fun ha => ?_⟩))
    · rintro ⟨v, hv, hbody⟩
      obtain ⟨b, hb, hb' | ⟨-, -, hE⟩⟩ := hbody _ (List.mem_singleton_self _)
      · simp [tc, tcBase, tcStep] at hb'
      · rwa [show a = b from funext fun p => Option.some.inj ((hv p).symm.trans (hb p))]
    · refine ⟨fun k => if k = 0 then some (a 0) else some (a 1), ?_, ?_⟩
      · simp [tcBase, Fin.forall_fin_two]
      · rintro _ (_ | ⟨_, ⟨⟩⟩)
        exact ⟨a, by simp [Fin.forall_fin_two], Or.inr ⟨by simp [tc, tcBase, tcStep], rfl, ha⟩⟩
  have hrec : ∀ i, i % 2 = 1 → S (i + 1) true = S i true ∪
      {a | ∃ z, ![a 0, z] ∈ E ∧ ![z, a 1] ∈ S i true} := by
    intro i hi
    refine (hstep i 1 hi.symm).trans (congrArg (S i true ∪ ·) (Set.ext fun a => ⟨?_, ?_⟩))
    · rintro ⟨v, hv, hbody⟩
      obtain ⟨b, hb, hb' | ⟨-, -, hE⟩⟩ := hbody ⟨false, ![0, 2]⟩ (by simp [tcStep])
      · simp [tc, tcBase, tcStep] at hb'
      obtain ⟨c, hc, ⟨-, hT⟩ | ⟨hc', -⟩⟩ := hbody ⟨true, ![2, 1]⟩ (by simp [tcStep])
      · have h0 : a 0 = b 0 := Option.some.inj ((hv 0).symm.trans (hb 0))
        have h1 : a 1 = c 1 := Option.some.inj ((hv 1).symm.trans (hc 1))
        have h2 : b 1 = c 0 := Option.some.inj ((hb 1).symm.trans (hc 0))
        refine ⟨b 1, ?_, ?_⟩
        · rwa [h0, heta]
        · rwa [h1, h2, heta]
      · simp [tc, tcBase] at hc'
    · rintro ⟨z, hE, hT⟩
      refine ⟨fun k => if k = 0 then some (a 0) else if k = 1 then some (a 1) else some z, ?_, ?_⟩
      · simp [tcStep, Fin.forall_fin_two]
      · rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
        · exact ⟨_, by simp [Fin.forall_fin_two], Or.inr ⟨by simp [tc, tcBase, tcStep], rfl, hE⟩⟩
        · exact ⟨_, by simp [Fin.forall_fin_two], Or.inl ⟨by simp [tc, tcBase], hT⟩⟩
  have hmono : Monotone fun i => S i true := monotone_nat_of_le_succ fun i => by
    obtain hi | hi := Nat.mod_two_eq_zero_or_one i
    · exact (hbase i hi).symm ▸ Set.subset_union_left
    · exact (hrec i hi).symm ▸ Set.subset_union_left
  refine hans.trans (Set.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    replace hi : a ∈ S i true := hi
    change Relation.TransGen _ _ _
    induction i generalizing a with
    | zero => simp [hzero] at hi
    | succ i ih =>
      obtain h | h := Nat.mod_two_eq_zero_or_one i
      · rw [hbase i h] at hi
        obtain hi | hi := hi
        · exact ih a (Set.mem_iUnion.2 ⟨i, hi⟩) hi
        · exact .single ((heta a).symm ▸ hi)
      · rw [hrec i h] at hi
        obtain hi | ⟨z, hE, hT⟩ := hi
        · exact ih a (Set.mem_iUnion.2 ⟨i, hi⟩) hi
        · exact .head hE (ih _ (Set.mem_iUnion.2 ⟨i, hT⟩) hT)
  · rw [← heta a]
    refine Set.mem_iUnion.2 ?_
    change ∃ i, _ ∈ S i true
    change Relation.TransGen _ _ _ at ha
    generalize a 0 = x at ha
    induction ha using Relation.TransGen.head_induction_on with
    | single h => exact ⟨1, (hbase 0 rfl).symm ▸ Or.inr h⟩
    | head h _ ih =>
      obtain ⟨i, hi⟩ := ih
      exact ⟨2 * i + 1 + 1, (hrec (2 * i + 1) (by omega)).symm ▸
        Or.inr ⟨_, h, hmono (by omega : i ≤ 2 * i + 1) hi⟩⟩

/-- On the infinite structure `(ℕ, y = x + 1)` the answer contains `(1, 4)` but not `(4, 1)`. -/
example : ![1, 4] ∈ tcAnswer {a : Fin 2 → ℕ | a 1 = a 0 + 1} ∧
    ![4, 1] ∉ tcAnswer {a : Fin 2 → ℕ | a 1 = a 0 + 1} := by
  rw [tcAnswer_eq]
  refine ⟨.head (b := 2) rfl (.head (b := 3) rfl (.single rfl)), fun h => ?_⟩
  have hlt : ∀ x y : ℕ, Relation.TransGen (fun x y => ![x, y] ∈ {a : Fin 2 → ℕ | a 1 = a 0 + 1})
      x y → x < y := fun x y h => by
    induction h with
    | single h => exact (Nat.lt_succ_self x).trans_eq h.symm
    | tail _ h ih => exact ih.trans ((Nat.lt_succ_self _).trans_eq h.symm)
  exact absurd (hlt 4 1 h) (by decide)

/-- The symbol `H = true` is unary and the symbol `E = false` is binary. -/
abbrev mixed : Bool → ℕ := fun s => cond s 1 2

/-- `H(x) ← E(x, x)`. -/
def loop : Rule mixed := (⟨true, ![0]⟩, [⟨false, ![0, 0]⟩])

/-- A variable that occurs twice in an atom takes one value: `H(x) ← E(x, x)` answers with the
loops of `E`. -/
example {A : Type v} (I : (s : Bool) → s ∈ ({false} : Set Bool) → Set (Fin (mixed s) → A)) :
    (constantFreeDatalogQuery Bool mixed {false} ⟨({loop}, true), by simp [loop]⟩).1 A I 1
      (fun _ => loop) = {a : Fin 1 → A | (![a 0, a 0] : Fin 2 → A) ∈ I false rfl} := by
  obtain ⟨S, h0, hstep, -, hans⟩ := (constantFreeDatalogQuery Bool mixed {false}
    ⟨({loop}, true), by simp [loop]⟩).2 A I 1 (fun _ => loop)
      (Function.injective_of_subsingleton _) (by simp [eq_comm])
  have hsucc : ∀ i, S (i + 1) true = S i true ∪
      {a : Fin 1 → A | (![a 0, a 0] : Fin 2 → A) ∈ I false rfl} := by
    intro i
    refine (hstep i 0 (Nat.mod_one i).symm).trans
      (congrArg (S i true ∪ ·) (Set.ext fun (a : Fin 1 → A) => ⟨?_, fun ha => ?_⟩))
    · rintro ⟨v, hv, hbody⟩
      obtain ⟨b, hb, hb' | ⟨-, _, hE⟩⟩ := hbody _ (List.mem_singleton_self _)
      · simp [loop] at hb'
      · rwa [show b = ![a 0, a 0] from funext fun p => Option.some.inj <|
          (hb p).symm.trans <| by fin_cases p <;> exact hv (0 : Fin 1)] at hE
    · refine ⟨fun _ => some (a 0), fun p => ?_, ?_⟩
      · exact congrArg (some ∘ a) (Subsingleton.elim (0 : Fin 1) p)
      rintro _ (_ | ⟨_, ⟨⟩⟩)
      exact ⟨_, fun p => by fin_cases p <;> rfl, Or.inr ⟨by simp [loop], rfl, ha⟩⟩
  refine hans.trans (Set.Subset.antisymm (Set.iUnion_subset fun i => ?_) fun a ha =>
    Set.mem_iUnion.2 ⟨0 + 1, (hsucc 0).symm ▸ Or.inr ha⟩)
  induction i with
  | zero => exact (h0 true (by simp [loop])).trans_subset (Set.empty_subset _)
  | succ i ih => exact (hsucc i).trans_subset (Set.union_subset ih subset_rfl)

/-- `H(x) ←`, whose head variable does not occur in the body. -/
def everything : Rule mixed := (⟨true, ![0]⟩, [])

/-- `H(x) ←` answers with every element of the universe. -/
example {A : Type v} :
    (constantFreeDatalogQuery Bool mixed ∅ ⟨({everything}, true), by simp [everything]⟩).1 A
      (fun _ hs => hs.elim) 1 (fun _ => everything) = Set.univ := by
  obtain ⟨S, -, hstep, -, hans⟩ := (constantFreeDatalogQuery Bool mixed ∅
    ⟨({everything}, true), by simp [everything]⟩).2 A (fun _ hs => hs.elim) 1
      (fun _ => everything) (Function.injective_of_subsingleton _) (by simp [eq_comm])
  refine hans.trans (Set.eq_univ_of_forall fun a => Set.mem_iUnion.2 ⟨0 + 1, ?_⟩)
  refine (hstep 0 0 rfl).symm ▸ Or.inr ⟨fun _ => some (a (0 : Fin 1)), fun p => ?_,
    by simp [everything]⟩
  exact congrArg (some ∘ a) (Subsingleton.elim (0 : Fin 1) p)

/-- `G() ←`, with the nullary symbol `G = true`. -/
def nullary : Rule fun _ => 0 := (⟨true, ![]⟩, [])

/-- `G() ←` answers with the empty tuple on the empty universe. -/
example :
    (constantFreeDatalogQuery Bool (fun _ => 0) ∅ ⟨({nullary}, true), by simp [nullary]⟩).1 Empty
      (fun _ hs => hs.elim) 1 (fun _ => nullary) = {![]} := by
  obtain ⟨S, -, hstep, -, hans⟩ := (constantFreeDatalogQuery Bool (fun _ => 0) ∅
    ⟨({nullary}, true), by simp [nullary]⟩).2 Empty (fun _ hs => hs.elim) 1
      (fun _ => nullary) (Function.injective_of_subsingleton _) (by simp [eq_comm])
  refine hans.trans (Set.ext fun a => ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩)
  exact Set.mem_iUnion.2 ⟨0 + 1, (hstep 0 0 rfl).symm ▸
    Or.inr ⟨fun _ => none, fun p => p.elim0, by simp [nullary]⟩⟩

end Cslib.Databases.DatalogTests.ConstantFreeQuery
