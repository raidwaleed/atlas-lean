/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.TwoCounterUniversality

/-!
# Tests for the universality of two-counter machines

Each part of the theorem is applied to examples: a total function, a partial function that is
undefined on the odd numbers, a function that is defined nowhere, and the undecidability in terms of
computable predicates. The coding of programs is tested on a table and on the number of
instructions.
-/

namespace CSLibExtTest.TheoryOfComputation.TwoCounterUniversality

open Cslib.Decidability Cslib.Decidability.Minsky

/-! ### Halting -/

-- The program without instructions halts at once.
example (a : Configuration) : HaltsAt ⟨∅, by simp⟩ a a := ⟨.refl, normal_step_iff.2 (by simp)⟩

-- A program that increments the first register for ever.
example : ¬Halts ⟨{(0, .inc 0, 0)}, by simp⟩ (config 0 0 0) := by
  rintro ⟨b, hb, hb'⟩
  refine normal_step_iff.1 hb' (.inc 0, 0) ?_
  suffices b.val.pc = 0 by simp [this]
  induction hb with
  | refl => rfl
  | tail _ h _ => rcases h with ⟨_, _, h, h', _⟩ | ⟨_, _, _, h, _⟩ <;> simp_all

/-! ### Turing machines -/

-- The Turing machine with the empty table halts at once, so its two-counter machine halts.
example : ∃ F : Cslib.Turing.Universal.Code → Program, Computable F ∧
    Halts (F ⟨[]⟩) (config 0 0 0) := by
  obtain ⟨F, hF, h⟩ := twoCounterMachines_universal.1
  refine ⟨F, hF, (h _).2 ?_⟩
  refine (Cslib.Turing.Universal.Code.dom_eval_iff_exists_isSome_evalSteps ⟨[]⟩ []).2 ⟨0, ?_⟩
  decide

/-! ### Partial recursive functions -/

-- The program for a function takes `2 ^ x` to `2 ^ f x`.
example : ∃ (P : Program) (h : ℕ), ∀ x,
    HaltsAt P (config 0 (2 ^ x) 0) (config h (2 ^ (x + 3)) 0) := by
  have hf : Nat.Partrec fun x ↦ Part.some (x + 3) :=
    Partrec.nat_iff.1 (Primrec.nat_add.comp .id (.const 3)).to_comp.partrec
  obtain ⟨P, h, hP⟩ := twoCounterMachines_universal.2.1 _ hf
  exact ⟨P, h, fun x ↦ (hP x _).2 ⟨_, Part.mem_some _, rfl⟩⟩

-- Half of a number, defined on the even numbers only.
private def half (x : ℕ) : Part ℕ := Nat.rfind fun y ↦ Part.some (decide (2 * y = x))

private theorem partrec_half : Nat.Partrec half := by
  refine Partrec.nat_iff.1 (Partrec.rfind ?_)
  exact (Primrec.eq.comp (Primrec.nat_mul.comp (.const 2) .snd) .fst).decide.to_comp.partrec

private theorem mem_half {x y : ℕ} : y ∈ half x ↔ 2 * y = x := by
  refine Nat.mem_rfind.trans ?_
  simp only [Part.mem_some_iff, Bool.true_eq, Bool.false_eq, decide_eq_true_eq,
    decide_eq_false_iff_not]
  exact ⟨And.left, fun h ↦ ⟨h, fun _ ↦ by omega⟩⟩

example : ∃ (P : Program) (h : ℕ), ∀ n,
    HaltsAt P (config 0 (2 ^ (2 * n)) 0) (config h (2 ^ n) 0) ∧
      ¬Halts P (config 0 (2 ^ (2 * n + 1)) 0) := by
  obtain ⟨P, h, hP⟩ := twoCounterMachines_universal.2.1 _ partrec_half
  refine ⟨P, h, fun n ↦ ⟨(hP _ _).2 ⟨n, mem_half.2 rfl, rfl⟩, fun ⟨c, hc⟩ ↦ ?_⟩⟩
  obtain ⟨y, hy, -⟩ := (hP _ _).1 hc
  have := mem_half.1 hy
  omega

-- The program of the function that is defined nowhere never halts.
example : ∃ P : Program, ∀ x, ¬Halts P (config 0 (2 ^ x) 0) := by
  obtain ⟨P, h, hP⟩ := twoCounterMachines_universal.2.1 _ Nat.Partrec.none
  exact ⟨P, fun x ⟨c, hc⟩ ↦ by simpa using (hP x c).1 hc⟩

/-! ### Undecidability -/

example : ¬ComputablePred fun P : Program ↦ Halts P (config 0 0 0) := fun h ↦
  twoCounterMachines_universal.2.2 (tm2Decidable_iff_computablePred.2 h)

-- The halting problem on input `0` reduces to halting of two-counter machines.
example : (fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom) ≤₀ fun P : Program ↦ Halts P (config 0 0 0) :=
  manyOneReducible_halts (ComputablePred.halting_problem_re 0)

/-! ### Codes of programs -/

-- The table of a program lists its instructions by their labels.
example (P : Program) (h : ∀ i, i ∈ P.val ↔ i = (3, .jz 1 0, 3) ∨ i = (1, .inc 0, 3)) :
    (equivTable P).val = [(1, .inc 0, 3), (3, .jz 1 0, 3)] := by
  let l : {l : List (ℕ × CounterInstr × ℕ) // IsTable l} :=
    ⟨[(1, .inc 0, 3), (3, .jz 1 0, 3)], by simp [IsTable]⟩
  suffices P = equivTable.symm l by rw [this, Equiv.apply_symm_apply]
  refine Subtype.ext (Finset.ext fun i ↦ ?_)
  rw [h, mem_equivTable_symm]
  simp [l, or_comm]

-- A decrement without a test and two instructions at one label are not allowed.
example : ¬IsTable [(0, .dec 0, 1)] := by simp [IsTable]
example : ¬IsTable [(0, .inc 0, 1), (0, .inc 1, 1)] := by simp [IsTable]

-- The number of instructions is computable from the code of a program.
example : Computable fun P : Program ↦ (equivTable P).val.length :=
  (Primrec.list_length.comp primrec_equivTable).to_comp

end CSLibExtTest.TheoryOfComputation.TwoCounterUniversality
