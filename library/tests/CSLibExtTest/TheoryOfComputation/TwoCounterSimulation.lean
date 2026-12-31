/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.TwoCounterSimulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the simulation of many registers by two

Two-register programs are the programs with `k = 2` registers. The code of three registers is
`2 ^ a * 3 ^ b * 5 ^ c`, and the code of no registers is `1`. The simulation is applied to a program
with three registers that halts on every input and to one with a single register that never halts.
-/

namespace CSLibExtTest.TheoryOfComputation.TwoCounterSimulation

open Cslib.Decidability Cslib.Decidability.Minsky Relation

example : RegisterProgram 2 = Program := rfl

/-! ### Codes -/

private theorem primeCode_three (c : Fin 3 → ℕ) :
    primeCode c = 2 ^ c 0 * 3 ^ c 1 * 5 ^ c 2 := by
  have h₂ : Nat.nth Nat.Prime 0 = 2 := Nat.nth_count Nat.prime_two
  have h₃ : Nat.nth Nat.Prime 1 = 3 := Nat.nth_count Nat.prime_three
  have h₅ : Nat.nth Nat.Prime 2 = 5 := Nat.nth_count Nat.prime_five
  simp [primeCode, Fin.prod_univ_succ, h₂, h₃, h₅, mul_assoc]

example (c : Fin 0 → ℕ) : primeCode c = 1 := by simp [primeCode]

-- Distinct contents of the registers have distinct codes.
example (a b : ℕ) (h : primeCode ![a, 0, 1] = primeCode ![b, 0, 1]) : a = b :=
  congrFun (primeCode_injective h) 0

/-! ### Runs of two-register programs -/

-- At label `0` drain the second register into the first one, then exit at the label `2`.
private def drain : Program :=
  ⟨Finset.cons (0, .jz 1 2, 1) {(1, .inc 0, 0)} (by simp), by simp⟩

example (m : ℕ) : HaltsAt drain (config 2 m 0) (config 2 m 0) :=
  ⟨.refl, normal_step_iff.2 fun x ↦ by simp [drain, config]⟩

-- The label `1` has an instruction, so no run ends there.
example (a : Configuration) (m n : ℕ) : ¬HaltsAt drain a (config 1 m n) := fun h ↦
  normal_step_iff.1 h.2 (.inc 0, 0) (by simp [drain, config])

-- A run has at most one end.
example (m n : ℕ) (b : Configuration) (h : HaltsAt drain (config 2 m n) b) : b = config 2 m n :=
  h.unique ⟨.refl, normal_step_iff.2 fun x ↦ by simp [drain, config]⟩

/-! ### A program with three registers -/

-- Add register `2` to register `0`: test register `2` at the label `0`, and exit at the label `2`.
private def add : RegisterProgram 3 :=
  ⟨Finset.cons (0, .jz 2 2, 1) {(1, .inc 0, 0)} (by simp), by simp⟩

private theorem reaches_add (b : ℕ) : ∀ c a,
    ReflTransGen (RegisterStep add) (0, ![a, b, c]) (2, ![a + c, b, 0])
  | 0, a => .single (Or.inr ⟨2, 1, 2, by simp [add], by simp⟩)
  | c + 1, a => by
    have h := reaches_add b c (a + 1)
    rw [Nat.add_right_comm] at h
    refine .head (b := (1, ![a, b, c])) (Or.inr ⟨2, 1, 2, by simp [add], ?_⟩)
      (.head (Or.inl ⟨0, 0, by simp [add], ?_⟩) h)
    · simp only [Matrix.cons_val, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      congr 1
      funext i
      fin_cases i <;> rfl
    · congr 1
      funext i
      fin_cases i <;> rfl

private theorem normal_add (c : Fin 3 → ℕ) : Normal (RegisterStep add) (2, c) := by
  rintro ⟨_, ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩⟩ <;> simp [add] at h

-- The simulating program takes `2 ^ a * 3 ^ b * 5 ^ c` to `2 ^ (a + c) * 3 ^ b`, and nowhere else.
example : ∃ (P : Program) (h : ℕ), ∀ a b c d,
    HaltsAt P (config 0 (2 ^ a * 3 ^ b * 5 ^ c) 0) d ↔ d = config h (2 ^ (a + c) * 3 ^ b) 0 := by
  obtain ⟨P, σ, h0, -, hP⟩ := exists_twoRegister_simulation add
  refine ⟨P, σ 2, fun a b c d ↦ ?_⟩
  have h := ((hP 0 ![a, b, c]).2 _).2 ⟨2, _, ⟨reaches_add b c a, normal_add _⟩, rfl⟩
  simp only [h0, primeCode_three, Matrix.cons_val, pow_zero, mul_one] at h
  exact ⟨fun hd ↦ hd.unique h, fun hd ↦ hd ▸ h⟩

/-! ### A program that never halts -/

private def forever : RegisterProgram 1 := ⟨{(0, .inc 0, 0)}, by simp⟩

example : ∃ P : Program, ∀ n, ¬Halts P (config 0 (2 ^ n) 0) := by
  obtain ⟨P, σ, h0, -, hP⟩ := exists_twoRegister_simulation forever
  refine ⟨P, fun n ⟨d, hd⟩ ↦ ?_⟩
  have h2 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_count Nat.prime_two
  have hn : primeCode (fun _ : Fin 1 ↦ n) = 2 ^ n := by simp [primeCode, h2]
  obtain ⟨s, c, ⟨hr, hs⟩, -⟩ := ((hP 0 fun _ ↦ n).2 d).1 (by rwa [h0, hn])
  have h : s = 0 := by
    suffices ∀ x, ReflTransGen (RegisterStep forever) (0, fun _ ↦ n) x → x.1 = 0 from this _ hr
    intro x hx
    induction hx with
    | refl => rfl
    | tail _ h _ => rcases h with ⟨_, _, h, rfl⟩ | ⟨_, _, _, h, _⟩ <;> simp_all [forever]
  subst h
  exact hs ⟨_, Or.inl ⟨0, 0, by simp [forever], rfl⟩⟩

end CSLibExtTest.TheoryOfComputation.TwoCounterSimulation
