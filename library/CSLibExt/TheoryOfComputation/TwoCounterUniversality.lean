/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.TM0Halting
public import CSLibExt.Computability.Machines.Turing.Universal.Code
public import CSLibExt.TheoryOfComputation.TwoCounterSimulation
import CSLibExt.TheoryOfComputation.CounterMachineEquivalence
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Order.Prod.Lex.Basic

/-!
# Two-counter machines are universal

A two-counter machine is a two-register Minsky program, started at the label `0`. This file proves
that two-counter machines simulate Turing machines and compute every partial recursive function,
with the value `x` given as `2 ^ x`, and that their halting problem is undecidable.

## Main definitions

* `Cslib.Decidability.CounterInstr.instPrimcodable`,
  `Cslib.Decidability.Minsky.instPrimcodableProgram`: codes of instructions and of two-register
  programs. A program is coded by its table, the list of its instructions in increasing order of
  their labels (`Cslib.Decidability.Minsky.IsTable`, `Cslib.Decidability.Minsky.equivTable`).

## Main results

* `Cslib.Decidability.Minsky.twoCounterMachines_universal`: the universality of two-counter machines
  and the undecidability of their halting problem from zero counters.
* `Cslib.Decidability.Minsky.manyOneReducible_halts`: every recursively enumerable predicate is
  many-one reducible to halting of two-counter machines from zero counters.

## Implementation notes

* Turing machines are given by the codes of
  `CSLibExt/Computability/Machines/Turing/Universal/Code.lean`, which are their transition tables.
  `Cslib.Turing.Universal.Code.exists_code` finds such a code for every single-tape machine with
  finitely many states and a finite alphabet of at least three symbols.
* The simulation of Turing machines is stated as a computable map from their codes to two-register
  programs. For a single Turing machine, a program that halts if and only if it does always exists,
  because some programs halt and others do not.
* `Cslib.Decidability.Minsky.primrec_equivTable` reads a program from its code, and
  `Cslib.Decidability.Minsky.primrec_equivTable_symm` makes computable maps to programs.

## References

* M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967.
* M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of
  Turing machines", *Annals of Mathematics* 74(3):437–455, 1961.
-/

set_option autoImplicit false

namespace Cslib.Decidability

open Relation

/-! ### Partial recursive functions on counter machines -/

section Search

open Cslib.CounterMachineEquivalenceWanted
open Nat.Partrec (Code)

-- One step of a counter machine that has not halted.
private def ListStep (prog : List CounterInstr) (a b : CounterState) : Prop :=
  a.pc < prog.length ∧ b = counterStep prog a

private theorem normal_listStep_iff {prog : List CounterInstr} {a : CounterState} :
    Normal (ListStep prog) a ↔ prog.length ≤ a.pc :=
  ⟨fun h ↦ not_lt.1 fun h' ↦ h ⟨_, h', rfl⟩, fun h ⟨_, h', _⟩ ↦ absurd h' (not_lt.2 h)⟩

private theorem reaches_counterExecN (prog : List CounterInstr) (a : CounterState) :
    ∀ t, ReflTransGen (ListStep prog) a (counterExecN prog t a)
  | 0 => .refl
  | t + 1 => by
    have h := reaches_counterExecN prog a t
    rw [counterExecN_add]
    by_cases hp : prog.length ≤ (counterExecN prog t a).pc
    · rwa [show counterExecN prog 1 (counterExecN prog t a) = counterExecN prog t a from
        counterStep_sticky hp]
    · exact h.tail ⟨not_le.1 hp, rfl⟩

private theorem exec_clear (r : ℕ) : ∀ (k : ℕ) (R : ℕ → ℕ), R r = k →
    Exec (.loop r (.dec r)) R (Function.update R r 0)
  | 0, R, h => by
    rw [← h, Function.update_eq_self]
    exact .loopDone h
  | k + 1, R, h => by
    have h' := exec_clear r k (Function.update R r (R r - 1)) (by simp [h])
    rw [Function.update_idem] at h'
    exact .loopStep (by omega) (.dec r R) h'

-- Run `c`, then clear the registers `1, …, n`.
private def thenClear (c : Cmd) : ℕ → Cmd
  | 0 => c
  | n + 1 => .seq (thenClear c n) (.loop (n + 1) (.dec (n + 1)))

private theorem exec_thenClear {c : Cmd} {R S : ℕ → ℕ} (h : Exec c R S) :
    ∀ n, Exec (thenClear c n) R fun i ↦ if 1 ≤ i ∧ i ≤ n then 0 else S i
  | 0 => by
    have hS : (fun i ↦ if 1 ≤ i ∧ i ≤ 0 then 0 else S i) = S :=
      funext fun i ↦ ite_eq_right (by omega)
    rwa [hS]
  | n + 1 => by
    have h' := (exec_thenClear h n).seq (exec_clear (n + 1) _ _ rfl)
    have hS : Function.update (fun i ↦ if 1 ≤ i ∧ i ≤ n then 0 else S i) (n + 1) 0 =
        fun i ↦ if 1 ≤ i ∧ i ≤ n + 1 then 0 else S i := by
      funext i
      by_cases hi : i = n + 1
      · simp [hi]
      · rw [Function.update_of_ne hi]
        exact if_congr (by omega) rfl rfl
    rwa [hS] at h'

-- Run `cT`; if register `2` then holds `0`, run `cE`, and otherwise increment register `1` and
-- start again. Register `z` is meant to hold `0`.
private def search (z : ℕ) (cT cE : Cmd) : List CounterInstr :=
  Cmd.compile z cT 0 ++ [.jz 2 (cT.len + 3), .inc 1, .jz z 0] ++ Cmd.compile z cE (cT.len + 3)

variable {z : ℕ} {cT cE : Cmd}

private theorem length_search : (search z cT cE).length = cT.len + 3 + cE.len := by
  simp only [search, List.length_append, Cmd.length_compile, List.length_cons, List.length_nil]

private theorem getElem?_search {i : ℕ} (hi : i < 3) : (search z cT cE)[cT.len + i]? =
    [CounterInstr.jz 2 (cT.len + 3), .inc 1, .jz z 0][i]? := by
  rw [search, List.getElem?_append_left (by simp [Cmd.length_compile, hi]),
    List.getElem?_append_right (by simp [Cmd.length_compile]), Cmd.length_compile,
    Nat.add_sub_cancel_left]

private theorem reaches_search_test {R S : ℕ → ℕ} (h : Exec cT R S) (hz : cT.bound ≤ z)
    (h0 : R z = 0) : ReflTransGen (ListStep (search z cT cE)) ⟨0, R⟩ ⟨cT.len, S⟩ := by
  obtain ⟨t, ht⟩ := h.run (o := 0) (prog := search z cT cE) hz h0 fun i hi ↦ by
    rw [Nat.zero_add, search, List.append_assoc,
      List.getElem?_append_left (by rwa [Cmd.length_compile])]
  have := reaches_counterExecN (search z cT cE) ⟨0, R⟩ t
  rwa [ht, Nat.zero_add] at this

private theorem reaches_search_out {S S' : ℕ → ℕ} (h : Exec cE S S') (hz : cE.bound ≤ z)
    (h0 : S z = 0) (h2 : S 2 = 0) : ReflTransGen (ListStep (search z cT cE))
      ⟨cT.len, S⟩ ⟨(search z cT cE).length, S'⟩ := by
  obtain ⟨t, ht⟩ := h.run (o := cT.len + 3) (prog := search z cT cE) hz h0 fun i _ ↦ by
    rw [search, List.getElem?_append_right (by simp [Cmd.length_compile])]
    simp [Cmd.length_compile]
  have := reaches_counterExecN (search z cT cE) ⟨cT.len + 3, S⟩ t
  rw [ht, ← length_search (z := z)] at this
  have hm := getElem?_search (z := z) (cT := cT) (cE := cE) (i := 0) (by omega)
  refine .head ⟨by simp only [length_search]; omega, ?_⟩ this
  simp only [Nat.add_zero, List.getElem?_cons_zero] at hm
  simp [counterStep, hm, h2]

private theorem reaches_search_next {S : ℕ → ℕ} (h0 : S z = 0) (h1 : z ≠ 1) (h2 : S 2 ≠ 0) :
    TransGen (ListStep (search z cT cE)) ⟨cT.len, S⟩ ⟨0, Function.update S 1 (S 1 + 1)⟩ := by
  have hm₀ := getElem?_search (z := z) (cT := cT) (cE := cE) (i := 0) (by omega)
  have hm₁ := getElem?_search (z := z) (cT := cT) (cE := cE) (i := 1) (by omega)
  have hm₂ := getElem?_search (z := z) (cT := cT) (cE := cE) (i := 2) (by omega)
  simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at hm₀ hm₁ hm₂
  have hl := length_search (z := z) (cT := cT) (cE := cE)
  refine .head (b := ⟨cT.len + 1, S⟩) ⟨by simp only [hl]; omega, by simp [counterStep, hm₀, h2]⟩ ?_
  refine .head (b := ⟨cT.len + 2, Function.update S 1 (S 1 + 1)⟩)
    ⟨by simp only [hl]; omega, by simp [counterStep, hm₁]⟩ ?_
  exact .single ⟨by simp only [hl]; omega,
    by simp [counterStep, hm₂, Function.update_of_ne h1, h0]⟩

-- Every partial recursive function is computed by a counter machine, which halts exactly where
-- the function is defined, with the value in register `0` and `0` in all others. The machine looks
-- for a number `k` of steps in which a code `c` of the function halts on `x`. The test for `k` and
-- the value are primitive recursive, so structured programs compute them.
private theorem exists_list_of_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ prog : List CounterInstr, ∀ x b,
      ReflTransGen (ListStep prog) (counterInit [x]) b ∧ Normal (ListStep prog) b ↔
        ∃ y ∈ f x, b = ⟨prog.length, (counterInit [y]).regs⟩ := by
  obtain ⟨c, rfl⟩ := Code.exists_code.1 hf
  have hv : Primrec fun v : List.Vector ℕ 2 ↦ Code.evaln (v.get 1) c (v.get 0) :=
    Code.primrec_evaln.comp (((Primrec.vector_get.comp .id (.const 1)).pair (.const c)).pair
      (Primrec.vector_get.comp .id (.const 0)))
  have hg : Nat.Primrec' fun v : List.Vector ℕ 2 ↦
      bif (Code.evaln (v.get 1) c (v.get 0)).isSome then 0 else 1 :=
    .of_prim (.cond (Primrec.option_isSome.comp hv) (.const 0) (.const 1))
  have hh : Nat.Primrec' fun v : List.Vector ℕ 2 ↦
      (Code.evaln (v.get 1) c (v.get 0)).getD 0 :=
    .of_prim (Primrec.option_getD.comp hv (.const 0))
  obtain ⟨cT, hT⟩ := computes_of_primrec' hg ![0, 1] 2 3 (by decide) (by decide)
  obtain ⟨cU, hU⟩ := computes_of_primrec' hh ![0, 1] 0 2 (by decide) (by decide)
  let B := cT.bound + cU.bound + 3
  let cE := thenClear cU B
  let z := cT.bound + cE.bound + 3
  let prog := search z cT cE
  -- the registers at the head of the loop: `x` in register `0` and `k` in register `1`
  let Q (x k : ℕ) (R : ℕ → ℕ) : Prop := R 0 = x ∧ R 1 = k ∧ ∀ i, cT.bound + 3 ≤ i → R i = 0
  -- one evaluation of the test
  have test : ∀ {x k R}, Q x k R → ∃ S, ReflTransGen (ListStep prog) ⟨0, R⟩ ⟨cT.len, S⟩ ∧
      S 2 = (bif (Code.evaln k c x).isSome then 0 else 1) ∧ Q x k S := by
    rintro x k R ⟨h0, h1, hR⟩
    obtain ⟨S, hS, h2, hj⟩ := hT R _ (Part.mem_some _)
    refine ⟨S, reaches_search_test hS (by omega) (hR _ (by omega)), ?_,
      by rw [hj 0 (by omega) (by omega), h0], by rw [hj 1 (by omega) (by omega), h1],
      fun i hi ↦ by rw [hS.eq_of_bound_le (by omega), hR i hi]⟩
    rw [h2]
    simp [h0, h1]
  -- the test fails: back to the head of the loop
  have next : ∀ {x k R}, Q x k R → Code.evaln k c x = none →
      ∃ R', TransGen (ListStep prog) ⟨0, R⟩ ⟨0, R'⟩ ∧ Q x (k + 1) R' := by
    intro x k R hR hk
    obtain ⟨S, hS, h2, h0, h1, hz⟩ := test hR
    refine ⟨_, .trans_right hS (reaches_search_next (hz _ (by omega)) (by omega) ?_), ?_, ?_,
      fun i hi ↦ ?_⟩
    · simp [h2, hk]
    · simp [h0]
    · simp [h1]
    · rw [Function.update_of_ne (by omega), hz i hi]
  -- the test succeeds: the value is computed and the other registers are cleared
  have out : ∀ {x k R y}, Q x k R → Code.evaln k c x = some y →
      ReflTransGen (ListStep prog) ⟨0, R⟩ ⟨prog.length, (counterInit [y]).regs⟩ := by
    intro x k R y hR hk
    obtain ⟨S, hS, h2, h0, h1, hz⟩ := test hR
    obtain ⟨S', hS', h0', -⟩ := hU S _ (Part.mem_some _)
    have hE := exec_thenClear hS' B
    have hfin : (fun i ↦ if 1 ≤ i ∧ i ≤ B then 0 else S' i) = (counterInit [y]).regs := by
      funext i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [h0', h0, h1, hk, counterInit]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        by_cases hj : j + 1 ≤ B
        · simp [hj, counterInit]
        · rw [ite_eq_right (by omega), hS'.eq_of_bound_le (by omega), hz _ (by omega)]
          simp [counterInit]
    rw [hfin] at hE
    exact hS.trans (reaches_search_out hE (by omega) (hz _ (by omega)) (by simp [h2, hk]))
  have init : ∀ x, Q x 0 (counterInit [x]).regs := fun x ↦ ⟨rfl, rfl, fun i hi ↦ by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp [counterInit]⟩
  have head : ∀ x k, (∀ j < k, Code.evaln j c x = none) →
      ∃ R, ReflTransGen (ListStep prog) (counterInit [x]) ⟨0, R⟩ ∧ Q x k R := by
    intro x k
    induction k with
    | zero => exact fun _ ↦ ⟨_, .refl, init x⟩
    | succ k ih =>
      intro hk
      obtain ⟨R, hR, hQ⟩ := ih fun j hj ↦ hk j (by omega)
      obtain ⟨R', hR', hQ'⟩ := next hQ (hk k (by omega))
      exact ⟨R', hR.trans hR'.to_reflTransGen, hQ'⟩
  have defined : ∀ x y, y ∈ c.eval x →
      ReflTransGen (ListStep prog) (counterInit [x]) ⟨prog.length, (counterInit [y]).regs⟩ ∧
        Normal (ListStep prog) ⟨prog.length, (counterInit [y]).regs⟩ := by
    classical
    intro x y hy
    have hex : ∃ k, Code.evaln k c x ≠ none := by
      obtain ⟨k, hk⟩ := Code.evaln_complete.1 hy
      exact ⟨k, by rw [hk]; exact Option.some_ne_none _⟩
    obtain ⟨R, hR, hQ⟩ := head x (Nat.find hex) fun j hj ↦ not_not.1 (Nat.find_min hex hj)
    obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 (Nat.find_spec hex)
    obtain rfl := Part.mem_unique hy (Code.evaln_sound hy')
    exact ⟨hR.trans (out hQ hy'), normal_listStep_iff.2 le_rfl⟩
  have hu : Relator.RightUnique (ListStep prog) := fun _ _ _ h h' ↦ h.2.trans h'.2.symm
  refine ⟨prog, fun x b ↦ ⟨fun hb ↦ ?_, ?_⟩⟩
  · by_cases hx : (c.eval x).Dom
    · obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hx
      exact ⟨y, hy, Minsky.Internal.ends_unique hu hb (defined x y hy)⟩
    · -- the run visits the head of the loop again and again
      have hnone : ∀ k, Code.evaln k c x = none := fun k ↦ Option.eq_none_iff_forall_not_mem.2
        fun y hy ↦ hx (Part.dom_iff_mem.2 ⟨y, Code.evaln_sound hy⟩)
      let A := {a : CounterState // a.pc = 0 ∧ ∃ k, Q x k a.regs}
      have hA : ∀ a : A, ∃ b : A, TransGen (ListStep prog) a.1 b.1 := by
        rintro ⟨⟨s, R⟩, hs, k, hR⟩
        obtain rfl : s = 0 := hs
        obtain ⟨R', hR', hQ'⟩ := next hR (hnone k)
        exact ⟨⟨_, rfl, k + 1, hQ'⟩, hR'⟩
      obtain ⟨a, ⟨-, ha⟩, -⟩ := (Minsky.Internal.ends_iff (α := A)
        (r := fun a b ↦ TransGen (ListStep prog) a.1 b.1) hu (fun _ _ h ↦ h)
        (fun a ha ↦ absurd (hA a) ha) (a := ⟨counterInit [x], rfl, 0, init x⟩)).1 hb
      exact absurd (hA a) ha
  · rintro ⟨y, hy, rfl⟩
    exact defined x y hy

end Search

namespace Minsky

open Internal

/-! ### From a list of instructions to a program with labelled successors -/

section List

open Cslib.CounterMachineEquivalenceWanted (instrReg regBound instrReg_lt)

-- The instruction `s` of a list gets the label `2 * s`. Only a zero test needs a second one: it
-- decrements a positive register, and the label `2 * s + 1` increments it again.
private def listCode (prog : List CounterInstr) (l : ℕ) : Option (CounterInstr × ℕ) :=
  prog[l / 2]?.bind fun i ↦ match i, l % 2 with
    | .inc r, 0 => some (.inc r, 2 * (l / 2 + 1))
    | .dec r, 0 => some (.jz r (2 * (l / 2 + 1)), 2 * (l / 2 + 1))
    | .jz r q, 0 => some (.jz r (2 * q), l + 1)
    | .jz r _, 1 => some (.inc r, 2 * (l / 2 + 1))
    | _, _ => none

private theorem exists_listProgram (prog : List CounterInstr) :
    ∃ M : RegisterProgram (regBound prog), ∀ l x, (l, x) ∈ M.val ↔ listCode prog l = some x := by
  refine exists_registerProgram ((Set.finite_Iio (2 * prog.length)).subset fun l hl ↦ ?_)
    fun l x h ↦ ?_
  · by_contra h
    rw [Set.mem_Iio] at h
    exact hl (by rw [listCode, List.getElem?_eq_none (by omega), Option.bind_none])
  · obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.1 h
    have hr := instrReg_lt (List.mem_of_getElem? hi)
    split at h <;> cases h <;> exact hr

-- The configuration that represents a state of the list.
private def rep (k : ℕ) (a : CounterState) : ℕ × (Fin k → ℕ) := (2 * a.pc, fun i ↦ a.regs i)

private theorem update_restrict {k r : ℕ} (hr : r < k) (R : ℕ → ℕ) (v : ℕ) :
    (fun i : Fin k ↦ Function.update R r v i) =
      Function.update (fun i : Fin k ↦ R i) ⟨r, hr⟩ v := by
  funext i
  simp only [Function.update_apply, Fin.ext_iff]

private theorem reaches_of_listStep {prog : List CounterInstr} {M : RegisterProgram (regBound prog)}
    (hM : ∀ l x, (l, x) ∈ M.val ↔ listCode prog l = some x) {a b : CounterState}
    (h : ListStep prog a b) : TransGen (RegisterStep M) (rep _ a) (rep _ b) := by
  obtain ⟨s, R⟩ := a
  obtain ⟨hs, rfl⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, prog[s]? = some i := ⟨_, List.getElem?_eq_getElem hs⟩
  have hr := instrReg_lt (List.mem_of_getElem? hi)
  have h₀ : 2 * s / 2 = s := Nat.mul_div_cancel_left s Nat.two_pos
  have h₁ : (2 * s + 1) / 2 = s := by omega
  have h₂ : (2 * s + 1) % 2 = 1 := by omega
  cases i with
  | inc r =>
    replace hr : r < regBound prog := hr
    have hm : (2 * s, .inc r, 2 * (s + 1)) ∈ M.val :=
      (hM _ _).2 (by simp [listCode, hi, h₀])
    refine .single (Or.inl ⟨⟨r, hr⟩, _, hm, ?_⟩)
    simp only [rep, counterStep, hi, update_restrict hr]
  | dec r =>
    replace hr : r < regBound prog := hr
    have hm : (2 * s, .jz r (2 * (s + 1)), 2 * (s + 1)) ∈ M.val :=
      (hM _ _).2 (by simp [listCode, hi, h₀])
    refine .single (Or.inr ⟨⟨r, hr⟩, _, _, hm, ?_⟩)
    simp only [rep, counterStep, hi, update_restrict hr]
    by_cases h : R r = 0
    · rw [Function.update_eq_self_iff.2 (by simp [h])]
      exact (ite_eq_left h).symm
    · exact (ite_eq_right h).symm
  | jz r q =>
    have hm : (2 * s, .jz r (2 * q), 2 * s + 1) ∈ M.val :=
      (hM _ _).2 (by simp [listCode, hi, h₀])
    have hm' : (2 * s + 1, .inc r, 2 * (s + 1)) ∈ M.val :=
      (hM _ _).2 (by simp [listCode, hi, h₁, h₂])
    by_cases h : R r = 0
    · refine .single (Or.inr ⟨⟨r, hr⟩, _, _, hm, ?_⟩)
      simp only [rep, counterStep, hi, h, ↓reduceIte]
    · refine .head (Or.inr ⟨⟨r, hr⟩, _, _, hm, rfl⟩)
        (.single (Or.inl ⟨⟨r, hr⟩, 2 * (s + 1), ?_, ?_⟩))
      · simpa only [rep, h, ↓reduceIte] using hm'
      · simp [rep, counterStep, hi, h, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

private theorem normal_of_listStep {prog : List CounterInstr} {M : RegisterProgram (regBound prog)}
    (hM : ∀ l x, (l, x) ∈ M.val ↔ listCode prog l = some x) {a : CounterState}
    (h : Normal (ListStep prog) a) : Normal (RegisterStep M) (rep _ a) := by
  rw [normal_registerStep_iff]
  intro x hx
  have hx := (hM _ _).1 hx
  rw [listCode, List.getElem?_eq_none] at hx
  · cases hx
  · have := normal_listStep_iff.1 h
    simp only [rep]
    omega

private theorem primeCode_counterInit {k : ℕ} (hk : 0 < k) (x : ℕ) :
    primeCode (fun i : Fin k ↦ (counterInit [x]).regs i) = 2 ^ x := by
  rw [primeCode, Finset.prod_eq_single ⟨0, hk⟩]
  · simp [counterInit, Nat.nth_prime_zero_eq_two]
  · intro i _ hi
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero fun h ↦ hi (Fin.ext h)
    simp [counterInit, hj]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

-- Every partial recursive function is computed by a program with two registers.
private theorem exists_program_of_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ (P : Program) (h : ℕ), ∀ x c, HaltsAt P (config 0 (2 ^ x) 0) c ↔
      ∃ y ∈ f x, c = config h (2 ^ y) 0 := by
  obtain ⟨prog, hprog⟩ := exists_list_of_partrec hf
  obtain ⟨M, hM⟩ := exists_listProgram prog
  obtain ⟨P, σ, h0, -, hP⟩ := exists_twoRegister_simulation M
  let e (a : CounterState) : Configuration :=
    config (σ (2 * a.pc)) (primeCode fun i : Fin (regBound prog) ↦ a.regs i) 0
  have hk : 0 < regBound prog := Nat.succ_pos _
  have he (s x : ℕ) : e ⟨s, (counterInit [x]).regs⟩ = config (σ (2 * s)) (2 ^ x) 0 := by
    simp only [e, primeCode_counterInit hk]
  have hs (a b) (h : ListStep prog a b) : TransGen (Step P) (e a) (e b) :=
    (reaches_of_listStep hM h).lift' (fun a ↦ config (σ a.1) (primeCode a.2) 0)
      fun a b h ↦ (hP a.1 a.2).1 b.1 b.2 h
  have hn (a) (h : Normal (ListStep prog) a) : Normal (Step P) (e a) :=
    (((hP _ _).2 _).2 ⟨_, _, ⟨.refl, normal_of_listStep hM h⟩, rfl⟩).2
  refine ⟨P, σ (2 * prog.length), fun x c ↦ ?_⟩
  have key := ends_iff (rightUnique_step P) hs hn (a := counterInit [x]) (c := c)
  rw [show e (counterInit [x]) = config 0 (2 ^ x) 0 from (he 0 x).trans (by rw [h0])] at key
  refine key.trans ?_
  simp only [hprog]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, he _ y⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, (he _ y).symm⟩

end List

end Minsky

@[expose] public section

/-! ### Codes of programs -/

/-- **Counter-machine instructions as elements of a disjoint union.** The counter-machine
instructions correspond bijectively to the elements of the disjoint union
$\mathbb{N} \sqcup \mathbb{N} \sqcup \mathbb{N}^2$. Incrementing register $r$ corresponds to $r$ in
the first part, decrementing register $r$ to $r$ in the second part, and jumping to instruction $q$
if register $r$ is zero to $(r, q)$ in the third part.

Source: introduced here. -/
def CounterInstr.equivSum : CounterInstr ≃ ℕ ⊕ ℕ ⊕ ℕ × ℕ where
  toFun
    | .inc r => .inl r
    | .dec r => .inr (.inl r)
    | .jz r q => .inr (.inr (r, q))
  invFun
    | .inl r => .inc r
    | .inr (.inl r) => .dec r
    | .inr (.inr (r, q)) => .jz r q
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with _ | _ | ⟨_, _⟩ <;> rfl

/-- Counter-machine instructions are coded by natural numbers through
`Cslib.Decidability.CounterInstr.equivSum`. -/
instance CounterInstr.instPrimcodable : Primcodable CounterInstr :=
  Primcodable.ofEquiv _ equivSum

namespace Minsky

open Internal

/-- **Tables of two-register programs.** A table is a finite list of labelled instructions
$(s, i, t)$ whose labels $s$ are strictly increasing, where each instruction $i$ is an increment of
one of the registers $0$ and $1$, or a jump on zero of one of them. No table contains a plain
decrement.

Source: introduced here. -/
def IsTable (l : List (ℕ × CounterInstr × ℕ)) : Prop :=
  (∀ i ∈ l, match i.2.1 with
    | .inc r | .jz r _ => r < 2
    | .dec _ => False) ∧
  l.Pairwise fun i j ↦ i.1 < j.1

-- Instructions are ordered by their labels first.
private def key : ℕ × CounterInstr × ℕ ↪ ℕ ×ₗ ℕ where
  toFun i := toLex (i.1, Encodable.encode i.2)
  inj' _ _ h :=
    have h := Prod.mk.inj (toLex.injective h)
    Prod.ext h.1 (Encodable.encode_injective h.2)

private instance instAntisymmKey : Std.Antisymm (key ⁻¹'o (· ≤ ·)) :=
  (RelEmbedding.preimage key (· ≤ ·)).antisymm

private theorem isTable_sort (P : Program) : IsTable (P.val.sort (key ⁻¹'o (· ≤ ·))) := by
  refine ⟨fun i hi ↦ P.property.1 i ((Finset.mem_sort _).1 hi), ?_⟩
  refine ((P.val.pairwise_sort (key ⁻¹'o (· ≤ ·))).and (P.val.sort_nodup _)).imp_of_mem
    fun {i j} hi hj h ↦ ?_
  rcases Prod.Lex.le_iff.1 h.1 with h' | ⟨h', -⟩
  · exact h'
  · exact absurd (P.property.2 i ((Finset.mem_sort _).1 hi) j ((Finset.mem_sort _).1 hj) h') h.2

private def ofTable (l : {l : List (ℕ × CounterInstr × ℕ) // IsTable l}) : Program :=
  ⟨⟨l.val, l.property.2.imp fun h e ↦ h.ne (congrArg Prod.fst e)⟩, l.property.1, by
    have : Std.Symm fun i j : ℕ × CounterInstr × ℕ ↦ i.1 ≠ j.1 := ⟨fun _ _ h ↦ h.symm⟩
    intro i hi j hj hij
    by_contra hne
    exact (l.property.2.imp fun h ↦ h.ne).forall hi hj hne hij⟩

/-- **Two-register programs correspond to their tables.** The table of a two-register program $P$ is
the list of the instructions of $P$ in increasing order of their labels. This is a bijection between
the two-register programs and the tables; the program of a table is the set of its entries.

Source: introduced here. -/
@[no_expose]
def equivTable : Program ≃ {l : List (ℕ × CounterInstr × ℕ) // IsTable l} where
  toFun P := ⟨P.val.sort (key ⁻¹'o (· ≤ ·)), isTable_sort P⟩
  invFun := ofTable
  left_inv _ := Subtype.ext (Finset.ext fun _ ↦ Finset.mem_sort _)
  right_inv l := Subtype.ext <|
    List.Perm.eq_of_pairwise (fun _ _ _ _ h h' ↦ absurd h (Nat.lt_asymm h'))
      (isTable_sort (ofTable l)).2 l.property.2
      (Multiset.coe_eq_coe.1 ((ofTable l).val.sort_eq (key ⁻¹'o (· ≤ ·))))

/-- The entries of the table of a two-register program are its instructions. -/
theorem mem_equivTable {P : Program} {i : ℕ × CounterInstr × ℕ} :
    i ∈ (equivTable P).val ↔ i ∈ P.val :=
  Finset.mem_sort _

/-- The instructions of the program of a table are the entries of the table. -/
theorem mem_equivTable_symm {l : {l : List (ℕ × CounterInstr × ℕ) // IsTable l}}
    {i : ℕ × CounterInstr × ℕ} : i ∈ (equivTable.symm l).val ↔ i ∈ l.val :=
  Iff.rfl

private theorem primrecPred_isTable : PrimrecPred IsTable := by
  refine PrimrecPred.and (PrimrecPred.forall_mem_list ?_) ?_
  · have h : Primrec fun i : ℕ × CounterInstr × ℕ ↦
        (Sum.casesOn (CounterInstr.equivSum i.2.1) (fun r ↦ decide (r < 2))
          fun x ↦ Sum.casesOn x (fun _ ↦ false) fun q : ℕ × ℕ ↦ decide (q.1 < 2) : Bool) :=
      .sumCasesOn (Primrec.of_equiv.comp (.comp .fst .snd))
        (Primrec.nat_lt.comp .snd (.const 2)).decide
        (.sumCasesOn .snd (.const false) (Primrec.nat_lt.comp (.comp .fst .snd) (.const 2)).decide)
    refine (Primrec.eq.comp h (.const true)).of_eq fun i ↦ ?_
    obtain ⟨s, _ | _ | _, t⟩ := i <;> simp [CounterInstr.equivSum]
  · have hlt : PrimrecRel fun i j : ℕ × CounterInstr × ℕ ↦ i.1 < j.1 :=
      Primrec.nat_lt.comp (.comp .fst .fst) (.comp .fst .snd)
    have hd : Primrec fun p : (ℕ × CounterInstr × ℕ) × List (ℕ × CounterInstr × ℕ) × Bool ↦
        decide (∀ j ∈ p.2.1, p.1.1 < j.1) && p.2.2 :=
      Primrec.and.comp (hlt.swap.forall_mem_list.comp (.comp .fst .snd) .fst).decide
        (.comp .snd .snd)
    refine (Primrec.eq.comp (Primrec.list_rec .id (.const true) (hd.comp₂ .right))
      (.const true)).of_eq fun l ↦ ?_
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [id_eq, Bool.and_eq_true, decide_eq_true_eq, List.pairwise_cons] at ih ⊢
      rw [ih]

private instance instDecidablePredIsTable : DecidablePred IsTable := fun l ↦
  have : DecidablePred fun i : ℕ × CounterInstr × ℕ ↦ match i.2.1 with
    | .inc r | .jz r _ => r < 2
    | .dec _ => False := fun i ↦ by
    obtain ⟨_, _ | _ | _, _⟩ := i <;> dsimp only <;> infer_instance
  instDecidableAnd

/-- Two-register programs are coded by natural numbers through their tables
(`Cslib.Decidability.Minsky.equivTable`), as lists of triples. -/
@[no_expose]
instance instPrimcodableProgram : Primcodable Program :=
  letI := Primcodable.subtype primrecPred_isTable
  Primcodable.ofEquiv _ equivTable

/-- **The table of a program is computable from its code.** The map that sends a two-register
program to its table, the list of its instructions in increasing order of their labels, is primitive
recursive.

Source: introduced here. -/
theorem primrec_equivTable : Primrec fun P : Program ↦ (equivTable P).val :=
  letI := Primcodable.subtype primrecPred_isTable
  Primrec.subtype_val.comp (Primrec.of_equiv (e := equivTable))

/-- **Programs with computable tables.** Let $\alpha$ be a type coded by natural numbers and let $f$
be a primitive recursive map that sends every element of $\alpha$ to a table. Then the map that
sends $a \in \alpha$ to the two-register program with the table $f(a)$ is primitive recursive.

Source: introduced here. -/
theorem primrec_equivTable_symm {α : Type*} [Primcodable α]
    {f : α → {l : List (ℕ × CounterInstr × ℕ) // IsTable l}} (hf : Primrec fun a ↦ (f a).val) :
    Primrec fun a ↦ equivTable.symm (f a) :=
  letI := Primcodable.subtype primrecPred_isTable
  (Primrec.of_equiv_symm (e := equivTable)).comp (Primrec.subtype_val_iff.1 hf)

/-! ### Starting from zero registers

A program that first increments register `0` `n` times and then runs `P` halts from zero registers
if and only if `P` halts from `n`, and it is computed from `n`. -/

section Load

-- Add `n` to every label of an instruction.
private def shift (n : ℕ) : ℕ × CounterInstr × ℕ → ℕ × CounterInstr × ℕ
  | (s, .inc r, t) => (n + s, .inc r, n + t)
  | (s, .dec r, t) => (n + s, .dec r, n + t)
  | (s, .jz r t₀, t) => (n + s, .jz r (n + t₀), n + t)

private theorem shift_fst (n : ℕ) (i : ℕ × CounterInstr × ℕ) : (shift n i).1 = n + i.1 := by
  obtain ⟨s, _ | _ | _, t⟩ := i <;> rfl

-- First increment register `0` `n` times, then run the program with the table `l`.
private def load (n : ℕ) (l : List (ℕ × CounterInstr × ℕ)) : List (ℕ × CounterInstr × ℕ) :=
  (List.range n).map (fun i ↦ (i, .inc 0, i + 1)) ++ l.map (shift n)

private theorem isTable_load {l : List (ℕ × CounterInstr × ℕ)} (h : IsTable l) (n : ℕ) :
    IsTable (load n l) := by
  refine ⟨fun i hi ↦ ?_, List.pairwise_append.2 ⟨?_, ?_, fun i hi j hj ↦ ?_⟩⟩
  · rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      exact Nat.two_pos
    · obtain ⟨⟨s, j, t⟩, hj, rfl⟩ := List.mem_map.1 hi
      have := h.1 _ hj
      cases j <;> exact this
  · exact List.pairwise_map.2 List.pairwise_lt_range
  · exact List.pairwise_map.2 (h.2.imp fun h ↦ by rw [shift_fst, shift_fst]; omega)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hj
    rw [shift_fst]
    exact Nat.lt_add_right _ (List.mem_range.1 ha)

private theorem primrec_load (l : List (ℕ × CounterInstr × ℕ)) : Primrec fun n ↦ load n l := by
  have hadd (s : ℕ) : Primrec fun n : ℕ ↦ n + s := Primrec.nat_add.comp .id (.const s)
  refine Primrec.list_append.comp (.list_map .list_range ?_) ?_
  · exact (Primrec.pair .snd (.pair (.const _) (Primrec.succ.comp .snd))).to₂
  · induction l with
    | nil => exact .const []
    | cons i l ih =>
      refine Primrec.list_cons.comp ?_ ih
      obtain ⟨s, r | r | ⟨r, t₀⟩, t⟩ := i
      · exact .pair (hadd s) (.pair (.const _) (hadd t))
      · exact .pair (hadd s) (.pair (.const _) (hadd t))
      · exact .pair (hadd s) (.pair ((Primrec.of_equiv_symm (e := CounterInstr.equivSum)).comp
          (Primrec.sumInr.comp (Primrec.sumInr.comp (.pair (.const r) (hadd t₀))))) (hadd t))

private def loadProgram (n : ℕ) (P : Program) : Program :=
  equivTable.symm ⟨load n (equivTable P).val, isTable_load (equivTable P).property n⟩

private theorem mem_loadProgram {n s : ℕ} {P : Program} {x : CounterInstr × ℕ} :
    (n + s, x) ∈ (loadProgram n P).val ↔ ∃ y, (s, y) ∈ P.val ∧ shift n (s, y) = (n + s, x) := by
  refine mem_equivTable_symm.trans (List.mem_append.trans ?_)
  rw [List.mem_map, List.mem_map]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨⟨s', y⟩, hy, h⟩)
    · have := List.mem_range.1 hj
      have := congrArg Prod.fst h
      dsimp only at this
      omega
    · have := congrArg Prod.fst h
      rw [shift_fst] at this
      obtain rfl : s' = s := Nat.add_left_cancel this
      exact ⟨y, mem_equivTable.1 hy, h⟩
  · rintro ⟨y, hy, h⟩
    exact Or.inr ⟨_, mem_equivTable.2 hy, h⟩

-- The configuration with `n` added to the label.
private def shiftConfig (n : ℕ) (a : Configuration) : Configuration :=
  ⟨⟨n + a.val.pc, a.val.regs⟩, a.property⟩

private theorem step_loadProgram {n : ℕ} {P : Program} {a b : Configuration} (h : Step P a b) :
    Step (loadProgram n P) (shiftConfig n a) (shiftConfig n b) := by
  rcases h with ⟨r, t, hr, h₁, h₂⟩ | ⟨r, t, t₀, hr, h⟩
  · exact Or.inl ⟨r, n + t, mem_loadProgram.2 ⟨_, hr, rfl⟩, congrArg (n + ·) h₁, h₂⟩
  · refine Or.inr ⟨r, n + t, n + t₀, mem_loadProgram.2 ⟨_, hr, rfl⟩, ?_⟩
    change if a.val.regs r = 0 then n + b.val.pc = n + t₀ ∧ _ else n + b.val.pc = n + t ∧ _
    split_ifs at h ⊢
    · exact ⟨congrArg (n + ·) h.1, h.2⟩
    · exact ⟨congrArg (n + ·) h.1, h.2⟩

private theorem halts_loadProgram (n : ℕ) (P : Program) :
    Halts (loadProgram n P) (config 0 0 0) ↔ Halts P (config 0 n 0) := by
  have h : ∀ i ≤ n, ReflTransGen (Step (loadProgram n P)) (config 0 0 0) (config i i 0) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ .refl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).tail (Or.inl ⟨0, i + 1, ?_, rfl, ?_⟩)
      · exact mem_equivTable_symm.2
          (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
      · funext r
        by_cases hr : r = 0 <;> simp [config, hr]
  have key {c} := ends_iff (rightUnique_step (loadProgram n P)) (r := Step P) (e := shiftConfig n)
    (fun a b h ↦ .single (step_loadProgram h)) (fun a ha ↦ normal_step_iff.2 fun x hx ↦ by
      obtain ⟨y, hy, -⟩ := mem_loadProgram.1 hx
      exact normal_step_iff.1 ha y hy) (a := config 0 n 0) (c := c)
  constructor
  · rintro ⟨c, hc, hc'⟩
    have hc : ReflTransGen (Step (loadProgram n P)) (config n n 0) c := by
      rcases ReflTransGen.total_of_right_unique (rightUnique_step _) hc (h n le_rfl) with h | h
      · rw [hc'.reflTransGen_eq h]
      · exact h
    obtain ⟨b, hb, -⟩ := key.1 ⟨hc, hc'⟩
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    obtain ⟨h₁, h₂⟩ := key.2 ⟨b, hb, rfl⟩
    exact ⟨_, (h n le_rfl).trans h₁, h₂⟩

end Load

/-! ### Main results -/

/-- **Halting of two-counter machines is hard for the recursively enumerable predicates.** Let
$\alpha$ be a type coded by natural numbers and let $p$ be a recursively enumerable predicate on
$\alpha$. Then $p$ is many-one reducible to halting from zero counters: some computable map sends
every $a \in \alpha$ to a two-register program that halts, started at the label $0$ with both
registers $0$, if and only if $p(a)$ holds. Programs are coded by the lists of their instructions in
increasing order of their labels.

Source: introduced here, as a form of the universality of two-counter machines of M. L. Minsky,
*Computation: Finite and Infinite Machines*, Prentice-Hall, 1967, and M. L. Minsky, "Recursive
unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of
Mathematics* 74(3):437–455, 1961. -/
theorem manyOneReducible_halts {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    p ≤₀ fun P : Program ↦ Halts P (config 0 0 0) := by
  let f : ℕ →. ℕ := fun n ↦ (Encodable.decode (α := α) n : Part α).bind fun a ↦
    (Part.assert (p a) fun _ ↦ Part.some ()).map fun _ ↦ 0
  have hf : Nat.Partrec f := Partrec.nat_iff.1 <|
    Partrec.bind (Computable.ofOption Computable.decode)
      ((hp.comp Computable.snd).map (Computable.const 0).to₂)
  obtain ⟨P, h, hP⟩ := exists_program_of_partrec hf
  have hpow : Primrec fun a : α ↦ 2 ^ Encodable.encode a :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) .encode
  refine ⟨fun a ↦ loadProgram (2 ^ Encodable.encode a) P,
    (primrec_equivTable_symm ((primrec_load _).comp hpow)).to_comp, fun a ↦ ?_⟩
  refine ((halts_loadProgram _ _).trans ?_).symm
  simp [Halts, hP, f, Encodable.encodek]

/-- **Two-counter machines are universal.** A two-counter machine is a two-register program, started
at the label $0$: a finite set of instructions, at most one for each label, which increment one of
the two counters, or test one of them for zero and otherwise decrement it, and name the labels to go
to. It halts when it reaches a label without an instruction.

1. Some computable map sends every single-tape Turing machine $M$ with finitely many states and
   symbols, given by its transition table, to a two-counter machine that halts, started with both
   counters at $0$, if and only if $M$ halts on the blank tape.
2. For every partial recursive function $f \colon \mathbb{N} \rightharpoonup \mathbb{N}$ there are a
   two-counter machine and a label $h$ such that, for every $x \in \mathbb{N}$, the machine started
   with the counters $(2^x, 0)$ halts if and only if $f(x)$ is defined, and then it halts at the
   label $h$ with the counters $(2^{f(x)}, 0)$.
3. No multi-stack Turing machine decides, given a two-counter machine, whether it halts when it is
   started with both counters at $0$.

Two-counter machines are coded by the lists of their instructions in increasing order of their
labels.

Source: M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967;
M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of
Turing machines", *Annals of Mathematics* 74(3):437–455, 1961; formalized here. -/
theorem twoCounterMachines_universal :
    (∃ F : Cslib.Turing.Universal.Code → Program, Computable F ∧
      ∀ M, Halts (F M) (config 0 0 0) ↔ TM0HaltsOn M.machine []) ∧
    (∀ f : ℕ →. ℕ, Nat.Partrec f → ∃ (P : Program) (h : ℕ), ∀ x c,
      HaltsAt P (config 0 (2 ^ x) 0) c ↔ ∃ y ∈ f x, c = config h (2 ^ y) 0) ∧
    ¬TM2Decidable fun P : Program ↦ Halts P (config 0 0 0) := by
  refine ⟨?_, fun f hf ↦ exists_program_of_partrec hf, fun h ↦ not_tm2Decidable_halting 0
    (tm2Decidable_of_manyOneReducible (manyOneReducible_halts (ComputablePred.halting_problem_re 0))
      h)⟩
  have hp : Partrec fun M : Cslib.Turing.Universal.Code ↦
      Nat.rfind fun T ↦ Part.some (M.evalSteps [] T).isSome :=
    Partrec.rfind (Primrec.option_isSome.comp (Cslib.Turing.Universal.Code.primrec_evalSteps.comp
      (.pair .fst (.pair (.const []) .snd)))).to_comp.partrec
  have hM (M : Cslib.Turing.Universal.Code) :
      (Nat.rfind fun T ↦ Part.some (M.evalSteps [] T).isSome).Dom ↔ TM0HaltsOn M.machine [] := by
    rw [TM0HaltsOn, show ([] : List ℕ) = Cslib.Turing.Universal.input [] from rfl,
      Cslib.Turing.Universal.Code.dom_eval_iff_exists_isSome_evalSteps]
    exact Nat.rfind_dom.trans (by simp)
  obtain ⟨F, hF, h⟩ := manyOneReducible_halts (hp.dom_re.of_eq hM)
  exact ⟨F, hF, fun M ↦ (h M).symm⟩

end Minsky

end

end Cslib.Decidability
