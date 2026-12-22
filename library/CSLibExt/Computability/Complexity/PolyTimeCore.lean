/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.TuringMachine.Composition
public import MathlibExt.Computability.TuringMachine.Iteration
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
public import CSLibExt.Computability.Complexity.EncodingConverters
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.Fold
import MathlibExt.Computability.TuringMachine.Recursive.BitsVal
import Mathlib.Tactic.Ring

/-!
# Core polynomial-time combinators for `TM2ComputableInPolyTime`

A compositional core of polynomial-time building blocks for
`MetaMathlibExt.ComplexityTheory.IsPolyTime` over canonical `BitstringEncoding` types:

* `isPolyTime_id`, `isPolyTime_const`, `isPolyTime_fst`, `isPolyTime_snd`, `isPolyTime_dup`,
  `isPolyTime_prodMap`, `isPolyTime_pair`, `isPolyTime_cond`, `isPolyTime_ite`, `isPolyTime_beq`;
* `isPolyTime_cons`, `isPolyTime_isEmpty`, `isPolyTime_tail`, `isPolyTime_headD`,
  `isPolyTime_append`;
* `isPolyTime_encodeNatBits`, `bitsToNat` (abbreviating `MetaMathlibExt.TM2Recursive.bitsVal`),
  `isPolyTime_bitsToNat`;
* `isPolyTime_iterate_poly` (generalizing `TM2Iteration` to arbitrary polynomial intermediate
  length bounds) and `isPolyTime_foldl_poly`.

Most of them restate results of `CSLibExt.Computability.Complexity.PolyTime` and
`CSLibExt.Computability.Complexity.PolynomialEncoding` under one set of names. Machines are built
here for `isPolyTime_beq`, for `isPolyTime_headD` with a default that is part of the input, and for
`isPolyTime_bitsToNat`; `isPolyTime_foldl_poly` follows from the bounded iteration.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeCore

open Turing Function MetaMathlibExt MetaMathlibExt.BitstringEncoding
  MetaMathlibExt.ComplexityTheory MetaMathlibExt.TM2Program
  MetaMathlibExt.TM2Composition MetaMathlibExt.TM2Iteration

/-! ### Encoding lemmas -/

theorem bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := PolyTime.bitEncode_pair a b

theorem bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := PolyTime.bitEncode_nil

theorem bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l :=
  DenseSAT.Converter.bitEncode_cons a l

theorem bitEncode_append {α : Type} [BitstringEncoding α] (l₁ l₂ : List α) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := PolyTime.bitEncode_append l₁ l₂

theorem bitEncode_bool (b : Bool) : bitEncode b = [b] := PolyTime.bitEncode_bool b

theorem bitEncode_injective {α : Type} [BitstringEncoding α] :
    Injective (bitEncode (α := α)) := fun a b h => by
  have h' : bitDecode (α := α) (bitEncode a) = bitDecode (α := α) (bitEncode b) :=
    congrArg (bitDecode (α := α)) h
  simpa using h'

theorem length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length :=
  PolyTime.len_pair a b

theorem length_bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    (bitEncode (a :: l)).length = 2 * (bitEncode a).length + 1 + (bitEncode l).length :=
  PolyTime.len_cons a l

theorem length_le_length_bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    l.length ≤ (bitEncode l).length := PolyTime.length_le_len l

theorem length_bitEncode_list_bool (l : List Bool) :
    (bitEncode l).length = 3 * l.length := PolyTime.len_bits l

/-! ### Helper for constructing `TM2ComputableInPolyTime` on `Bool` alphabets -/

private theorem map_cast_symm {γ : Type} (h : γ = Bool) (l : List Bool) :
    l.map (Equiv.cast h).invFun = h ▸ l := by
  subst h; simp

private theorem mkBoolPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (M : FinTM2) (hK0 : M.Γ M.k₀ = Bool) (hK1 : M.Γ M.k₁ = Bool)
    (T : Polynomial ℕ)
    (hrun : ∀ a : α, ∃ s ≤ T.eval (bitEncode a).length,
      TM2Program.Run M.m s
        (initList M (hK0 ▸ bitEncode a))
        (haltList M (hK1 ▸ bitEncode (f a)))) :
    IsPolyTime f := by
  refine ⟨{
    tm := M
    inputAlphabet := Equiv.cast hK0
    outputAlphabet := Equiv.cast hK1
    time := T
    outputsFun := fun a => Classical.choice <| by
      obtain ⟨s, hs, hr⟩ := hrun a
      refine ⟨{ steps := s, evals_in_steps := ?_, steps_le_m := hs }⟩
      change (flip bind (TM2.step M.m))^[s]
          (some (initList M ((bitEncode a).map (Equiv.cast hK0).invFun))) =
        Option.map (haltList M) (some ((bitEncode (f a)).map (Equiv.cast hK1).invFun))
      rw [map_cast_symm hK0, map_cast_symm hK1]
      exact hr }⟩

/-! ### Identity and constant -/

/-- **Identity is polynomial-time.** -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) := PolyTime.polyId

/-- **Constant functions are polynomial-time.** -/
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := PolyTime.const c

/-! ### Shared three-stack and four-stack layouts -/

namespace ThreeStk

private inductive Stk | inp | out | buf deriving DecidableEq
private instance : Fintype Stk :=
  ⟨⟨↑[Stk.inp, .out, .buf], by decide⟩, fun k => by cases k <;> decide⟩

private def stk (i o b : List Bool) : Stk → List Bool
  | .inp => i
  | .out => o
  | .buf => b

@[simp] private theorem update_inp (i o b l : List Bool) :
    update (stk i o b) .inp l = stk l o b := by funext k; cases k <;> rfl

@[simp] private theorem update_out (i o b l : List Bool) :
    update (stk i o b) .out l = stk i l b := by funext k; cases k <;> rfl

@[simp] private theorem update_buf (i o b l : List Bool) :
    update (stk i o b) .buf l = stk i o l := by funext k; cases k <;> rfl

end ThreeStk

namespace FourStk

private inductive Stk | inp | out | s1 | s2 deriving DecidableEq
private instance : Fintype Stk :=
  ⟨⟨↑[Stk.inp, .out, .s1, .s2], by decide⟩, fun k => by cases k <;> decide⟩

private def stk (i o a b : List Bool) : Stk → List Bool
  | .inp => i
  | .out => o
  | .s1 => a
  | .s2 => b

@[simp] private theorem update_inp (i o a b l : List Bool) :
    update (stk i o a b) .inp l = stk l o a b := by funext k; cases k <;> rfl

@[simp] private theorem update_out (i o a b l : List Bool) :
    update (stk i o a b) .out l = stk i l a b := by funext k; cases k <;> rfl

@[simp] private theorem update_s1 (i o a b l : List Bool) :
    update (stk i o a b) .s1 l = stk i o l b := by funext k; cases k <;> rfl

@[simp] private theorem update_s2 (i o a b l : List Bool) :
    update (stk i o a b) .s2 l = stk i o a l := by funext k; cases k <;> rfl

end FourStk

/-! ### Pair projections (`fst`, `snd`) and duplication (`dup`) -/

/-- **First projection is polynomial-time.** -/
theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := PolyTime.fst

/-- **Second projection is polynomial-time.** -/
theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := PolyTime.snd

/-- **Duplication `a ↦ (a, a)` is polynomial-time.** -/
theorem isPolyTime_dup {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun a : α => (a, a)) := PolyTime.pair PolyTime.polyId PolyTime.polyId

/-! ### Product map `Prod.map f g` and pairing -/

/-- **Product map `Prod.map f g` is polynomial-time.** -/
theorem isPolyTime_prodMap {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] [BitstringEncoding δ] {f : α → γ} {g : β → δ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (Prod.map f g) :=
  PolyTime.pair (PolyTime.fst.comp hf) (PolyTime.snd.comp hg)

/-- **Pairing `x ↦ (f x, g x)` is polynomial-time.** -/
theorem isPolyTime_pair {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) := PolyTime.pair hf hg

/-! ### Conditional (`cond`, `ite`) and equality (`beq`) -/

/-- **Conditional branch `(b, (x, y)) ↦ if b then x else y` is polynomial-time.** -/
theorem isPolyTime_cond {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : Bool × (α × α) => if p.1 then p.2.1 else p.2.2) :=
  PolyTime.ite PolyTime.fst (PolyTime.snd.comp PolyTime.fst) (PolyTime.snd.comp PolyTime.snd)

/-- **If-then-else of polynomial-time functions is polynomial-time.** -/
theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) := PolyTime.ite hc ht he

namespace BeqTM

open FourStk

private inductive Lab | read1 | read2 | cmp | clear1 | clear2 deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.read1, .read2, .cmp, .clear1, .clear2], by decide⟩, fun l => by cases l <;> decide⟩

private abbrev St := Option Bool × Option Bool

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab St
  | .read1 =>
      .pop .inp (fun _ o => (o, none)) <| .branch (fun s => s.1 == some true)
        (.pop .inp (fun _ o => (o, none)) <| .push .s1 (fun s => s.1.getD false) <|
          .goto fun _ => .read1)
        (.load (fun _ => (none, none)) <| .goto fun _ => .read2)
  | .read2 =>
      .pop .inp (fun _ o => (o, none)) <| .branch (fun s => s.1.isSome)
        (.push .s2 (fun s => s.1.getD false) <| .goto fun _ => .read2)
        (.load (fun _ => (none, none)) <| .goto fun _ => .cmp)
  | .cmp =>
      .pop .s1 (fun _ o => (o, none)) <| .pop .s2 (fun s o => (s.1, o)) <|
        .branch (fun s => s.1 == s.2)
          (.branch (fun s => s.1.isNone)
            (.load (fun _ => (none, none)) <| .push .out (fun _ => true) <| .halt)
            (.load (fun _ => (none, none)) <| .goto fun _ => .cmp))
          (.load (fun _ => (none, none)) <| .goto fun _ => .clear1)
  | .clear1 =>
      .pop .s1 (fun _ o => (o, none)) <| .branch (fun s => s.1.isSome)
        (.goto fun _ => .clear1)
        (.load (fun _ => (none, none)) <| .goto fun _ => .clear2)
  | .clear2 =>
      .pop .s2 (fun _ o => (o, none)) <| .branch (fun s => s.1.isSome)
        (.goto fun _ => .clear2)
        (.load (fun _ => (none, none)) <| .push .out (fun _ => false) <| .halt)

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .read1
  σ := St
  initialState := (none, none)
  Γk₀Fin := inferInstance
  m := prog

private theorem read1_run (x : List Bool) :
    ∀ (rest a b : List Bool) (v : St),
      Run prog (x.length + 1) ⟨some .read1, v, stk (delimit x ++ rest) [] a b⟩
        ⟨some .read2, (none, none), stk rest [] (x.reverse ++ a) b⟩ := by
  induction x with
  | nil => intro rest a b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest a b v
      have h := ih rest (c :: a) b (some c, none)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) h

private theorem read2_run (x : List Bool) :
    ∀ (a b : List Bool) (v : St),
      Run prog (x.length + 1) ⟨some .read2, v, stk x [] a b⟩
        ⟨some .cmp, (none, none), stk [] [] a (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro a b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro a b v
      have h := ih a (c :: b) (some c, none)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem clear1_run (a : List Bool) :
    ∀ (b : List Bool) (v : St),
      Run prog (a.length + 1) ⟨some .clear1, v, stk [] [] a b⟩
        ⟨some .clear2, (none, none), stk [] [] [] b⟩ := by
  induction a with
  | nil => intro b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c a ih =>
      intro b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih b (some c, none))

private theorem clear2_run (b : List Bool) :
    ∀ (v : St),
      Run prog (b.length + 1) ⟨some .clear2, v, stk [] [] [] b⟩
        ⟨none, (none, none), stk [] [false] [] []⟩ := by
  induction b with
  | nil => intro v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih (some c, none))

private theorem cmp_run (a : List Bool) :
    ∀ (b : List Bool),
      ∃ s ≤ a.length + b.length + 3,
        Run prog s ⟨some .cmp, (none, none), stk [] [] a b⟩
          ⟨none, (none, none), stk [] [decide (a = b)] [] []⟩ := by
  induction a with
  | nil =>
      intro b
      cases b with
      | nil =>
          exact ⟨1, by omega, Run.single (by simp [prog, TM2.stepAux, stk])⟩
      | cons d b =>
          have h0 : Run prog 1 ⟨some .cmp, (none, none), stk [] [] [] (d :: b)⟩
              ⟨some .clear1, (none, none), stk [] [] [] b⟩ :=
            Run.single (by simp [prog, TM2.stepAux, stk])
          have h1 := clear1_run [] b (none, none)
          have h2 := clear2_run b (none, none)
          exact ⟨1 + 1 + (b.length + 1), by simp; omega, (h0.trans h1).trans h2⟩
  | cons c a ih =>
      intro b
      cases b with
      | nil =>
          have h0 : Run prog 1 ⟨some .cmp, (none, none), stk [] [] (c :: a) []⟩
              ⟨some .clear1, (none, none), stk [] [] a []⟩ :=
            Run.single (by simp [prog, TM2.stepAux, stk])
          have h1 := clear1_run a [] (none, none)
          have h2 := clear2_run [] (none, none)
          exact ⟨1 + (a.length + 1) + 1, by simp; omega, (h0.trans h1).trans h2⟩
      | cons d b =>
          by_cases hcd : c = d
          · subst hcd
            obtain ⟨s, hs, hr⟩ := ih b
            have h0 : Run prog 1 ⟨some .cmp, (none, none), stk [] [] (c :: a) (c :: b)⟩
                ⟨some .cmp, (none, none), stk [] [] a b⟩ :=
              Run.single (by simp [prog, TM2.stepAux, stk])
            refine ⟨1 + s, by simp; omega, ?_⟩
            simpa only [List.cons.injEq, true_and] using h0.trans hr
          · have hne : (some c == some d) = false := by simp [beq_eq_false_iff_ne, hcd]
            have h0 : Run prog 1 ⟨some .cmp, (none, none), stk [] [] (c :: a) (d :: b)⟩
                ⟨some .clear1, (none, none), stk [] [] a b⟩ :=
              Run.single (by simp [prog, TM2.stepAux, stk, hne])
            have h1 := clear1_run a b (none, none)
            have h2 := clear2_run b (none, none)
            refine ⟨1 + (a.length + 1) + (b.length + 1), by simp; omega, ?_⟩
            have hdec : decide (c :: a = d :: b) = false := by simp [hcd]
            rw [hdec]
            exact (h0.trans h1).trans h2

end BeqTM

/-- **Decidable equality on any canonical bitstring-encoded type is polynomial-time.** -/
theorem isPolyTime_beq {α : Type} [DecidableEq α] [BitstringEncoding α] :
    IsPolyTime (fun p : α × α => decide (p.1 = p.2)) := by
  refine mkBoolPolyTime BeqTM.tm rfl rfl
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 5) fun ⟨a, b⟩ => ?_
  have h1 := BeqTM.read1_run (bitEncode a) (bitEncode b) [] [] (none, none)
  have h2 := BeqTM.read2_run (bitEncode b) (bitEncode a).reverse [] (none, none)
  simp only [List.append_nil] at h1 h2
  obtain ⟨s, hs, h3⟩ := BeqTM.cmp_run (bitEncode a).reverse (bitEncode b).reverse
  have heq : decide ((bitEncode a).reverse = (bitEncode b).reverse) = decide (a = b) := by
    simp only [List.reverse_inj, bitEncode_injective.eq_iff]
  rw [heq] at h3
  have hlen := length_bitEncode_pair a b
  simp only [List.length_reverse] at hs
  have hinit : initList BeqTM.tm (bitEncode (a, b)) =
      ⟨some .read1, (none, none),
        FourStk.stk (delimit (bitEncode a) ++ bitEncode b) [] [] []⟩ := by
    simp only [initList, BeqTM.tm, bitEncode_pair]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList BeqTM.tm (bitEncode (decide (a = b))) =
      ⟨none, (none, none), FourStk.stk [] [decide (a = b)] [] []⟩ := by
    simp only [haltList, BeqTM.tm, bitEncode_bool]; congr 1; funext k; cases k <;> rfl
  have hrun := (h1.trans h2).trans h3
  erw [← hinit, ← hhalt] at hrun
  exact ⟨_, by simp; omega, hrun⟩

/-! ### List primitives (`cons`, `isEmpty`, `tail`, `headD`, `append`) -/

/-- **List `cons` is polynomial-time (bit-identical to pair encoding).** -/
theorem isPolyTime_cons {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : α × List α => p.1 :: p.2) := PolyTime.cons

/-- **`List.isEmpty` is polynomial-time.** -/
theorem isPolyTime_isEmpty {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun l : List α => l.isEmpty) := PolyTime.isEmpty

/-- **`List.tail` is polynomial-time.** -/
theorem isPolyTime_tail {α : Type} [BitstringEncoding α] :
    IsPolyTime (List.tail : List α → List α) := PolyTime.tail

namespace HeadDTM

open FourStk

private inductive Lab | readL | checkL | readD | emitS2 | revL | dropD | unDel | clearS2 | emitS1
  deriving DecidableEq

private instance : Fintype Lab :=
  ⟨⟨↑[Lab.readL, .checkL, .readD, .emitS2, .revL, .dropD, .unDel, .clearS2, .emitS1], by decide⟩,
    fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .readL =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .push .s1 (fun o => o.getD false) <| .goto fun _ => .readL)
        (.load (fun _ => none) <| .goto fun _ => .checkL)
  | .checkL =>
      .peek .s1 (fun _ o => o) <| .branch Option.isSome
        (.load (fun _ => none) <| .goto fun _ => .revL)
        (.load (fun _ => none) <| .goto fun _ => .readD)
  | .readD =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .s2 (fun o => o.getD false) <| .goto fun _ => .readD)
        (.goto fun _ => .emitS2)
  | .emitS2 =>
      .pop .s2 (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emitS2)
        .halt
  | .revL =>
      .pop .s1 (fun _ o => o) <| .branch Option.isSome
        (.push .s2 (fun o => o.getD false) <| .goto fun _ => .revL)
        (.goto fun _ => .dropD)
  | .dropD =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.goto fun _ => .dropD)
        (.goto fun _ => .unDel)
  | .unDel =>
      .pop .s2 (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .s2 (fun _ o => o) <| .push .s1 (fun o => o.getD false) <| .goto fun _ => .unDel)
        (.load (fun _ => none) <| .goto fun _ => .clearS2)
  | .clearS2 =>
      .pop .s2 (fun _ o => o) <| .branch Option.isSome
        (.goto fun _ => .clearS2)
        (.goto fun _ => .emitS1)
  | .emitS1 =>
      .pop .s1 (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emitS1)
        .halt

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .readL
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem readL_run (x : List Bool) :
    ∀ (rest a b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .readL, v, stk (delimit x ++ rest) [] a b⟩
        ⟨some .checkL, none, stk rest [] (x.reverse ++ a) b⟩ := by
  induction x with
  | nil => intro rest a b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest a b v
      have h := ih rest (c :: a) b (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) h

private theorem readD_run (x : List Bool) :
    ∀ (b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .readD, v, stk x [] [] b⟩
        ⟨some .emitS2, none, stk [] [] [] (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro b v
      have h := ih (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem emitS2_run (b : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .emitS2, v, stk [] o [] b⟩
        ⟨none, none, stk [] (b.reverse ++ o) [] []⟩ := by
  induction b with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro o v
      have h := ih (c :: o) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem revL_run (a : List Bool) :
    ∀ (i b : List Bool) (v : Option Bool),
      Run prog (a.length + 1) ⟨some .revL, v, stk i [] a b⟩
        ⟨some .dropD, none, stk i [] [] (a.reverse ++ b)⟩ := by
  induction a with
  | nil => intro i b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c a ih =>
      intro i b v
      have h := ih i (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem dropD_run (x : List Bool) :
    ∀ (b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .dropD, v, stk x [] [] b⟩
        ⟨some .unDel, none, stk [] [] [] b⟩ := by
  induction x with
  | nil => intro b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih b (some c))

private theorem unDel_run (x : List Bool) :
    ∀ (rest a : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .unDel, v, stk [] [] a (delimit x ++ rest)⟩
        ⟨some .clearS2, none, stk [] [] (x.reverse ++ a) rest⟩ := by
  induction x with
  | nil => intro rest a v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest a v
      have h := ih rest (c :: a) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) h

private theorem clearS2_run (b : List Bool) :
    ∀ (a : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .clearS2, v, stk [] [] a b⟩
        ⟨some .emitS1, none, stk [] [] a []⟩ := by
  induction b with
  | nil => intro a v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro a v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih a (some c))

private theorem emitS1_run (a : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (a.length + 1) ⟨some .emitS1, v, stk [] o a []⟩
        ⟨none, none, stk [] (a.reverse ++ o) [] []⟩ := by
  induction a with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c a ih =>
      intro o v
      have h := ih (c :: o) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

end HeadDTM

/-- **`List.headD` is polynomial-time.** -/
theorem isPolyTime_headD {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × α => p.1.headD p.2) := by
  refine mkBoolPolyTime HeadDTM.tm rfl rfl
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 8) fun ⟨l, d⟩ => ?_
  have h1 := HeadDTM.readL_run (bitEncode l) (bitEncode d) [] [] none
  simp only [List.append_nil] at h1
  have hlen := length_bitEncode_pair l d
  have hinit : initList HeadDTM.tm (bitEncode (l, d)) =
      ⟨some .readL, none, FourStk.stk (delimit (bitEncode l) ++ bitEncode d) [] [] []⟩ := by
    simp only [initList, HeadDTM.tm, bitEncode_pair]; congr 1; funext k; cases k <;> rfl
  cases l with
  | nil =>
      have hchk : Run HeadDTM.prog 1
          ⟨some .checkL, none, FourStk.stk (bitEncode d) [] [] []⟩
          ⟨some .readD, none, FourStk.stk (bitEncode d) [] [] []⟩ :=
        Run.single (by simp [HeadDTM.prog, TM2.stepAux, FourStk.stk])
      have h2 := HeadDTM.readD_run (bitEncode d) [] none
      have h3 := HeadDTM.emitS2_run (bitEncode d).reverse [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
      have hhalt : haltList HeadDTM.tm (bitEncode d) =
          ⟨none, none, FourStk.stk [] (bitEncode d) [] []⟩ := by
        simp only [haltList, HeadDTM.tm]; congr 1; funext k; cases k <;> rfl
      simp only [bitEncode_nil, List.reverse_nil] at h1
      have hrun := ((h1.trans hchk).trans h2).trans h3
      rw [bitEncode_nil] at hinit
      erw [← hinit, ← hhalt] at hrun
      simp only [List.headD_nil]
      refine ⟨_, ?_, hrun⟩; simp; omega
  | cons a rest =>
      have hne : (bitEncode (a :: rest)).reverse.head?.isSome = true := by
        have h := length_bitEncode_cons a rest
        cases hrev : (bitEncode (a :: rest)).reverse with
        | nil =>
            have : (bitEncode (a :: rest)).length = 0 := by
              simpa [List.length_reverse] using congrArg List.length hrev
            omega
        | cons _ _ => rfl
      have hchk : Run HeadDTM.prog 1
          ⟨some .checkL, none, FourStk.stk (bitEncode d) [] (bitEncode (a :: rest)).reverse []⟩
          ⟨some .revL, none, FourStk.stk (bitEncode d) [] (bitEncode (a :: rest)).reverse []⟩ :=
        Run.single (by simp only [HeadDTM.prog, TM2.stepAux, FourStk.stk, hne, Bool.cond_true])
      have h2 := HeadDTM.revL_run (bitEncode (a :: rest)).reverse (bitEncode d) [] none
      have h3 := HeadDTM.dropD_run (bitEncode d) (bitEncode (a :: rest)) none
      have h4 := HeadDTM.unDel_run (bitEncode a) (bitEncode rest) [] none
      have h5 := HeadDTM.clearS2_run (bitEncode rest) (bitEncode a).reverse none
      have h6 := HeadDTM.emitS1_run (bitEncode a).reverse [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3 h4 h5 h6
      have h2' : Run HeadDTM.prog ((bitEncode (a :: rest)).length + 1)
          ⟨some .revL, none, FourStk.stk (bitEncode d) [] (bitEncode (a :: rest)).reverse []⟩
          ⟨some .dropD, none, FourStk.stk (bitEncode d) [] [] (bitEncode (a :: rest))⟩ := h2
      have h3' : Run HeadDTM.prog ((bitEncode d).length + 1)
          ⟨some .dropD, none, FourStk.stk (bitEncode d) [] [] (bitEncode (a :: rest))⟩
          ⟨some .unDel, none,
            FourStk.stk [] [] [] (delimit (bitEncode a) ++ bitEncode rest)⟩ := by
        simpa only [bitEncode_cons] using h3
      have hlen_cons := length_bitEncode_cons a rest
      have hhalt : haltList HeadDTM.tm (bitEncode a) =
          ⟨none, none, FourStk.stk [] (bitEncode a) [] []⟩ := by
        simp only [haltList, HeadDTM.tm]; congr 1; funext k; cases k <;> rfl
      have hrun := (((((h1.trans hchk).trans h2').trans h3').trans h4).trans h5).trans h6
      erw [← hinit, ← hhalt] at hrun
      simp only [List.headD_cons]
      refine ⟨_, ?_, hrun⟩; simp; omega

/-- **`List.append` is polynomial-time.** -/
theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := PolynomialEncoding.isPolyTime_list_append

/-! ### Natural-number bit conversion (`encodeNatBits` and `bitsToNat`) -/

/-- **Converting a natural number to its binary bit list (`Computability.encodeNat`) is
polynomial-time.** -/
theorem isPolyTime_encodeNatBits : IsPolyTime (fun n : ℕ => Computability.encodeNat n) :=
  PolyTime.natBits

/-- **Least-significant-bit-first binary decoding of a bit list to `ℕ`.**
Abbreviates `MetaMathlibExt.TM2Recursive.bitsVal`. -/
abbrev bitsToNat : List Bool → ℕ := MetaMathlibExt.TM2Recursive.bitsVal

@[simp] theorem bitsToNat_nil : bitsToNat [] = 0 := TM2Recursive.bitsVal_nil

@[simp] theorem bitsToNat_cons (b : Bool) (l : List Bool) :
    bitsToNat (b :: l) = 2 * bitsToNat l + if b then 1 else 0 := by
  rw [bitsToNat, TM2Recursive.bitsVal_cons, add_comm]
  cases b <;> rfl

/-- **`bitsToNat` inverts `Computability.encodeNat`.** -/
@[simp] theorem bitsToNat_encodeNat (n : ℕ) : bitsToNat (Computability.encodeNat n) = n :=
  MetaMathlibExt.TM2Recursive.bitsVal_encodeNat n

private theorem encodeNat_two_mul_succ (k : ℕ) :
    Computability.encodeNat (2 * (k + 1)) = false :: Computability.encodeNat (k + 1) := by
  have hpos : ∃ p : PosNum, ((k + 1 : ℕ) : Num) = Num.pos p := by
    cases h : ((k + 1 : ℕ) : Num) with
    | zero =>
        have := congrArg (fun x : Num => (x : ℕ)) h
        simp at this
    | pos p => exact ⟨p, rfl⟩
  obtain ⟨p, hp⟩ := hpos
  have hpval : (p : ℕ) = k + 1 := by
    have := congrArg (fun x : Num => (x : ℕ)) hp
    simpa using this.symm
  have h2 : ((2 * (k + 1) : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
    have hcast : ((Num.pos (PosNum.bit0 p) : Num) : ℕ) = 2 * (k + 1) := by
      simp [PosNum.cast_bit0, hpval]; omega
    rw [← hcast, Num.of_to_nat]
  simp only [Computability.encodeNat, h2, hp, Computability.encodeNum, Computability.encodePosNum]

private theorem encodeNat_two_mul_add_one (n : ℕ) :
    Computability.encodeNat (2 * n + 1) = true :: Computability.encodeNat n := by
  cases n with
  | zero => rfl
  | succ k =>
      have hpos : ∃ p : PosNum, ((k + 1 : ℕ) : Num) = Num.pos p := by
        cases h : ((k + 1 : ℕ) : Num) with
        | zero =>
            have := congrArg (fun x : Num => (x : ℕ)) h
            simp at this
        | pos p => exact ⟨p, rfl⟩
      obtain ⟨p, hp⟩ := hpos
      have hpval : (p : ℕ) = k + 1 := by
        have := congrArg (fun x : Num => (x : ℕ)) hp
        simpa using this.symm
      have h2 : ((2 * (k + 1) + 1 : ℕ) : Num) = Num.pos (PosNum.bit1 p) := by
        have hcast : ((Num.pos (PosNum.bit1 p) : Num) : ℕ) = 2 * (k + 1) + 1 := by
          simp [PosNum.cast_bit1, hpval]; omega
        rw [← hcast, Num.of_to_nat]
      simp only [Computability.encodeNat, h2, hp, Computability.encodeNum,
        Computability.encodePosNum]

private theorem dropWhile_append_false_of_eq_nil (xs : List Bool)
    (h : xs.dropWhile (fun x => !x) = []) : (xs ++ [false]).dropWhile (fun x => !x) = [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      cases y with
      | false =>
          simp only [List.cons_append, List.dropWhile_cons, Bool.not_false, ite_true] at h ⊢
          exact ih h
      | true => simp at h

private theorem dropWhile_append_of_ne_nil (xs ys : List Bool)
    (h : xs.dropWhile (fun x => !x) ≠ []) :
    (xs ++ ys).dropWhile (fun x => !x) = xs.dropWhile (fun x => !x) ++ ys := by
  induction xs with
  | nil => simp at h
  | cons y zs ih =>
      cases y with
      | false =>
          simp only [List.cons_append, List.dropWhile_cons, Bool.not_false, ite_true] at h ⊢
          exact ih h
      | true => simp

private theorem dropWhile_append_true (xs : List Bool) :
    (xs ++ [true]).dropWhile (fun x => !x) = xs.dropWhile (fun x => !x) ++ [true] := by
  induction xs with
  | nil => simp
  | cons y zs ih =>
      cases y with
      | false =>
          simp only [List.cons_append, List.dropWhile_cons, Bool.not_false, ite_true]
          exact ih
      | true => simp

private theorem encodeNat_bitsToNat (l : List Bool) :
    Computability.encodeNat (bitsToNat l) = (l.reverse.dropWhile (fun b => !b)).reverse := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      cases b with
      | false =>
          simp only [bitsToNat_cons, Bool.false_eq_true, ite_false, Nat.add_zero]
          cases hval : bitsToNat l with
          | zero =>
              have hempty : l.reverse.dropWhile (fun x => !x) = [] := by
                have : (l.reverse.dropWhile (fun x => !x)).reverse = [] := by
                  rw [← ih, hval]; rfl
                simpa using congrArg List.reverse this
              simp [List.reverse_cons, dropWhile_append_false_of_eq_nil _ hempty]
              rfl
          | succ k =>
              have hne : l.reverse.dropWhile (fun x => !x) ≠ [] := by
                intro hempty
                have : Computability.encodeNat (k + 1) = [] := by
                  rw [← hval, ih, hempty]; rfl
                have hlen := MetaMathlibExt.BinaryNatEncoding.length_encodeNat (k + 1)
                rw [this] at hlen
                have hpos : 0 < (k + 1).size := Nat.size_pos.mpr (Nat.succ_pos k)
                simp at hlen; omega
              rw [encodeNat_two_mul_succ, ← hval, ih, List.reverse_cons,
                dropWhile_append_of_ne_nil _ _ hne, List.reverse_append, List.reverse_singleton,
                List.singleton_append]
      | true =>
          simp only [bitsToNat_cons, ite_true]
          rw [encodeNat_two_mul_add_one, ih, List.reverse_cons, dropWhile_append_true,
            List.reverse_append, List.reverse_singleton, List.singleton_append]

namespace DecodeNatTM

open ThreeStk

private inductive Lab | read | strip | emit deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.read, .strip, .emit], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .read =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.pop .inp (fun _ o => o) <| .pop .inp (fun s _ => s) <|
          .push .buf (fun o => o.getD false) <| .goto fun _ => .read)
        (.goto fun _ => .strip)
  | .strip =>
      .peek .buf (fun _ o => o) <| .branch (fun o => o == some false)
        (.pop .buf (fun _ _ => none) <| .goto fun _ => .strip)
        (.load (fun _ => none) <| .goto fun _ => .emit)
  | .emit =>
      .pop .buf (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emit)
        .halt

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .read
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem read_run (l : List Bool) :
    ∀ (b : List Bool) (v : Option Bool),
      Run prog (l.length + 1) ⟨some .read, v, stk (bitEncode l) [] b⟩
        ⟨some .strip, none, stk [] [] (l.reverse ++ b)⟩ := by
  induction l with
  | nil => intro b v; exact Run.single (by simp [prog, TM2.stepAux, bitEncode_nil, stk])
  | cons c l ih =>
      intro b v
      have h := ih (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, bitEncode_cons, bitEncode_bool, delimit, stk]

private theorem strip_run (b : List Bool) :
    ∀ (v : Option Bool),
      ∃ s ≤ b.length + 1,
        Run prog s ⟨some .strip, v, stk [] [] b⟩
          ⟨some .emit, none, stk [] [] (b.dropWhile (fun x => !x))⟩ := by
  induction b with
  | nil => intro v; exact ⟨1, by omega, Run.single (by simp [prog, TM2.stepAux, stk])⟩
  | cons c b ih =>
      intro v
      cases c with
      | false =>
          obtain ⟨s, hs, hr⟩ := ih none
          refine ⟨1 + s, by simp; omega, ?_⟩
          have h0 : Run prog 1 ⟨some .strip, v, stk [] [] (false :: b)⟩
              ⟨some .strip, none, stk [] [] b⟩ :=
            Run.single (by simp [prog, TM2.stepAux, stk])
          simpa [List.dropWhile_cons] using h0.trans hr
      | true =>
          exact ⟨1, by simp, Run.single (by simp [prog, TM2.stepAux, stk])⟩

private theorem emit_run (b : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .emit, v, stk [] o b⟩
        ⟨none, none, stk [] (b.reverse ++ o) []⟩ := by
  induction b with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro o v
      have h := ih (c :: o) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

end DecodeNatTM

/-- **`bitsToNat` is polynomial-time.** -/
theorem isPolyTime_bitsToNat : IsPolyTime bitsToNat := by
  refine mkBoolPolyTime DecodeNatTM.tm rfl rfl
    (Polynomial.X + Polynomial.C 3) fun l => ?_
  have h1 := DecodeNatTM.read_run l [] none
  simp only [List.append_nil] at h1
  obtain ⟨s2, hs2, h2⟩ := DecodeNatTM.strip_run l.reverse none
  have h3 := DecodeNatTM.emit_run (l.reverse.dropWhile (fun x => !x)) [] none
  simp only [List.append_nil] at h3
  have hlen_drop : (l.reverse.dropWhile (fun x => !x)).length ≤ l.length := by
    have := List.Sublist.length_le (List.dropWhile_sublist (l := l.reverse) (p := fun x => !x))
    simpa using this
  have hlen_enc := length_bitEncode_list_bool l
  simp only [List.length_reverse] at hs2
  have hinit : initList DecodeNatTM.tm (bitEncode l) =
      ⟨some .read, none, ThreeStk.stk (bitEncode l) [] []⟩ := by
    simp only [initList, DecodeNatTM.tm]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList DecodeNatTM.tm (bitEncode (bitsToNat l)) =
      ⟨none, none, ThreeStk.stk [] (l.reverse.dropWhile (fun x => !x)).reverse []⟩ := by
    simp only [haltList, DecodeNatTM.tm,
      MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, encodeNat_bitsToNat]
    congr 1; funext k; cases k <;> rfl
  have hrun := (h1.trans h2).trans h3
  erw [← hinit, ← hhalt] at hrun
  exact ⟨_, by simp; omega, hrun⟩

/-! ### Polynomial-bounded iteration and `List.foldl` -/

/-- **Bounded iteration with a polynomial intermediate length bound is polynomial-time.**
Generalizes `MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate` from an additive step bound to
any polynomial bound `L` on the encoding lengths of `f^[i] b` for `i ≤ (bitEncode b).length + 1`. -/
theorem isPolyTime_iterate_poly {β : Type} [BitstringEncoding β] {f : β → β}
    (hf : IsPolyTime f) (L : Polynomial ℕ)
    (hL : ∀ (b : β) (i : ℕ), i ≤ (bitEncode b).length + 1 →
      (bitEncode (f^[i] b)).length ≤ L.eval (bitEncode b).length) :
    IsPolyTime (fun b => f^[(bitEncode b).length + 1] b) := hf.iterate_of_length_bound L hL

private def foldStep {σ α : Type} (step : σ × α → σ) : σ × List α → σ × List α
  | (s, []) => (s, [])
  | (s, a :: rest) => (step (s, a), rest)

private theorem foldStep_iterate_eq_foldl {σ α : Type} (step : σ × α → σ) :
    ∀ (l : List α) (s : σ) (n : ℕ), l.length ≤ n →
      (foldStep step)^[n] (s, l) = (l.foldl (fun acc a => step (acc, a)) s, []) := by
  intro l
  induction l with
  | nil =>
      intro s n _
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply, foldStep]; exact ih (Nat.zero_le _)
  | cons a rest ih =>
      intro s n hn
      cases n with
      | zero => simp at hn
      | succ n =>
          rw [iterate_succ_apply, foldStep, List.foldl_cons]
          exact ih (step (s, a)) n (by simpa using hn)

private theorem foldStep_iterate_take {σ α : Type} (step : σ × α → σ) :
    ∀ (i : ℕ) (s : σ) (l : List α),
      (foldStep step)^[i] (s, l) =
        ((l.take i).foldl (fun acc a => step (acc, a)) s, l.drop i) := by
  intro i
  induction i with
  | zero => intro s l; simp
  | succ i ih =>
      intro s l
      cases l with
      | nil =>
          rw [iterate_succ_apply, foldStep, ih]
          simp
      | cons a rest =>
          rw [iterate_succ_apply, foldStep, ih]
          simp [List.take_succ_cons, List.drop_succ_cons, List.foldl_cons]

private theorem length_bitEncode_drop_le {α : Type} [BitstringEncoding α] (l : List α) (i : ℕ) :
    (bitEncode (l.drop i)).length ≤ (bitEncode l).length := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
      cases l with
      | nil => simp
      | cons a rest =>
          simp only [List.drop_succ_cons]
          exact (ih rest).trans (by rw [length_bitEncode_cons]; omega)

/-- **Polynomial-time `List.foldl`.** Let `α` be inhabited. Given a polynomial-time step function
`step : σ × α → σ` and a polynomial bound `B` on the intermediate accumulator encoding lengths
during the fold, `fun (s₀, l) => l.foldl (fun acc a => step (acc, a)) s₀` is polynomial-time. -/
theorem isPolyTime_foldl_poly {σ α : Type} [BitstringEncoding σ] [BitstringEncoding α]
    [Inhabited α] {step : σ × α → σ} (hstep : IsPolyTime step) (B : Polynomial ℕ)
    (hB : ∀ (s₀ : σ) (l : List α) (i : ℕ), i ≤ l.length →
      (bitEncode ((l.take i).foldl (fun acc a => step (acc, a)) s₀)).length ≤
        B.eval (bitEncode (s₀, l)).length) :
    IsPolyTime (fun p : σ × List α => p.2.foldl (fun acc a => step (acc, a)) p.1) := by
  have hfoldStep : IsPolyTime (foldStep step) := by
    have h_eq : foldStep step = fun p : σ × List α =>
        if p.2.isEmpty then p
        else (step (p.1, p.2.headD default), p.2.tail) := by
      funext ⟨s, l⟩
      cases l <;> rfl
    rw [h_eq]
    refine isPolyTime_ite
      (isPolyTime_snd.comp isPolyTime_isEmpty)
      isPolyTime_id
      (isPolyTime_pair
        ((isPolyTime_pair isPolyTime_fst
          ((isPolyTime_pair isPolyTime_snd (isPolyTime_const default)).comp isPolyTime_headD)).comp
            hstep)
        (isPolyTime_snd.comp isPolyTime_tail))
  let L : Polynomial ℕ := Polynomial.C 2 * B + Polynomial.X + Polynomial.C 1
  have hiter := isPolyTime_iterate_poly hfoldStep L (fun ⟨s₀, l⟩ i _ => by
    rw [foldStep_iterate_take, length_bitEncode_pair]
    have htake : l.take i = l.take (min i l.length) := by
      by_cases h : i ≤ l.length
      · simp [Nat.min_eq_left h]
      · simp [Nat.min_eq_right (Nat.le_of_not_ge h), List.take_of_length_le (Nat.le_of_not_ge h)]
    have h1 := hB s₀ l (min i l.length) (Nat.min_le_right _ _)
    rw [← htake] at h1
    have h2 : (bitEncode (l.drop i)).length ≤ (bitEncode (s₀, l)).length := by
      have := length_bitEncode_drop_le l i
      have := length_bitEncode_pair s₀ l
      omega
    simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hcomp := hiter.comp isPolyTime_fst
  have hfun : Prod.fst ∘ (fun b : σ × List α => (foldStep step)^[(bitEncode b).length + 1] b) =
      fun p : σ × List α => p.2.foldl (fun acc a => step (acc, a)) p.1 := by
    funext ⟨s₀, l⟩
    simp only [Function.comp_apply]
    have hle : l.length ≤ (bitEncode (s₀, l)).length + 1 := by
      have := length_le_length_bitEncode_list l
      have := length_bitEncode_pair s₀ l
      omega
    rw [foldStep_iterate_eq_foldl step l s₀ _ hle]
  rwa [hfun] at hcomp

end Cslib.Complexity.PolyTimeCore
