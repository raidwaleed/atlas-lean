/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The part of this file that runs two machines side by side (`PK` to `step_emb₂` in the namespace
`ProdMapTM`) is adapted, with changes, from
`library/MathlibExt/Computability/TuringMachine/Composition.lean`. Changes: four stacks of bits in
place of one scratch stack, labels that split a pair and join the results, a jump to these labels
when a machine halts, and the proofs adapted to this. The notice of that file:

Copyright 2026 Joshua Tan.
Authors: Joshua Tan (original development); ported by Adam Kiezun.

Adapted from `Comp.lean` of `JoshuaTan42/millennium-cook-levin` at commit
`879c4835640119ad009abeb62ebd7a96f87eb9e8`
(<https://github.com/JoshuaTan42/millennium-cook-levin/blob/879c4835640119ad009abeb62ebd7a96f87eb9e8/Comp.lean>),
licensed under the Apache License, Version 2.0
(<https://www.apache.org/licenses/LICENSE-2.0>).
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeCore
import Mathlib.Tactic.Linarith

/-!
# Explicit running times for the core polynomial-time combinators

`CSLibExt.Computability.Complexity.PolyTimeCore` proves that projections, products of maps, choice
and the basic list operations are polynomial-time. This file gives an explicit bound for each of
them, by a stack machine written for that map. Every statement has the form: there is a machine for
the map whose time polynomial is the stated one. By `Turing.TM2ComputableInPolyTime`, that machine,
started on the encoding of any argument, halts with the encoded value after at most as many steps as
the polynomial gives at the length `n` of the encoded argument.

* `exists_fst_time`: `n + 3` steps; `exists_snd_time`: `2 n + 3`; `exists_dup_time`: `3 n + 4`;
* `exists_prodMap_time`: `8 n + 10 + (2 p₁ + 1) t₁(n) + (2 p₂ + 1) t₂(n)` steps for `Prod.map f g`,
  from machines `h₁` for `f` and `h₂` for `g`, with `tᵢ = hᵢ.time` and `pᵢ = pushBound hᵢ.tm`;
* `exists_cond_time`, `exists_tail_time`, `exists_append_time`: `2 n + 4` steps;
* `exists_isEmpty_time`: `n + 2` steps.

These are upper bounds for one machine each, not optimal times. The machine `ConstTM` clears its
input stack and puts a fixed word in front of whatever its output stack holds. For constant maps
alone, `CSLibExt.Logics.Propositional.CookReckhowProperties` has a machine that takes `n + 1` steps.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeCore

open Turing Function MetaMathlibExt MetaMathlibExt.BitstringEncoding
  MetaMathlibExt.ComplexityTheory MetaMathlibExt.TM2Program
  MetaMathlibExt.TM2Composition MetaMathlibExt.TM2Iteration

/-! ### Words and machines on bits -/

private def delimitBody (l : List Bool) : List Bool :=
  l.flatMap fun b => [true, b]

private theorem delimit_eq_body (l : List Bool) :
    delimit l = delimitBody l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, delimitBody, ih]

private theorem delimitBody_append_singleton (r : List Bool) (c : Bool) :
    delimitBody (r ++ [c]) = delimitBody r ++ [true, c] := by
  simp [delimitBody, List.flatMap_append]

/-- The same as the private lemma of `PolyTimeCore`. -/
private theorem map_cast_symm {γ : Type} (h : γ = Bool) (l : List Bool) :
    l.map (Equiv.cast h).invFun = h ▸ l := by
  subst h; simp

/-- `mkBoolPolyTime` with the time bound kept in the statement. -/
private theorem exists_time {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (M : FinTM2) (hK0 : M.Γ M.k₀ = Bool) (hK1 : M.Γ M.k₁ = Bool)
    (T : Polynomial ℕ)
    (hrun : ∀ a : α, ∃ s ≤ T.eval (bitEncode a).length,
      TM2Program.Run M.m s
        (initList M (hK0 ▸ bitEncode a))
        (haltList M (hK1 ▸ bitEncode (f a)))) :
    ∃ h : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := β)) f, h.time = T := by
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
      exact hr }, rfl⟩

/-! ### A constant in front of the output -/

namespace ConstTM

private inductive Stk | inp | out deriving DecidableEq
private instance : Fintype Stk :=
  ⟨⟨↑[Stk.inp, .out], by decide⟩, fun k => by cases k <;> decide⟩

private def stk (i o : List Bool) : Stk → List Bool
  | .inp => i
  | .out => o

@[simp] private theorem update_inp (i o l : List Bool) : update (stk i o) .inp l = stk l o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_out (i o l : List Bool) : update (stk i o) .out l = stk i l := by
  funext k; cases k <;> rfl

private def prog (target : List Bool) : Option (Fin (target.length + 1)) →
    TM2.Stmt (fun _ : Stk => Bool) (Option (Fin (target.length + 1))) Bool
  | none =>
      .pop .inp (fun _ o => o.isSome) <| .branch id
        (.goto fun _ => none)
        (.goto fun _ => some ⟨0, Nat.zero_lt_succ _⟩)
  | some i =>
      if h : i.val < target.length then
        .push .out (fun _ => target[target.length - 1 - i.val]'(by omega))
          (.goto fun _ => some ⟨i.val + 1, by omega⟩)
      else
        .halt

private def tm (target : List Bool) : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Option (Fin (target.length + 1))
  main := none
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstance
  m := prog target

private theorem clear_run (target : List Bool) (x : List Bool) :
    ∀ (o : List Bool) (v : Bool),
      Run (prog target) (x.length + 1) ⟨some none, v, stk x o⟩
        ⟨some (some ⟨0, Nat.zero_lt_succ _⟩), false, stk [] o⟩ := by
  induction x with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons b x ih =>
      intro o v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih o true)

private theorem emit_run (target : List Bool) :
    ∀ (k : ℕ) (hk : k ≤ target.length) (o : List Bool),
      Run (prog target) (target.length - k + 1)
        ⟨some (some ⟨k, by omega⟩), false, stk [] o⟩
        ⟨none, false, stk [] (target.take (target.length - k) ++ o)⟩ := by
  intro k hk
  induction hrem : target.length - k generalizing k with
  | zero =>
      intro o
      have hkeq : k = target.length := by omega
      subst hkeq
      exact Run.single (by simp [prog, TM2.stepAux])
  | succ r ih =>
      intro o
      have hlt : k < target.length := by omega
      have hstep : TM2.step (prog target) ⟨some (some ⟨k, by omega⟩), false, stk [] o⟩ =
          some ⟨some (some ⟨k + 1, by omega⟩), false,
            stk [] (target[target.length - 1 - k]'(by omega) :: o)⟩ := by
        simp [TM2.step, prog, hlt, TM2.stepAux, stk]
      have hnext := ih (k + 1) (by omega) (by omega)
        (target[target.length - 1 - k]'(by omega) :: o)
      have htake : target.take r ++ target[target.length - 1 - k]'(by omega) :: o =
          target.take (r + 1) ++ o := by
        have hr : target.length - 1 - k = r := by omega
        simp only [hr, List.take_succ_eq_append_getElem (by omega : r < target.length),
          List.append_assoc, List.singleton_append]
      rw [htake] at hnext
      exact (Run.head hstep hnext).of_eq (by omega)

end ConstTM

/-! ### Three-stack and four-stack layouts

The same as the private layouts of `PolyTimeCore`, which only that module can use. -/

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

/-! ### Projections and duplication -/

namespace FstTM

open ThreeStk

private inductive Lab | read | drop | emit deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.read, .drop, .emit], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .read =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .push .buf (fun o => o.getD false) <| .goto fun _ => .read)
        (.load (fun _ => none) <| .goto fun _ => .drop)
  | .drop =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.goto fun _ => .drop)
        (.goto fun _ => .emit)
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

private theorem read_run (x : List Bool) :
    ∀ (rest o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .read, v, stk (delimit x ++ rest) o b⟩
        ⟨some .drop, none, stk rest o (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro rest o b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest o b v
      have h := ih rest o (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) h

private theorem drop_run (x : List Bool) :
    ∀ (o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .drop, v, stk x o b⟩ ⟨some .emit, none, stk [] o b⟩ := by
  induction x with
  | nil => intro o b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro o b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih o b (some c))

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

end FstTM

/-- **First projection in at most `n + 3` steps**, where `n` is the length of the encoded pair. -/
theorem exists_fst_time {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    ∃ h : TM2ComputableInPolyTime (bitEncode (α := α × β)) (bitEncode (α := α)) Prod.fst,
      h.time = Polynomial.X + Polynomial.C 3 := by
  refine exists_time FstTM.tm rfl rfl
    (Polynomial.X + Polynomial.C 3) fun ⟨a, b⟩ => ?_
  have h1 := FstTM.read_run (bitEncode a) (bitEncode b) [] [] none
  have h2 := FstTM.drop_run (bitEncode b) [] (bitEncode a).reverse none
  have h3 := FstTM.emit_run (bitEncode a).reverse [] none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h3
  have hlen := length_bitEncode_pair a b
  refine ⟨(bitEncode a).length + 1 + ((bitEncode b).length + 1) + ((bitEncode a).length + 1),
    by simp; omega, ?_⟩
  have hinit : initList FstTM.tm (bitEncode (a, b)) =
      ⟨some .read, none, ThreeStk.stk (delimit (bitEncode a) ++ bitEncode b) [] []⟩ := by
    simp only [initList, FstTM.tm, bitEncode_pair]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList FstTM.tm (bitEncode a) =
      ⟨none, none, ThreeStk.stk [] (bitEncode a) []⟩ := by
    simp only [haltList, FstTM.tm]; congr 1; funext k; cases k <;> rfl
  rw [hinit, hhalt]
  exact (h1.trans h2).trans h3

namespace SndTM

open ThreeStk

private inductive Lab | skip | read | emit deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.skip, .read, .emit], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .skip =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .goto fun _ => .skip)
        (.load (fun _ => none) <| .goto fun _ => .read)
  | .read =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .buf (fun o => o.getD false) <| .goto fun _ => .read)
        (.goto fun _ => .emit)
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
  main := .skip
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem skip_run (x : List Bool) :
    ∀ (rest o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .skip, v, stk (delimit x ++ rest) o b⟩
        ⟨some .read, none, stk rest o b⟩ := by
  induction x with
  | nil => intro rest o b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest o b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) (ih rest o b (some c))

private theorem read_run (x : List Bool) :
    ∀ (o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .read, v, stk x o b⟩
        ⟨some .emit, none, stk [] o (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro o b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro o b v
      have h := ih o (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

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

end SndTM

/-- **Second projection in at most `2 n + 3` steps**, where `n` is the length of the encoded pair.
-/
theorem exists_snd_time {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    ∃ h : TM2ComputableInPolyTime (bitEncode (α := α × β)) (bitEncode (α := β)) Prod.snd,
      h.time = Polynomial.C 2 * Polynomial.X + Polynomial.C 3 := by
  refine exists_time SndTM.tm rfl rfl
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) fun ⟨a, b⟩ => ?_
  have h1 := SndTM.skip_run (bitEncode a) (bitEncode b) [] [] none
  have h2 := SndTM.read_run (bitEncode b) [] [] none
  have h3 := SndTM.emit_run (bitEncode b).reverse [] none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
  have hlen := length_bitEncode_pair a b
  refine ⟨(bitEncode a).length + 1 + ((bitEncode b).length + 1) + ((bitEncode b).length + 1),
    by simp; omega, ?_⟩
  have hinit : initList SndTM.tm (bitEncode (a, b)) =
      ⟨some .skip, none, ThreeStk.stk (delimit (bitEncode a) ++ bitEncode b) [] []⟩ := by
    simp only [initList, SndTM.tm, bitEncode_pair]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList SndTM.tm (bitEncode b) =
      ⟨none, none, ThreeStk.stk [] (bitEncode b) []⟩ := by
    simp only [haltList, SndTM.tm]; congr 1; funext k; cases k <;> rfl
  rw [hinit, hhalt]
  exact (h1.trans h2).trans h3

namespace DupTM

open FourStk

private inductive Lab | read | emit2 | sep | emit1 deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.read, .emit2, .sep, .emit1], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .read =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .s1 (fun o => o.getD false) <| .push .s2 (fun o => o.getD false) <|
          .goto fun _ => .read)
        (.goto fun _ => .emit2)
  | .emit2 =>
      .pop .s2 (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emit2)
        (.goto fun _ => .sep)
  | .sep =>
      .push .out (fun _ => false) <| .goto fun _ => .emit1
  | .emit1 =>
      .pop .s1 (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .push .out (fun _ => true) <|
          .goto fun _ => .emit1)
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

private theorem read_run (x : List Bool) :
    ∀ (o a b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .read, v, stk x o a b⟩
        ⟨some .emit2, none, stk [] o (x.reverse ++ a) (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro o a b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro o a b v
      have h := ih o (c :: a) (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem emit2_run (b : List Bool) :
    ∀ (o a : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .emit2, v, stk [] o a b⟩
        ⟨some .sep, none, stk [] (b.reverse ++ o) a []⟩ := by
  induction b with
  | nil => intro o a v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro o a v
      have h := ih (c :: o) a (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem sep_run (o a : List Bool) :
    Run prog 1 ⟨some .sep, none, stk [] o a []⟩ ⟨some .emit1, none, stk [] (false :: o) a []⟩ :=
  Run.single (by simp [prog, TM2.stepAux, stk])

private theorem emit1_run (a : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (a.length + 1) ⟨some .emit1, v, stk [] o a []⟩
        ⟨none, none, stk [] (delimitBody a.reverse ++ o) [] []⟩ := by
  induction a with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk, delimitBody])
  | cons c a ih =>
      intro o v
      have h := ih (true :: c :: o) (some c)
      simp only [List.reverse_cons, delimitBody_append_singleton, List.append_assoc,
        List.cons_append, List.nil_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

end DupTM

/-- **Duplication `a ↦ (a, a)` in at most `3 n + 4` steps**, where `n` is the length of the encoded
argument. -/
theorem exists_dup_time {α : Type} [BitstringEncoding α] :
    ∃ h : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := α × α))
        (fun a => (a, a)),
      h.time = Polynomial.C 3 * Polynomial.X + Polynomial.C 4 := by
  refine exists_time DupTM.tm rfl rfl
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) fun a => ?_
  have h1 := DupTM.read_run (bitEncode a) [] [] [] none
  have h2 := DupTM.emit2_run (bitEncode a).reverse [] (bitEncode a).reverse none
  have h3 := DupTM.sep_run (bitEncode a) (bitEncode a).reverse
  have h4 := DupTM.emit1_run (bitEncode a).reverse (false :: bitEncode a) none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h4
  have hdel : delimitBody (bitEncode a) ++ false :: bitEncode a =
      delimit (bitEncode a) ++ bitEncode a := by
    rw [delimit_eq_body, List.append_assoc, List.singleton_append]
  rw [hdel] at h4
  refine ⟨(bitEncode a).length + 1 + ((bitEncode a).length + 1) + 1 + ((bitEncode a).length + 1),
    by simp; omega, ?_⟩
  have hinit : initList DupTM.tm (bitEncode a) =
      ⟨some .read, none, FourStk.stk (bitEncode a) [] [] []⟩ := by
    simp only [initList, DupTM.tm]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList DupTM.tm (bitEncode (a, a)) =
      ⟨none, none, FourStk.stk [] (delimit (bitEncode a) ++ bitEncode a) [] []⟩ := by
    simp only [haltList, DupTM.tm, bitEncode_pair]; congr 1; funext k; cases k <;> rfl
  rw [hinit, hhalt]
  exact ((h1.trans h2).trans h3).trans h4

/-! ### Two maps on a pair -/

namespace ProdMapTM

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

private inductive PLab
  | split1 | split2 | load1 | save1 | load2 | save2 | emit2 | sep | emit1
  deriving DecidableEq

private instance : Fintype PLab :=
  ⟨⟨↑[PLab.split1, .split2, .load1, .save1, .load2, .save2, .emit2, .sep, .emit1], by decide⟩,
    fun l => by cases l <;> decide⟩

variable (M₁ M₂ : FinTM2)

private abbrev PK := M₁.K ⊕ M₂.K ⊕ FourStk.Stk

@[reducible] private def PΓ : PK M₁ M₂ → Type
  | .inl k => M₁.Γ k
  | .inr (.inl k) => M₂.Γ k
  | .inr (.inr _) => Bool

private abbrev PΛ := M₁.Λ ⊕ M₂.Λ ⊕ PLab
private abbrev Pσ := M₁.σ × M₂.σ × Option Bool

private def mkStk (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b : List Bool) : ∀ k, List (PΓ M₁ M₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr k) => FourStk.stk i o a b k

private theorem update_inl (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b : List Bool) (k : M₁.K) (l : List (M₁.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ i o a b) (.inl k) l = mkStk M₁ M₂ (update S₁ k l) S₂ i o a b := by
  funext x
  rcases x with x | x | x
  · by_cases h : x = k
    · subst h; simp [mkStk]
    · simp [mkStk, h]
  · simp [mkStk]
  · simp [mkStk]

private theorem update_inr_inl (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b : List Bool) (k : M₂.K) (l : List (M₂.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ i o a b) (.inr (.inl k)) l =
      mkStk M₁ M₂ S₁ (update S₂ k l) i o a b := by
  funext x
  rcases x with x | x | x
  · simp [mkStk]
  · by_cases h : x = k
    · subst h; simp [mkStk]
    · simp [mkStk, h]
  · simp [mkStk]

private theorem update_inp (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b l : List Bool) :
    update (mkStk M₁ M₂ S₁ S₂ i o a b) (.inr (.inr .inp)) l = mkStk M₁ M₂ S₁ S₂ l o a b := by
  funext x
  rcases x with x | x | x
  · simp [mkStk]
  · simp [mkStk]
  · cases x <;> simp [mkStk, FourStk.stk]

private theorem update_out (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b l : List Bool) :
    update (mkStk M₁ M₂ S₁ S₂ i o a b) (.inr (.inr .out)) l = mkStk M₁ M₂ S₁ S₂ i l a b := by
  funext x
  rcases x with x | x | x
  · simp [mkStk]
  · simp [mkStk]
  · cases x <;> simp [mkStk, FourStk.stk]

private theorem update_s1 (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b l : List Bool) :
    update (mkStk M₁ M₂ S₁ S₂ i o a b) (.inr (.inr .s1)) l = mkStk M₁ M₂ S₁ S₂ i o l b := by
  funext x
  rcases x with x | x | x
  · simp [mkStk]
  · simp [mkStk]
  · cases x <;> simp [mkStk, FourStk.stk]

private theorem update_s2 (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (i o a b l : List Bool) :
    update (mkStk M₁ M₂ S₁ S₂ i o a b) (.inr (.inr .s2)) l = mkStk M₁ M₂ S₁ S₂ i o a l := by
  funext x
  rcases x with x | x | x
  · simp [mkStk]
  · simp [mkStk]
  · cases x <;> simp [mkStk, FourStk.stk]

private def lift₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (PΓ M₁ M₂) (PΛ M₁ M₂) (Pσ M₁ M₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (lift₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (lift₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (lift₁ q₁) (lift₁ q₂)
  | .goto f => .goto fun s => .inl (f s.1)
  | .halt => .goto fun _ => .inr (.inr .save1)

private def lift₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (PΓ M₁ M₂) (PΛ M₁ M₂) (Pσ M₁ M₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (lift₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (lift₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (lift₂ q₁) (lift₂ q₂)
  | .goto f => .goto fun s => .inr (.inl (f s.2.1))
  | .halt => .goto fun _ => .inr (.inr .save2)

variable (in₁ : Bool → M₁.Γ M₁.k₀) (out₁ : M₁.Γ M₁.k₁ → Bool)
  (in₂ : Bool → M₂.Γ M₂.k₀) (out₂ : M₂.Γ M₂.k₁ → Bool)

private def prog : PΛ M₁ M₂ → TM2.Stmt (PΓ M₁ M₂) (PΛ M₁ M₂) (Pσ M₁ M₂)
  | .inl l => lift₁ M₁ M₂ (M₁.m l)
  | .inr (.inl l) => lift₂ M₁ M₂ (M₂.m l)
  | .inr (.inr .split1) =>
      .pop (.inr (.inr .inp)) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2 == some true)
          (.pop (.inr (.inr .inp)) (fun s o => (s.1, s.2.1, o)) <|
            .push (.inr (.inr .s1)) (fun s => s.2.2.getD false) <|
              .goto fun _ => .inr (.inr .split1))
          (.load (fun s => (s.1, s.2.1, none)) <| .goto fun _ => .inr (.inr .split2))
  | .inr (.inr .split2) =>
      .pop (.inr (.inr .inp)) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr .s2)) (fun s => s.2.2.getD false) <|
            .goto fun _ => .inr (.inr .split2))
          (.goto fun _ => .inr (.inr .load1))
  | .inr (.inr .load1) =>
      .pop (.inr (.inr .s1)) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inl M₁.k₀) (fun s => in₁ (s.2.2.getD false)) <|
            .goto fun _ => .inr (.inr .load1))
          (.goto fun _ => .inl M₁.main)
  | .inr (.inr .save1) =>
      .pop (.inl M₁.k₁) (fun s o => (s.1, s.2.1, o.map out₁)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr .s1)) (fun s => s.2.2.getD false) <|
            .goto fun _ => .inr (.inr .save1))
          (.goto fun _ => .inr (.inr .load2))
  | .inr (.inr .load2) =>
      .pop (.inr (.inr .s2)) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inl M₂.k₀)) (fun s => in₂ (s.2.2.getD false)) <|
            .goto fun _ => .inr (.inr .load2))
          (.goto fun _ => .inr (.inl M₂.main))
  | .inr (.inr .save2) =>
      .pop (.inr (.inl M₂.k₁)) (fun s o => (s.1, s.2.1, o.map out₂)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr .s2)) (fun s => s.2.2.getD false) <|
            .goto fun _ => .inr (.inr .save2))
          (.goto fun _ => .inr (.inr .emit2))
  | .inr (.inr .emit2) =>
      .pop (.inr (.inr .s2)) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr .out)) (fun s => s.2.2.getD false) <|
            .goto fun _ => .inr (.inr .emit2))
          (.goto fun _ => .inr (.inr .sep))
  | .inr (.inr .sep) =>
      .push (.inr (.inr .out)) (fun _ => false) <| .goto fun _ => .inr (.inr .emit1)
  | .inr (.inr .emit1) =>
      .pop (.inr (.inr .s1)) (fun s o => (s.1, s.2.1, o)) <|
        .branch (fun s => s.2.2.isSome)
          (.push (.inr (.inr .out)) (fun s => s.2.2.getD false) <|
            .push (.inr (.inr .out)) (fun _ => true) <|
              .goto fun _ => .inr (.inr .emit1))
          .halt

private def tm : FinTM2 where
  K := PK M₁ M₂
  k₀ := .inr (.inr .inp)
  k₁ := .inr (.inr .out)
  Γ := PΓ M₁ M₂
  Λ := PΛ M₁ M₂
  main := .inr (.inr .split1)
  σ := Pσ M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none)
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := prog M₁ M₂ in₁ out₁ in₂ out₂

private def lab₁ : Option M₁.Λ → PΛ M₁ M₂
  | some l => .inl l
  | none => .inr (.inr .save1)

private def lab₂ : Option M₂.Λ → PΛ M₁ M₂
  | some l => .inr (.inl l)
  | none => .inr (.inr .save2)

private theorem stepAux_lift₁ (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ) (S₁ : ∀ k, List (M₁.Γ k))
    (v₂ : M₂.σ) (o : Option Bool) (S₂ : ∀ k, List (M₂.Γ k)) (i out a b : List Bool) :
    TM2.stepAux (lift₁ M₁ M₂ q) (v, v₂, o) (mkStk M₁ M₂ S₁ S₂ i out a b) =
      ⟨some (lab₁ M₁ M₂ (TM2.stepAux q v S₁).l), ((TM2.stepAux q v S₁).var, v₂, o),
        mkStk M₁ M₂ (TM2.stepAux q v S₁).stk S₂ i out a b⟩ := by
  induction q generalizing v S₁ with
  | push k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ i out a b (.inl k) = S₁ k from rfl, update_inl, ih]
  | peek k f q ih => simp only [lift₁, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ i out a b (.inl k) = S₁ k from rfl, update_inl, ih]
  | load f q ih => simp only [lift₁, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ => simp only [lift₁, TM2.stepAux]; cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₁, TM2.stepAux, lab₁]
  | halt => simp [lift₁, TM2.stepAux, lab₁]

private theorem stepAux_lift₂ (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (v : M₂.σ) (S₂ : ∀ k, List (M₂.Γ k))
    (v₁ : M₁.σ) (o : Option Bool) (S₁ : ∀ k, List (M₁.Γ k)) (i out a b : List Bool) :
    TM2.stepAux (lift₂ M₁ M₂ q) (v₁, v, o) (mkStk M₁ M₂ S₁ S₂ i out a b) =
      ⟨some (lab₂ M₁ M₂ (TM2.stepAux q v S₂).l), (v₁, (TM2.stepAux q v S₂).var, o),
        mkStk M₁ M₂ S₁ (TM2.stepAux q v S₂).stk i out a b⟩ := by
  induction q generalizing v S₂ with
  | push k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ i out a b (.inr (.inl k)) = S₂ k from rfl, update_inr_inl, ih]
  | peek k f q ih => simp only [lift₂, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ i out a b (.inr (.inl k)) = S₂ k from rfl, update_inr_inl, ih]
  | load f q ih => simp only [lift₂, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ => simp only [lift₂, TM2.stepAux]; cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₂, TM2.stepAux, lab₂]
  | halt => simp [lift₂, TM2.stepAux, lab₂]

private def emb₁ (b : List Bool) (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) :
    TM2.Cfg (PΓ M₁ M₂) (PΛ M₁ M₂) (Pσ M₁ M₂) :=
  ⟨some (lab₁ M₁ M₂ c.l), (c.var, M₂.initialState, none),
    mkStk M₁ M₂ c.stk (fun _ => []) [] [] [] b⟩

private def emb₂ (a : List Bool) (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) :
    TM2.Cfg (PΓ M₁ M₂) (PΛ M₁ M₂) (Pσ M₁ M₂) :=
  ⟨some (lab₂ M₁ M₂ c.l), (M₁.initialState, c.var, none),
    mkStk M₁ M₂ (fun _ => []) c.stk [] [] a []⟩

private theorem step_emb₁ (b : List Bool) {c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ}
    (h : TM2.step M₁.m c = some c') :
    TM2.step (prog M₁ M₂ in₁ out₁ in₂ out₂) (emb₁ M₁ M₂ b c) = some (emb₁ M₁ M₂ b c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h; subst h
    simp only [emb₁, lab₁, TM2.step, prog]
    rw [stepAux_lift₁]; rfl

private theorem step_emb₂ (a : List Bool) {c c' : TM2.Cfg M₂.Γ M₂.Λ M₂.σ}
    (h : TM2.step M₂.m c = some c') :
    TM2.step (prog M₁ M₂ in₁ out₁ in₂ out₂) (emb₂ M₁ M₂ a c) = some (emb₂ M₁ M₂ a c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h; subst h
    simp only [emb₂, lab₂, TM2.step, prog]
    rw [stepAux_lift₂]; rfl

private theorem split1_run (x : List Bool) :
    ∀ (rest a b : List Bool) (o : Option Bool),
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (x.length + 1)
        ⟨some (.inr (.inr .split1)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) (delimit x ++ rest) [] a b⟩
        ⟨some (.inr (.inr .split2)), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) rest [] (x.reverse ++ a) b⟩ := by
  induction x with
  | nil =>
      intro rest a b o
      exact Run.single (by simp [prog, TM2.stepAux, delimit, mkStk, FourStk.stk, update_inp])
  | cons c x ih =>
      intro rest a b o
      have h := ih rest (c :: a) b (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, delimit, mkStk, FourStk.stk, update_inp, update_s1]

private theorem split2_run (y : List Bool) :
    ∀ (a b : List Bool) (o : Option Bool),
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (y.length + 1)
        ⟨some (.inr (.inr .split2)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) y [] a b⟩
        ⟨some (.inr (.inr .load1)), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] [] a (y.reverse ++ b)⟩ := by
  induction y with
  | nil =>
      intro a b o
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, FourStk.stk, update_inp])
  | cons c y ih =>
      intro a b o
      have h := ih a (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, update_inp, update_s2]

private theorem load1_run (a : List Bool) :
    ∀ (S₁ : ∀ k, List (M₁.Γ k)) (b : List Bool) (o : Option Bool),
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (a.length + 1)
        ⟨some (.inr (.inr .load1)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ S₁ (fun _ => []) [] [] a b⟩
        ⟨some (.inl M₁.main), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (update S₁ M₁.k₀ ((a.reverse.map in₁) ++ S₁ M₁.k₀)) (fun _ => [])
            [] [] [] b⟩ := by
  induction a with
  | nil =>
      intro S₁ b o
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, FourStk.stk, update_s1])
  | cons c a ih =>
      intro S₁ b o
      have h := ih (update S₁ M₁.k₀ (in₁ c :: S₁ M₁.k₀)) b (some c)
      simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, update_idem, update_self] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, update_s1, update_inl]

private theorem save1_run (ys : List (M₁.Γ M₁.k₁)) :
    ∀ (S₁ : ∀ k, List (M₁.Γ k)) (a b : List Bool) (o : Option Bool), S₁ M₁.k₁ = ys →
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (ys.length + 1)
        ⟨some (.inr (.inr .save1)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ S₁ (fun _ => []) [] [] a b⟩
        ⟨some (.inr (.inr .load2)), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (update S₁ M₁.k₁ []) (fun _ => []) [] [] ((ys.map out₁).reverse ++ a) b⟩ := by
  induction ys with
  | nil =>
      intro S₁ a b o hy
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, hy, update_inl])
  | cons y ys ih =>
      intro S₁ a b o hy
      have h := ih (update S₁ M₁.k₁ ys) (out₁ y :: a) b (some (out₁ y)) (update_self _ _ _)
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        update_idem] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, hy, update_inl, update_s1]

private theorem load2_run (b : List Bool) :
    ∀ (S₂ : ∀ k, List (M₂.Γ k)) (a : List Bool) (o : Option Bool),
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (b.length + 1)
        ⟨some (.inr (.inr .load2)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ (fun _ => []) S₂ [] [] a b⟩
        ⟨some (.inr (.inl M₂.main)), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (fun _ => []) (update S₂ M₂.k₀ ((b.reverse.map in₂) ++ S₂ M₂.k₀))
            [] [] a []⟩ := by
  induction b with
  | nil =>
      intro S₂ a o
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, FourStk.stk, update_s2])
  | cons c b ih =>
      intro S₂ a o
      have h := ih (update S₂ M₂.k₀ (in₂ c :: S₂ M₂.k₀)) a (some c)
      simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, update_idem, update_self] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, update_s2, update_inr_inl]

private theorem save2_run (ys : List (M₂.Γ M₂.k₁)) :
    ∀ (S₂ : ∀ k, List (M₂.Γ k)) (a b : List Bool) (o : Option Bool), S₂ M₂.k₁ = ys →
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (ys.length + 1)
        ⟨some (.inr (.inr .save2)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ (fun _ => []) S₂ [] [] a b⟩
        ⟨some (.inr (.inr .emit2)), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (fun _ => []) (update S₂ M₂.k₁ []) [] [] a ((ys.map out₂).reverse ++ b)⟩ := by
  induction ys with
  | nil =>
      intro S₂ a b o hy
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, hy, update_inr_inl])
  | cons y ys ih =>
      intro S₂ a b o hy
      have h := ih (update S₂ M₂.k₁ ys) a (out₂ y :: b) (some (out₂ y)) (update_self _ _ _)
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        update_idem] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, hy, update_inr_inl, update_s2]

private theorem emit2_run (b : List Bool) :
    ∀ (out a : List Bool) (o : Option Bool),
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (b.length + 1)
        ⟨some (.inr (.inr .emit2)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] out a b⟩
        ⟨some (.inr (.inr .sep)), (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] (b.reverse ++ out) a []⟩ := by
  induction b with
  | nil =>
      intro out a o
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, FourStk.stk, update_s2])
  | cons c b ih =>
      intro out a o
      have h := ih (c :: out) a (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, update_s2, update_out]

private theorem sep_run (out a : List Bool) :
    Run (prog M₁ M₂ in₁ out₁ in₂ out₂) 1
      ⟨some (.inr (.inr .sep)), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] out a []⟩
      ⟨some (.inr (.inr .emit1)), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] (false :: out) a []⟩ :=
  Run.single (by simp [prog, TM2.stepAux, mkStk, FourStk.stk, update_out])

private theorem emit1_run (a : List Bool) :
    ∀ (out : List Bool) (o : Option Bool),
      Run (prog M₁ M₂ in₁ out₁ in₂ out₂) (a.length + 1)
        ⟨some (.inr (.inr .emit1)), (M₁.initialState, M₂.initialState, o),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] out a []⟩
        ⟨none, (M₁.initialState, M₂.initialState, none),
          mkStk M₁ M₂ (fun _ => []) (fun _ => []) [] (delimitBody a.reverse ++ out) [] []⟩ := by
  induction a with
  | nil =>
      intro out o
      exact Run.single (by simp [prog, TM2.stepAux, mkStk, FourStk.stk, update_s1, delimitBody])
  | cons c a ih =>
      intro out o
      have h := ih (true :: c :: out) (some c)
      simp only [List.reverse_cons, delimitBody_append_singleton, List.append_assoc,
        List.cons_append, List.nil_append] at h ⊢
      refine Run.head ?_ h
      simp [TM2.step, prog, TM2.stepAux, mkStk, FourStk.stk, update_s1, update_out]

end ProdMapTM

/-- **Two maps on a pair, with an explicit time.** Let `h₁` and `h₂` be machines for `f` and
`g`, with time polynomials `tᵢ = hᵢ.time` and push bounds `pᵢ = pushBound hᵢ.tm`. Then one machine
computes `(a, b) ↦ (f a, g b)` in at most `8 n + 10 + (2 p₁ + 1) t₁(n) + (2 p₂ + 1) t₂(n)` steps,
where `n` is the length of the encoded pair. The push bound of a machine is the number of its push
instructions, over all labels and both sides of every branch. No stack grows by more than that in
one step, but a smaller number may do as well. -/
theorem exists_prodMap_time {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] [BitstringEncoding δ] {f : α → γ} {g : β → δ}
    (h₁ : TM2ComputableInPolyTime (bitEncode (α := α)) (bitEncode (α := γ)) f)
    (h₂ : TM2ComputableInPolyTime (bitEncode (α := β)) (bitEncode (α := δ)) g) :
    ∃ h : TM2ComputableInPolyTime (bitEncode (α := α × β)) (bitEncode (α := γ × δ))
        (Prod.map f g),
      h.time = Polynomial.C 8 * Polynomial.X + Polynomial.C 10 +
        Polynomial.C (2 * pushBound h₁.tm + 1) * h₁.time +
        Polynomial.C (2 * pushBound h₂.tm + 1) * h₂.time := by
  let M := ProdMapTM.tm h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun
  let T : Polynomial ℕ :=
    Polynomial.C 8 * Polynomial.X + Polynomial.C 10 +
      Polynomial.C (2 * pushBound h₁.tm + 1) * h₁.time +
      Polynomial.C (2 * pushBound h₂.tm + 1) * h₂.time
  refine exists_time M rfl rfl T fun ⟨a, b⟩ => ?_
  set la := bitEncode a
  set lb := bitEncode b
  set lfa := bitEncode (f a)
  set lgb := bitEncode (g b)
  set N := (bitEncode (a, b)).length
  have hN : N = 2 * la.length + 1 + lb.length := length_bitEncode_pair a b
  obtain ⟨⟨s₁, e₁⟩, hs₁⟩ := h₁.outputsFun a
  obtain ⟨⟨s₂, e₂⟩, hs₂⟩ := h₂.outputsFun b
  change (flip bind (TM2.step h₁.tm.m))^[s₁]
      (some (initList h₁.tm (la.map h₁.inputAlphabet.invFun))) =
    some (haltList h₁.tm (lfa.map h₁.outputAlphabet.invFun)) at e₁
  change (flip bind (TM2.step h₂.tm.m))^[s₂]
      (some (initList h₂.tm (lb.map h₂.inputAlphabet.invFun))) =
    some (haltList h₂.tm (lgb.map h₂.outputAlphabet.invFun)) at e₂
  change s₁ ≤ h₁.time.eval la.length at hs₁
  change s₂ ≤ h₂.time.eval lb.length at hs₂
  have hlen₁ := length_iter h₁.tm h₁.tm.k₁ _ _ _ e₁
  rw [haltList_stk_self] at hlen₁
  have hinit₁ := initList_stk_length_le h₁.tm (la.map h₁.inputAlphabet.invFun) h₁.tm.k₁
  have hlen₂ := length_iter h₂.tm h₂.tm.k₁ _ _ _ e₂
  rw [haltList_stk_self] at hlen₂
  have hinit₂ := initList_stk_length_le h₂.tm (lb.map h₂.inputAlphabet.invFun) h₂.tm.k₁
  have hfa_le : lfa.length ≤ la.length + pushBound h₁.tm * h₁.time.eval la.length := by
    simp only [List.length_map] at hlen₁ hinit₁
    have := Nat.mul_le_mul_left (pushBound h₁.tm) hs₁
    omega
  have hgb_le : lgb.length ≤ lb.length + pushBound h₂.tm * h₂.time.eval lb.length := by
    simp only [List.length_map] at hlen₂ hinit₂
    have := Nat.mul_le_mul_left (pushBound h₂.tm) hs₂
    omega
  have ht₁_le : h₁.time.eval la.length ≤ h₁.time.eval N := eval_mono h₁.time (by omega)
  have ht₂_le : h₂.time.eval lb.length ≤ h₂.time.eval N := eval_mono h₂.time (by omega)
  have r1 := ProdMapTM.split1_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun la lb [] [] none
  have r2 := ProdMapTM.split2_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lb (la.reverse ++ []) [] none
  have r3 := ProdMapTM.load1_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun la.reverse (fun _ => []) lb.reverse none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r1 r2 r3
  have hload1_cfg :
      (⟨some (.inl h₁.tm.main), (h₁.tm.initialState, h₂.tm.initialState, none),
        ProdMapTM.mkStk h₁.tm h₂.tm
          (update (fun _ => []) h₁.tm.k₀ (la.map h₁.inputAlphabet.invFun))
          (fun _ => []) [] [] [] lb.reverse⟩ :
        TM2.Cfg (ProdMapTM.PΓ h₁.tm h₂.tm) (ProdMapTM.PΛ h₁.tm h₂.tm)
          (ProdMapTM.Pσ h₁.tm h₂.tm)) =
      ProdMapTM.emb₁ h₁.tm h₂.tm lb.reverse (initList h₁.tm (la.map h₁.inputAlphabet.invFun)) := by
    simp only [ProdMapTM.emb₁, ProdMapTM.lab₁, initList]
    congr 1; funext x
    rcases x with x | x | x
    · by_cases h : x = h₁.tm.k₀
      · subst h; simp [ProdMapTM.mkStk]
      · simp [ProdMapTM.mkStk, h]
    · simp [ProdMapTM.mkStk]
    · simp [ProdMapTM.mkStk]
  rw [hload1_cfg] at r3
  have r4 : Run M.m s₁
      (ProdMapTM.emb₁ h₁.tm h₂.tm lb.reverse (initList h₁.tm (la.map h₁.inputAlphabet.invFun)))
      (ProdMapTM.emb₁ h₁.tm h₂.tm lb.reverse
        (haltList h₁.tm (lfa.map h₁.outputAlphabet.invFun))) :=
    iter_sim (ProdMapTM.emb₁ h₁.tm h₂.tm lb.reverse)
      (fun _ _ h => ProdMapTM.step_emb₁ h₁.tm h₂.tm h₁.inputAlphabet.invFun
        h₁.outputAlphabet.toFun h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lb.reverse h)
      s₁ _ _ e₁
  have r5 := ProdMapTM.save1_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun (lfa.map h₁.outputAlphabet.invFun)
    (haltList h₁.tm (lfa.map h₁.outputAlphabet.invFun)).stk [] lb.reverse none
    (haltList_stk_self _ _)
  rw [update_haltList_stk] at r5
  have hmap1 : (lfa.map h₁.outputAlphabet.invFun).map h₁.outputAlphabet.toFun = lfa := by
    simp [List.map_map, Function.comp_def]
  rw [hmap1, List.append_nil, List.length_map] at r5
  have r6 := ProdMapTM.load2_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lb.reverse (fun _ => []) lfa.reverse none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r6
  have hload2_cfg :
      (⟨some (.inr (.inl h₂.tm.main)), (h₁.tm.initialState, h₂.tm.initialState, none),
        ProdMapTM.mkStk h₁.tm h₂.tm (fun _ => [])
          (update (fun _ => []) h₂.tm.k₀ (lb.map h₂.inputAlphabet.invFun))
          [] [] lfa.reverse []⟩ :
        TM2.Cfg (ProdMapTM.PΓ h₁.tm h₂.tm) (ProdMapTM.PΛ h₁.tm h₂.tm)
          (ProdMapTM.Pσ h₁.tm h₂.tm)) =
      ProdMapTM.emb₂ h₁.tm h₂.tm lfa.reverse (initList h₂.tm (lb.map h₂.inputAlphabet.invFun)) := by
    simp only [ProdMapTM.emb₂, ProdMapTM.lab₂, initList]
    congr 1; funext x
    rcases x with x | x | x
    · simp [ProdMapTM.mkStk]
    · by_cases h : x = h₂.tm.k₀
      · subst h; simp [ProdMapTM.mkStk]
      · simp [ProdMapTM.mkStk, h]
    · simp [ProdMapTM.mkStk]
  rw [hload2_cfg] at r6
  have r7 : Run M.m s₂
      (ProdMapTM.emb₂ h₁.tm h₂.tm lfa.reverse (initList h₂.tm (lb.map h₂.inputAlphabet.invFun)))
      (ProdMapTM.emb₂ h₁.tm h₂.tm lfa.reverse
        (haltList h₂.tm (lgb.map h₂.outputAlphabet.invFun))) :=
    iter_sim (ProdMapTM.emb₂ h₁.tm h₂.tm lfa.reverse)
      (fun _ _ h => ProdMapTM.step_emb₂ h₁.tm h₂.tm h₁.inputAlphabet.invFun
        h₁.outputAlphabet.toFun h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lfa.reverse h)
      s₂ _ _ e₂
  have r8 := ProdMapTM.save2_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun (lgb.map h₂.outputAlphabet.invFun)
    (haltList h₂.tm (lgb.map h₂.outputAlphabet.invFun)).stk lfa.reverse [] none
    (haltList_stk_self _ _)
  rw [update_haltList_stk] at r8
  have hmap2 : (lgb.map h₂.outputAlphabet.invFun).map h₂.outputAlphabet.toFun = lgb := by
    simp [List.map_map, Function.comp_def]
  rw [hmap2, List.append_nil, List.length_map] at r8
  have r9 := ProdMapTM.emit2_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lgb.reverse [] lfa.reverse none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at r9
  have r10 := ProdMapTM.sep_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lgb lfa.reverse
  have r11 := ProdMapTM.emit1_run h₁.tm h₂.tm h₁.inputAlphabet.invFun h₁.outputAlphabet.toFun
    h₂.inputAlphabet.invFun h₂.outputAlphabet.toFun lfa.reverse (false :: lgb) none
  simp only [List.reverse_reverse, List.length_reverse] at r11
  have hdel : delimitBody lfa ++ false :: lgb = delimit lfa ++ lgb := by
    rw [delimit_eq_body, List.append_assoc, List.singleton_append]
  rw [hdel] at r11
  have rAll := (((((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans
    r8).trans r9).trans r10).trans r11
  have hinit : initList M (bitEncode (a, b)) =
      ⟨some (.inr (.inr .split1)), (h₁.tm.initialState, h₂.tm.initialState, none),
        ProdMapTM.mkStk h₁.tm h₂.tm (fun _ => []) (fun _ => [])
          (delimit la ++ lb) [] [] []⟩ := by
    simp only [initList, M, ProdMapTM.tm, bitEncode_pair, la, lb]
    congr 1; funext x
    rcases x with x | x | x
    · simp [ProdMapTM.mkStk]
    · simp [ProdMapTM.mkStk]
    · cases x <;> rfl
  have hhalt : haltList M (bitEncode (Prod.map f g (a, b))) =
      ⟨none, (h₁.tm.initialState, h₂.tm.initialState, none),
        ProdMapTM.mkStk h₁.tm h₂.tm (fun _ => []) (fun _ => [])
          [] (delimit lfa ++ lgb) [] []⟩ := by
    simp only [haltList, M, ProdMapTM.tm, Prod.map_apply, bitEncode_pair, lfa, lgb]
    congr 1; funext x
    rcases x with x | x | x
    · simp [ProdMapTM.mkStk]
    · simp [ProdMapTM.mkStk]
    · cases x <;> rfl
  erw [← hinit, ← hhalt] at rAll
  refine ⟨_, ?_, rAll⟩
  simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hmul1 : pushBound h₁.tm * h₁.time.eval la.length ≤ pushBound h₁.tm * h₁.time.eval N :=
    Nat.mul_le_mul_left _ ht₁_le
  have hmul2 : pushBound h₂.tm * h₂.time.eval lb.length ≤ pushBound h₂.tm * h₂.time.eval N :=
    Nat.mul_le_mul_left _ ht₂_le
  change _ ≤ 8 * N + 10 + (2 * pushBound h₁.tm + 1) * h₁.time.eval N +
    (2 * pushBound h₂.tm + 1) * h₂.time.eval N
  nlinarith

/-! ### Choice -/

namespace CondTM

open ThreeStk

private inductive Lab | start | readFst | dropSnd | skipFst | readSnd | emit deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.start, .readFst, .dropSnd, .skipFst, .readSnd, .emit], by decide⟩,
    fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .start =>
      .pop .inp (fun _ _ => none) <| .pop .inp (fun _ o => o) <| .pop .inp (fun s _ => s) <|
        .branch (fun o => o == some true)
          (.load (fun _ => none) <| .goto fun _ => .readFst)
          (.load (fun _ => none) <| .goto fun _ => .skipFst)
  | .readFst =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .push .buf (fun o => o.getD false) <| .goto fun _ => .readFst)
        (.load (fun _ => none) <| .goto fun _ => .dropSnd)
  | .dropSnd =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.goto fun _ => .dropSnd)
        (.goto fun _ => .emit)
  | .skipFst =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .goto fun _ => .skipFst)
        (.load (fun _ => none) <| .goto fun _ => .readSnd)
  | .readSnd =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .buf (fun o => o.getD false) <| .goto fun _ => .readSnd)
        (.goto fun _ => .emit)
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
  main := .start
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem readFst_run (x : List Bool) :
    ∀ (rest o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .readFst, v, stk (delimit x ++ rest) o b⟩
        ⟨some .dropSnd, none, stk rest o (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro rest o b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest o b v
      have h := ih rest o (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) h

private theorem dropSnd_run (x : List Bool) :
    ∀ (o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .dropSnd, v, stk x o b⟩ ⟨some .emit, none, stk [] o b⟩ := by
  induction x with
  | nil => intro o b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro o b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih o b (some c))

private theorem skipFst_run (x : List Bool) :
    ∀ (rest o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .skipFst, v, stk (delimit x ++ rest) o b⟩
        ⟨some .readSnd, none, stk rest o b⟩ := by
  induction x with
  | nil => intro rest o b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest o b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) (ih rest o b (some c))

private theorem readSnd_run (x : List Bool) :
    ∀ (o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .readSnd, v, stk x o b⟩
        ⟨some .emit, none, stk [] o (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro o b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro o b v
      have h := ih o (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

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

end CondTM

/-- **Choice `(b, (x, y)) ↦ if b then x else y` in at most `2 n + 4` steps**, where `n` is the
length of the encoded triple. -/
theorem exists_cond_time {α : Type} [BitstringEncoding α] :
    ∃ h : TM2ComputableInPolyTime (bitEncode (α := Bool × (α × α))) (bitEncode (α := α))
        (fun p => if p.1 then p.2.1 else p.2.2),
      h.time = Polynomial.C 2 * Polynomial.X + Polynomial.C 4 := by
  refine exists_time CondTM.tm rfl rfl
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) fun ⟨c, x, y⟩ => ?_
  have henc : bitEncode (c, (x, y)) =
      true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y) := rfl
  have hlen : (bitEncode (c, (x, y))).length =
      3 + (2 * (bitEncode x).length + 1 + (bitEncode y).length) := by
    rw [henc, List.length_cons, List.length_cons, List.length_cons, List.length_append,
      length_delimit]; omega
  have hinit : initList CondTM.tm (bitEncode (c, (x, y))) =
      ⟨some .start, none,
        ThreeStk.stk (true :: c :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩ := by
    simp only [initList, CondTM.tm, henc]; congr 1; funext k; cases k <;> rfl
  cases c with
  | true =>
      have h0 : Run CondTM.prog 1
          ⟨some .start, none,
            ThreeStk.stk (true :: true :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩
          ⟨some .readFst, none, ThreeStk.stk (delimit (bitEncode x) ++ bitEncode y) [] []⟩ :=
        Run.single (by simp [CondTM.prog, TM2.stepAux, ThreeStk.stk])
      have h1 := CondTM.readFst_run (bitEncode x) (bitEncode y) [] [] none
      have h2 := CondTM.dropSnd_run (bitEncode y) [] (bitEncode x).reverse none
      have h3 := CondTM.emit_run (bitEncode x).reverse [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h3
      have hhalt : haltList CondTM.tm (bitEncode x) =
          ⟨none, none, ThreeStk.stk [] (bitEncode x) []⟩ := by
        simp only [haltList, CondTM.tm]; congr 1; funext k; cases k <;> rfl
      have hrun := ((h0.trans h1).trans h2).trans h3
      erw [← hinit, ← hhalt] at hrun
      simp only [ite_true]
      refine ⟨_, ?_, hrun⟩; simp; omega
  | false =>
      have h0 : Run CondTM.prog 1
          ⟨some .start, none,
            ThreeStk.stk (true :: false :: false :: (delimit (bitEncode x) ++ bitEncode y)) [] []⟩
          ⟨some .skipFst, none, ThreeStk.stk (delimit (bitEncode x) ++ bitEncode y) [] []⟩ :=
        Run.single (by simp [CondTM.prog, TM2.stepAux, ThreeStk.stk])
      have h1 := CondTM.skipFst_run (bitEncode x) (bitEncode y) [] [] none
      have h2 := CondTM.readSnd_run (bitEncode y) [] [] none
      have h3 := CondTM.emit_run (bitEncode y).reverse [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
      have hhalt : haltList CondTM.tm (bitEncode y) =
          ⟨none, none, ThreeStk.stk [] (bitEncode y) []⟩ := by
        simp only [haltList, CondTM.tm]; congr 1; funext k; cases k <;> rfl
      have hrun := ((h0.trans h1).trans h2).trans h3
      erw [← hinit, ← hhalt] at hrun
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨_, ?_, hrun⟩; simp; omega

/-! ### Lists -/

namespace IsEmptyTM

open ConstTM

private inductive Lab | start | drain deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.start, .drain], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab Bool
  | .start =>
      .pop .inp (fun _ o => o.isSome) <| .branch id
        (.goto fun _ => .drain)
        (.push .out (fun _ => true) <| .halt)
  | .drain =>
      .pop .inp (fun _ o => o.isSome) <| .branch id
        (.goto fun _ => .drain)
        (.push .out (fun _ => false) <| .halt)

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .start
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstance
  m := prog

private theorem drain_run (x : List Bool) :
    ∀ (v : Bool),
      Run prog (x.length + 1) ⟨some .drain, v, stk x []⟩ ⟨none, false, stk [] [false]⟩ := by
  induction x with
  | nil => intro v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) (ih true)

end IsEmptyTM

/-- **Emptiness test in at most `n + 2` steps**, where `n` is the length of the encoded list. -/
theorem exists_isEmpty_time {α : Type} [BitstringEncoding α] :
    ∃ h : TM2ComputableInPolyTime (bitEncode (α := List α)) (bitEncode (α := Bool))
        (fun l => l.isEmpty),
      h.time = Polynomial.X + Polynomial.C 2 := by
  refine exists_time IsEmptyTM.tm rfl rfl
    (Polynomial.X + Polynomial.C 2) fun l => ?_
  have hinit : initList IsEmptyTM.tm (bitEncode l) =
      ⟨some .start, false, ConstTM.stk (bitEncode l) []⟩ := by
    simp only [initList, IsEmptyTM.tm]; congr 1; funext k; cases k <;> rfl
  cases l with
  | nil =>
      have hhalt : haltList IsEmptyTM.tm (bitEncode true) =
          ⟨none, false, ConstTM.stk [] [true]⟩ := by
        simp only [haltList, IsEmptyTM.tm, bitEncode_bool]; congr 1; funext k; cases k <;> rfl
      have hrun : Run IsEmptyTM.prog 1
          ⟨some .start, false, ConstTM.stk [] []⟩ ⟨none, false, ConstTM.stk [] [true]⟩ :=
        Run.single (by simp [IsEmptyTM.prog, TM2.stepAux, ConstTM.stk])
      rw [bitEncode_nil] at hinit
      erw [← hinit, ← hhalt] at hrun
      simp only [List.isEmpty_nil]
      exact ⟨1, by simp, hrun⟩
  | cons a rest =>
      have hne : bitEncode (a :: rest) ≠ [] := by
        intro h
        have hlen := length_bitEncode_cons a rest
        simp [h] at hlen
        omega
      obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
      have h0 : Run IsEmptyTM.prog 1
          ⟨some .start, false, ConstTM.stk (c :: cs) []⟩
          ⟨some .drain, true, ConstTM.stk cs []⟩ :=
        Run.single (by simp [IsEmptyTM.prog, TM2.stepAux, ConstTM.stk])
      have h1 := IsEmptyTM.drain_run cs true
      have hlen_cs : (bitEncode (a :: rest)).length = cs.length + 1 := by simp [hcs]
      have hhalt : haltList IsEmptyTM.tm (bitEncode false) =
          ⟨none, false, ConstTM.stk [] [false]⟩ := by
        simp only [haltList, IsEmptyTM.tm, bitEncode_bool]; congr 1; funext k; cases k <;> rfl
      have hrun := h0.trans h1
      rw [← hcs] at hrun
      erw [← hinit, ← hhalt] at hrun
      simp only [List.isEmpty_cons]
      exact ⟨1 + (cs.length + 1), by simp; omega, hrun⟩

namespace TailTM

open ThreeStk

private inductive Lab | start | skip | read | emit deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.start, .skip, .read, .emit], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .start =>
      .peek .inp (fun _ o => o) <| .branch Option.isSome
        (.load (fun _ => none) <| .goto fun _ => .skip)
        .halt
  | .skip =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .goto fun _ => .skip)
        (.load (fun _ => none) <| .goto fun _ => .read)
  | .read =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .buf (fun o => o.getD false) <| .goto fun _ => .read)
        (.goto fun _ => .emit)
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
  main := .start
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem skip_run (x : List Bool) :
    ∀ (rest o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .skip, v, stk (delimit x ++ rest) o b⟩
        ⟨some .read, none, stk rest o b⟩ := by
  induction x with
  | nil => intro rest o b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest o b v
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) (ih rest o b (some c))

private theorem read_run (x : List Bool) :
    ∀ (o b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .read, v, stk x o b⟩
        ⟨some .emit, none, stk [] o (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro o b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro o b v
      have h := ih o (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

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

end TailTM

/-- **Tail of a list in at most `2 n + 4` steps**, where `n` is the length of the encoded list. -/
theorem exists_tail_time {α : Type} [BitstringEncoding α] :
    ∃ h : TM2ComputableInPolyTime (bitEncode (α := List α)) (bitEncode (α := List α)) List.tail,
      h.time = Polynomial.C 2 * Polynomial.X + Polynomial.C 4 := by
  refine exists_time TailTM.tm rfl rfl
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) fun l => ?_
  have hinit : initList TailTM.tm (bitEncode l) =
      ⟨some .start, none, ThreeStk.stk (bitEncode l) [] []⟩ := by
    simp only [initList, TailTM.tm]; congr 1; funext k; cases k <;> rfl
  cases l with
  | nil =>
      have hhalt : haltList TailTM.tm (bitEncode ([] : List α)) =
          ⟨none, none, ThreeStk.stk [] [] []⟩ := by
        simp only [haltList, TailTM.tm, bitEncode_nil]; congr 1; funext k; cases k <;> rfl
      have hrun : Run TailTM.prog 1
          ⟨some .start, none, ThreeStk.stk [] [] []⟩ ⟨none, none, ThreeStk.stk [] [] []⟩ :=
        Run.single (by simp [TailTM.prog, TM2.stepAux, ThreeStk.stk])
      rw [bitEncode_nil] at hinit
      erw [← hinit, ← hhalt] at hrun
      simp only [List.tail_nil]
      exact ⟨1, by simp, hrun⟩
  | cons a rest =>
      have hne : (bitEncode (a :: rest)).head?.isSome = true := by
        have h := length_bitEncode_cons a rest
        cases hcons : bitEncode (a :: rest) with
        | nil => simp [hcons] at h; omega
        | cons _ _ => rfl
      have h0 : Run TailTM.prog 1
          ⟨some .start, none, ThreeStk.stk (bitEncode (a :: rest)) [] []⟩
          ⟨some .skip, none, ThreeStk.stk (delimit (bitEncode a) ++ bitEncode rest) [] []⟩ := by
        refine Run.single ?_
        simp only [TailTM.prog, TM2.stepAux, ThreeStk.stk, hne, Bool.cond_true]
        rw [bitEncode_cons]
      have h1 := TailTM.skip_run (bitEncode a) (bitEncode rest) [] [] none
      have h2 := TailTM.read_run (bitEncode rest) [] [] none
      have h3 := TailTM.emit_run (bitEncode rest).reverse [] none
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
      have hlen := length_bitEncode_cons a rest
      have hhalt : haltList TailTM.tm (bitEncode rest) =
          ⟨none, none, ThreeStk.stk [] (bitEncode rest) []⟩ := by
        simp only [haltList, TailTM.tm]; congr 1; funext k; cases k <;> rfl
      have hrun := ((h0.trans h1).trans h2).trans h3
      erw [← hinit, ← hhalt] at hrun
      simp only [List.tail_cons]
      refine ⟨_, ?_, hrun⟩; simp; omega

namespace AppendTM

open FourStk

private inductive Lab | read1 | read2 | emit2 | emit1 deriving DecidableEq
private instance : Fintype Lab :=
  ⟨⟨↑[Lab.read1, .read2, .emit2, .emit1], by decide⟩, fun l => by cases l <;> decide⟩

private def prog : Lab → TM2.Stmt (fun _ : Stk => Bool) Lab (Option Bool)
  | .read1 =>
      .pop .inp (fun _ o => o) <| .branch (fun o => o == some true)
        (.pop .inp (fun _ o => o) <| .push .s1 (fun o => o.getD false) <| .goto fun _ => .read1)
        (.load (fun _ => none) <| .goto fun _ => .read2)
  | .read2 =>
      .pop .inp (fun _ o => o) <| .branch Option.isSome
        (.push .s2 (fun o => o.getD false) <| .goto fun _ => .read2)
        (.goto fun _ => .emit2)
  | .emit2 =>
      .pop .s2 (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emit2)
        (.goto fun _ => .emit1)
  | .emit1 =>
      .pop .s1 (fun _ o => o) <| .branch Option.isSome
        (.push .out (fun o => o.getD false) <| .goto fun _ => .emit1)
        .halt

private def tm : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .read1
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := prog

private theorem read1_run (x : List Bool) :
    ∀ (rest a b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .read1, v, stk (delimit x ++ rest) [] a b⟩
        ⟨some .read2, none, stk rest [] (x.reverse ++ a) b⟩ := by
  induction x with
  | nil => intro rest a b v; exact Run.single (by simp [prog, TM2.stepAux, delimit, stk])
  | cons c x ih =>
      intro rest a b v
      have h := ih rest (c :: a) b (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, delimit, stk]) h

private theorem read2_run (x : List Bool) :
    ∀ (a b : List Bool) (v : Option Bool),
      Run prog (x.length + 1) ⟨some .read2, v, stk x [] a b⟩
        ⟨some .emit2, none, stk [] [] a (x.reverse ++ b)⟩ := by
  induction x with
  | nil => intro a b v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c x ih =>
      intro a b v
      have h := ih a (c :: b) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem emit2_run (b : List Bool) :
    ∀ (o a : List Bool) (v : Option Bool),
      Run prog (b.length + 1) ⟨some .emit2, v, stk [] o a b⟩
        ⟨some .emit1, none, stk [] (b.reverse ++ o) a []⟩ := by
  induction b with
  | nil => intro o a v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c b ih =>
      intro o a v
      have h := ih (c :: o) a (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

private theorem emit1_run (a : List Bool) :
    ∀ (o : List Bool) (v : Option Bool),
      Run prog (a.length + 1) ⟨some .emit1, v, stk [] o a []⟩
        ⟨none, none, stk [] (a.reverse ++ o) [] []⟩ := by
  induction a with
  | nil => intro o v; exact Run.single (by simp [prog, TM2.stepAux, stk])
  | cons c a ih =>
      intro o v
      have h := ih (c :: o) (some c)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
      exact Run.head (by simp [TM2.step, prog, TM2.stepAux, stk]) h

end AppendTM

/-- **Appending two lists in at most `2 n + 4` steps**, where `n` is the length of the encoded pair
of lists. -/
theorem exists_append_time {α : Type} [BitstringEncoding α] :
    ∃ h : TM2ComputableInPolyTime (bitEncode (α := List α × List α)) (bitEncode (α := List α))
        (fun p => p.1 ++ p.2),
      h.time = Polynomial.C 2 * Polynomial.X + Polynomial.C 4 := by
  refine exists_time AppendTM.tm rfl rfl
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) fun ⟨l₁, l₂⟩ => ?_
  have h1 := AppendTM.read1_run (bitEncode l₁) (bitEncode l₂) [] [] none
  have h2 := AppendTM.read2_run (bitEncode l₂) (bitEncode l₁).reverse [] none
  have h3 := AppendTM.emit2_run (bitEncode l₂).reverse [] (bitEncode l₁).reverse none
  have h4 := AppendTM.emit1_run (bitEncode l₁).reverse (bitEncode l₂) none
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2 h3 h4
  have hlen := length_bitEncode_pair l₁ l₂
  have hinit : initList AppendTM.tm (bitEncode (l₁, l₂)) =
      ⟨some .read1, none, FourStk.stk (delimit (bitEncode l₁) ++ bitEncode l₂) [] [] []⟩ := by
    simp only [initList, AppendTM.tm, bitEncode_pair]; congr 1; funext k; cases k <;> rfl
  have hhalt : haltList AppendTM.tm (bitEncode (l₁ ++ l₂)) =
      ⟨none, none, FourStk.stk [] (bitEncode l₁ ++ bitEncode l₂) [] []⟩ := by
    simp only [haltList, AppendTM.tm, bitEncode_append]; congr 1; funext k; cases k <;> rfl
  have hrun := ((h1.trans h2).trans h3).trans h4
  erw [← hinit, ← hhalt] at hrun
  exact ⟨_, by simp; omega, hrun⟩

end Cslib.Complexity.PolyTimeCore
