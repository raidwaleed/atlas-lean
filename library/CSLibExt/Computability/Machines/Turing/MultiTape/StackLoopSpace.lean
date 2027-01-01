/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.Relabel
public import MathlibExt.Computability.TuringMachine.Program
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2MultiTapeFinite
import MathlibExt.Computability.TuringMachine.ExactStackEmbedding
import Mathlib.Tactic.Ring

/-!
# Space of iterated multi-stack computations

A program for a binary multi-stack machine which maps a word on one stack to a word on another
stack can be iterated by one finite multi-tape Turing machine
(`Cslib.Turing.MultiTapeTM.StackLoop.exists_loop_machine`). The work space depends on the lengths
of the intermediate words and on the time of one round, not on the number of rounds. The first
bit of each intermediate word says whether the iteration goes on.

Source: derived here.
-/

namespace Cslib.Turing.MultiTapeTM.StackLoop

open _root_.Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.TM2ToMultiTape Cslib.Complexity.ClosestWorkTape

set_option autoImplicit false

/-! ### Runs that stay in a window -/

section Window

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

-- The machine runs from `c` to `c'` with all work heads within distance `s` of the origin.
private def Within (T : MultiTapeTM k Symbol State) (s : ℕ) (c c' : Cfg k Symbol State input) :
    Prop :=
  ∃ t, T.runFrom c t = c' ∧ ∀ u ≤ t, ∀ i, ((T.runFrom c u).workTapePos i).natAbs ≤ s

private theorem Within.trans {T : MultiTapeTM k Symbol State} {s : ℕ}
    {a b c : Cfg k Symbol State input} (h₁ : Within T s a b) (h₂ : Within T s b c) :
    Within T s a c := by
  obtain ⟨t, rfl, ht⟩ := h₁
  obtain ⟨u, rfl, hu⟩ := h₂
  refine ⟨t + u, MultiTapeTM.runFrom_add _ _ _, fun v hv i => ?_⟩
  rcases le_total v t with h | h
  · exact ht v h i
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [MultiTapeTM.runFrom_add]
    exact hu w (by omega) i

private theorem natAbs_runFrom_le (T : MultiTapeTM k Symbol State) (c : Cfg k Symbol State input)
    {B : ℕ} (hB : ∀ i, (c.workTapePos i).natAbs ≤ B) (t : ℕ) (i : Fin k) :
    ((T.runFrom c t).workTapePos i).natAbs ≤ B + t := by
  induction t with
  | zero => exact hB i
  | succ t ih =>
    rw [MultiTapeTM.runFrom_succ]
    cases h : (T.runFrom c t).state with
    | none => rw [MultiTapeTM.step_of_halt h]; omega
    | some q =>
      rw [MultiTapeTM.step_of_state h]
      have := workTapePos_apply_le (T.tr q (T.runFrom c t).inputSymbol
        (T.runFrom c t).workTapeSymbols) (T.runFrom c t) i
      rw [abs_le] at this
      omega

private theorem Within.of_steps (T : MultiTapeTM k Symbol State) (c : Cfg k Symbol State input)
    {B t s : ℕ} (hB : ∀ i, (c.workTapePos i).natAbs ≤ B) (hs : B + t ≤ s) :
    Within T s c (T.runFrom c t) :=
  ⟨t, rfl, fun u hu i => (natAbs_runFrom_le T c hB u i).trans (by omega)⟩

private theorem Within.computes {T : MultiTapeTM k Symbol State} {s : ℕ}
    {c : Cfg k Symbol State input} (h : Within T s (T.initCfg input) c) (hc : c.Halted)
    {o : List Symbol} (ho : c.output = o) :
    ∃ t, T.ComputesInTimeAndSpace input o t (k * (2 * s + 1)) := by
  obtain ⟨t, rfl, ht⟩ := h
  refine ⟨t, MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mpr
    ⟨MultiTapeNTM.RunPath.ofDeterministic T (T.initCfg input) t, rfl, hc, ho, le_rfl, ?_⟩⟩
  apply MultiTapeNTM.RunPath.InWindow.space_le
  rintro _ ⟨n, rfl⟩ i
  rw [mem_window]
  exact ht n (Nat.lt_succ_iff.mp n.isLt) i

end Window

/-! ### Head positions of the stack interpreter -/

section Heads

-- The nonblank cells are exactly `0, …, h - 1`, and the head is `δ` cells left of cell `h`.
private def TapeInv (tape : ℤ → Option Bool) (pos δ : ℤ) : Prop :=
  ∃ h : ℕ, (∀ z, tape z = none ↔ z < 0 ∨ (h : ℤ) ≤ z) ∧ pos = h - δ

private theorem TapeInv.push {t : ℤ → Option Bool} {p : ℤ} (h : TapeInv t p 0) (b : Bool) :
    TapeInv (update t p (some b)) (p + 1) 0 := by
  obtain ⟨h, ht, rfl⟩ := h
  refine ⟨h + 1, fun z => ?_, by push_cast; ring⟩
  by_cases hz : z = (h : ℤ) - 0
  · subst hz; simp
  · rw [update_of_ne hz, ht]; push_cast; omega

private theorem TapeInv.erase {t : ℤ → Option Bool} {p : ℤ} (h : TapeInv t p 1)
    (hp : t p ≠ none) : TapeInv (update t p none) p 0 := by
  obtain ⟨h, ht, rfl⟩ := h
  have h0 : 0 < h := by
    by_contra hh
    exact hp ((ht _).mpr (by omega))
  refine ⟨h - 1, fun z => ?_, by omega⟩
  by_cases hz : z = (h : ℤ) - 1
  · subst hz; simp; omega
  · rw [update_of_ne hz, ht]; omega

private theorem TapeInv.shift {t : ℤ → Option Bool} {p δ p' δ' : ℤ} (h : TapeInv t p δ)
    (he : p + δ = p' + δ') : TapeInv t p' δ' := by
  obtain ⟨h, ht, rfl⟩ := h
  exact ⟨h, ht, by omega⟩

variable {k : ℕ} {Λ σ : Type} {input : List Bool}
variable (M : Λ → Stmt k Λ σ) (start : Λ) (initial : σ) (iIn iOut : Fin k)

-- Whether the head of tape `i` is one cell below its usual position in a control state.
private def low : Control k Λ σ → Fin k → Prop
  | .read (.peek j _ _) _, i => i = j
  | .read (.pop j _ _) _, i => i = j
  | .emit, i => i = iOut
  | _, _ => False

open Classical in
private def Inv (c : Cfg k Bool (Control k Λ σ) input) : Prop :=
  ∀ i, (c.state = none ∧ ∃ δ, TapeInv (c.workTapes i) (c.workTapePos i) δ) ∨
    ∃ q, c.state = some q ∧
      TapeInv (c.workTapes i) (c.workTapePos i) (if low iOut q i then 1 else 0)

private theorem inv_init : Inv iOut ((machine M start initial iIn iOut).initCfg input) := by
  intro i
  refine .inr ⟨.scan, rfl, 0, fun z => ?_, by simp [low, Cfg.init]⟩
  simp [Cfg.init]; omega

private theorem inv_step (c : Cfg k Bool (Control k Λ σ) input) (h : Inv iOut c) :
    Inv iOut ((machine M start initial iIn iOut).step c) := by
  classical
  cases hq : c.state with
  | none => rwa [MultiTapeTM.step_of_halt hq]
  | some q =>
    rw [MultiTapeTM.step_of_state hq, machine, MultiTapeTM.tr_ofTr]
    intro i
    have hi : TapeInv (c.workTapes i) (c.workTapePos i) (if low iOut q i then 1 else 0) := by
      rcases h i with h | ⟨q', hq', h⟩
      · rw [hq] at h; exact absurd h.1 (by simp)
      · rw [hq] at hq'; cases hq'; exact h
    cases q with
    | scan =>
      simp only [low, ↓reduceIte] at hi
      cases c.inputSymbol <;> exact .inr ⟨_, rfl, by simpa [tr, jump, Action.apply, low] using hi⟩
    | copy =>
      simp only [low, ↓reduceIte] at hi
      cases c.inputSymbol with
      | none => exact .inr ⟨_, rfl, by simpa [tr, jump, Action.apply, low] using hi⟩
      | some b =>
        refine .inr ⟨_, rfl, ?_⟩
        by_cases hh : i = iIn
        · subst hh; simpa [tr, workAction, Action.apply, low] using hi.push b
        · simpa [tr, workAction, Action.apply, low, update_of_ne hh] using hi
    | flush =>
      simp only [low, ↓reduceIte] at hi
      refine .inr ⟨_, rfl, ?_⟩
      by_cases hh : i = iOut
      · subst hh; simpa [tr, workAction, Action.apply, low] using hi.shift (by simp)
      · simpa [tr, workAction, Action.apply, low, update_of_ne hh, hh] using hi
    | emit =>
      cases hw : c.workTapeSymbols iOut with
      | none => exact .inl ⟨by simp [tr, hw, jump, Action.apply], _, by
          simpa [tr, hw, jump, Action.apply] using hi⟩
      | some b =>
        refine .inr ⟨.flush, by simp [tr, hw, Action.apply], ?_⟩
        by_cases hh : i = iOut
        · subst hh
          simp only [low, ↓reduceIte] at hi
          have := hi.erase (by rw [show c.workTapes i (c.workTapePos i) = _ from hw]; simp)
          simpa [tr, hw, workAction, Action.apply, low] using this
        · simp only [low, hh, ↓reduceIte] at hi
          simpa [tr, hw, workAction, Action.apply, low, update_of_ne hh] using hi
    | eval s v =>
      simp only [low, ↓reduceIte] at hi
      cases s with
      | push j f s =>
        refine .inr ⟨_, rfl, ?_⟩
        by_cases hh : i = j
        · subst hh; simpa [tr, workAction, Action.apply, low] using hi.push (f v)
        · simpa [tr, workAction, Action.apply, low, update_of_ne hh] using hi
      | peek j f s =>
        refine .inr ⟨_, rfl, ?_⟩
        by_cases hh : i = j
        · subst hh; simpa [tr, workAction, Action.apply, low] using hi.shift (by simp)
        · simpa [tr, workAction, Action.apply, low, update_of_ne hh, hh] using hi
      | pop j f s =>
        refine .inr ⟨_, rfl, ?_⟩
        by_cases hh : i = j
        · subst hh; simpa [tr, workAction, Action.apply, low] using hi.shift (by simp)
        · simpa [tr, workAction, Action.apply, low, update_of_ne hh, hh] using hi
      | load f s => exact .inr ⟨_, rfl, by simpa [tr, jump, Action.apply, low] using hi⟩
      | branch f s t => exact .inr ⟨_, rfl, by simpa [tr, jump, Action.apply, low] using hi⟩
      | goto f => exact .inr ⟨_, rfl, by simpa [tr, jump, Action.apply, low] using hi⟩
      | halt => exact .inr ⟨_, rfl, by simpa [tr, jump, Action.apply, low] using hi⟩
    | read s v =>
      cases s with
      | peek j f s =>
        refine .inr ⟨_, rfl, ?_⟩
        by_cases hh : i = j
        · subst hh
          simp only [low, ↓reduceIte] at hi
          simpa [tr, workAction, Action.apply, low] using hi.shift (by simp)
        · simp only [low, hh, ↓reduceIte] at hi
          simpa [tr, workAction, Action.apply, low, update_of_ne hh] using hi
      | pop j f s =>
        refine .inr ⟨_, rfl, ?_⟩
        by_cases hh : i = j
        · subst hh
          simp only [low, ↓reduceIte] at hi
          cases hw : c.workTapeSymbols i with
          | none =>
            simpa [tr, hw, finishPop, workAction, Action.apply, low] using hi.shift (by simp)
          | some b =>
            have := hi.erase (by rw [show c.workTapes i (c.workTapePos i) = _ from hw]; simp)
            simpa [tr, hw, finishPop, workAction, Action.apply, low] using this
        · simp only [low, hh, ↓reduceIte] at hi
          simpa [tr, workAction, Action.apply, low, update_of_ne hh] using hi
      | push j f s => exact .inl ⟨rfl, _, by simpa [tr, jump, Action.apply] using hi⟩
      | load f s => exact .inl ⟨rfl, _, by simpa [tr, jump, Action.apply] using hi⟩
      | branch f s t => exact .inl ⟨rfl, _, by simpa [tr, jump, Action.apply] using hi⟩
      | goto f => exact .inl ⟨rfl, _, by simpa [tr, jump, Action.apply] using hi⟩
      | halt => exact .inl ⟨rfl, _, by simpa [tr, jump, Action.apply] using hi⟩

private theorem inv_run (c : Cfg k Bool (Control k Λ σ) input) (h : Inv iOut c) (t : ℕ) :
    Inv iOut ((machine M start initial iIn iOut).runFrom c t) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [MultiTapeTM.runFrom_succ]; exact inv_step M start initial iIn iOut _ ih

-- At a step boundary of the stack machine every head is at the height of its stack.
private theorem natAbs_pos_le {d : StackCfg k Λ σ} {c : Cfg k Bool (Control k Λ σ) input}
    (hr : Represents M d c) (hi : Inv iOut c) (i : Fin k) :
    (c.workTapePos i).natAbs ≤ (d.stk i).length := by
  classical
  have hq := hr.1
  obtain ⟨h, ht, hp⟩ : TapeInv (c.workTapes i) (c.workTapePos i) 0 := by
    rcases hi i with h | ⟨q, hq', h⟩
    · rw [hq] at h; exact absurd h.1 (by simp)
    · rw [hq, Option.some.injEq] at hq'
      subst hq'
      have hl : ¬ low iOut (entry M d.l d.var) i := by
        cases d.l <;> simp [entry, low]
      simpa [hl] using h
  have hb := (hr.2 i).below (d.stk i).length
  rw [List.getElem?_eq_none le_rfl, ht, hp] at hb
  omega

end Heads

/-! ### The loop around a binary stack machine -/

section Loop

variable {K Λ : Type} [DecidableEq K]

-- Control labels of the loop: tag the input, test the output, and the two copy loops.
private inductive Ctl
  | ini | head | cp | rst

private instance instFiniteCtl : Finite Ctl :=
  .of_injective (fun | .ini => (0 : Fin 4) | .head => 1 | .cp => 2 | .rst => 3) fun a b h => by
    cases a <;> cases b <;> simp_all

private abbrev LStmt (K Λ : Type) := TM2.Stmt (fun _ : Option K => Bool) (Λ ⊕ Ctl) Bool

-- A statement of the inner machine, with halting replaced by a jump to the output test.
private def lift : TM2.Stmt (fun _ : K => Bool) Λ Bool → LStmt K Λ
  | .push k f q => .push (some k) f (lift q)
  | .peek k f q => .peek (some k) f (lift q)
  | .pop k f q => .pop (some k) f (lift q)
  | .load f q => .load f (lift q)
  | .branch f q r => .branch f (lift q) (lift r)
  | .goto f => .goto fun v => .inl (f v)
  | .halt => .goto fun _ => .inr .head

variable (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool) (main : Λ) (k₀ k₁ : K)

private def loopProg : Λ ⊕ Ctl → LStmt K Λ
  | .inl l => lift (P l)
  | .inr .ini => .push (some k₀) (fun _ => true) (.goto fun _ => .inl main)
  | .inr .head => .pop (some k₁) (fun _ o => o.getD false) <| .branch id .halt <|
      .push (some k₁) (fun _ => false) (.goto fun _ => .inr .cp)
  | .inr .cp => .peek (some k₁) (fun _ o => o.isSome) <| .branch id
      (.pop (some k₁) (fun _ o => o.getD false) (.push none id (.goto fun _ => .inr .cp)))
      (.goto fun _ => .inr .rst)
  | .inr .rst => .peek none (fun _ o => o.isSome) <| .branch id
      (.pop none (fun _ o => o.getD false) (.push (some k₀) id (.goto fun _ => .inr .rst)))
      (.goto fun _ => .inl main)

-- Stacks of the loop: those of the inner machine and the scratch stack.
private def mk (S : K → List Bool) (t : List Bool) : Option K → List Bool
  | some k => S k
  | none => t

private theorem update_mk_some (S : K → List Bool) (t : List Bool) (k : K) (l : List Bool) :
    update (mk S t) (some k) l = mk (update S k l) t := by
  funext j
  cases j with
  | none => rfl
  | some j =>
    by_cases h : j = k
    · subst h; simp [mk]
    · simp [mk, h]

private theorem update_mk_none (S : K → List Bool) (t l : List Bool) :
    update (mk S t) none l = mk S l := by
  funext j; cases j <;> simp [mk]

private def lab : Option Λ → Λ ⊕ Ctl
  | some l => .inl l
  | none => .inr .head

private theorem stepAux_lift (q : TM2.Stmt (fun _ : K => Bool) Λ Bool) (v : Bool)
    (S : K → List Bool) (t : List Bool) :
    TM2.stepAux (lift q) v (mk S t) = ⟨some (lab (TM2.stepAux q v S).l),
      (TM2.stepAux q v S).var, mk (TM2.stepAux q v S).stk t⟩ := by
  induction q generalizing v S with
  | push k f q ih => simp only [lift, TM2.stepAux, ← ih, ← update_mk_some]; rfl
  | peek k f q ih => simp only [lift, TM2.stepAux, ← ih]; rfl
  | pop k f q ih => simp only [lift, TM2.stepAux, ← ih, ← update_mk_some]; rfl
  | load f q ih => simp only [lift, TM2.stepAux, ← ih]
  | branch f q r ih₁ ih₂ => simp only [lift, TM2.stepAux]; cases f v <;> simp [ih₁, ih₂]
  | goto f => rfl
  | halt => rfl

private abbrev LCfg (K Λ : Type) := TM2.Cfg (fun _ : Option K => Bool) (Λ ⊕ Ctl) Bool

private theorem run_lift {n : ℕ} {c d : TM2.Cfg (fun _ : K => Bool) Λ Bool} (h : Run P n c d) :
    Run (loopProg P main k₀ k₁) n ⟨some (lab c.l), c.var, mk c.stk []⟩
      ⟨some (lab d.l), d.var, mk d.stk []⟩ := by
  induction n generalizing c with
  | zero => cases Option.some.inj h; exact Run.zero _
  | succ n ih =>
    unfold Run at h
    rw [iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      change (flip bind (TM2.step P))^[n] none = some d at h
      rw [MetaMathlibExt.TM2Program.iter_none] at h
      cases h
    | some l => exact Run.head (congrArg some (stepAux_lift (P l) v S [])) (ih h)

private theorem cp_run (xs t : List Bool) (S : K → List Bool) (hS : S k₁ = xs) (v : Bool) :
    ∃ v', RunLe (loopProg P main k₀ k₁) (xs.length + 1) ⟨some (.inr .cp), v, mk S t⟩
      ⟨some (.inr .rst), v', mk (update S k₁ []) (xs.reverse ++ t)⟩ := by
  induction xs generalizing S t v with
  | nil =>
    refine ⟨false, 1, by simp, Run.single ?_⟩
    have : update S k₁ [] = S := by rw [← hS, update_eq_self]
    simp [loopProg, TM2.stepAux, mk, hS, this]
  | cons x xs ih =>
    obtain ⟨v', n, hn, h⟩ := ih (x :: t) (update S k₁ xs) (update_self _ _ _) x
    refine ⟨v', n + 1, by simpa using hn, Run.head ?_ (by simpa [update_idem] using h)⟩
    simp [TM2.step, loopProg, TM2.stepAux, mk, hS, update_mk_some, update_mk_none]

private theorem rst_run (t : List Bool) (S : K → List Bool) (v : Bool) :
    RunLe (loopProg P main k₀ k₁) (t.length + 1) ⟨some (.inr .rst), v, mk S t⟩
      ⟨some (.inl main), false, mk (update S k₀ (t.reverse ++ S k₀)) []⟩ := by
  induction t generalizing S v with
  | nil =>
    refine ⟨1, by simp, Run.single ?_⟩
    simp [loopProg, TM2.stepAux, mk]
  | cons x t ih =>
    obtain ⟨n, hn, h⟩ := ih (update S k₀ (x :: S k₀)) x
    refine ⟨n + 1, by simpa using hn, Run.head ?_ (by simpa [update_idem] using h)⟩
    simp [TM2.step, loopProg, TM2.stepAux, mk, update_mk_some, update_mk_none]

-- One word on stack `k`, every other stack empty.
private def one (k : K) (x : List Bool) : K → List Bool := update (fun _ => []) k x

private theorem update_one (k : K) (x y : List Bool) : update (one k x) k y = one k y := by
  simp [one, update_idem]

private theorem ini_run (x : List Bool) :
    RunLe (loopProg P main k₀ k₁) 1 ⟨some (.inr .ini), false, mk (one k₀ x) []⟩
      ⟨some (.inl main), false, mk (one k₀ (true :: x)) []⟩ :=
  ⟨1, le_rfl, Run.single (by
    simp [loopProg, TM2.stepAux, mk, update_mk_some, one, update_idem])⟩

private theorem round_run {B : ℕ} {y z : List Bool} {v : Bool}
    (h : RunLe P B ⟨some main, false, one k₀ y⟩ ⟨none, v, one k₁ (false :: z)⟩) :
    RunLe (loopProg P main k₀ k₁) (B + (1 + ((z.length + 2) + (z.length + 2))))
      ⟨some (.inl main), false, mk (one k₀ y) []⟩
      ⟨some (.inl main), false, mk (one k₀ (false :: z)) []⟩ := by
  obtain ⟨n, hn, h⟩ := h
  have h₁ : RunLe (loopProg P main k₀ k₁) B _ _ := ⟨n, hn, run_lift P main k₀ k₁ h⟩
  have h₂ : RunLe (loopProg P main k₀ k₁) 1
      ⟨some (.inr .head), v, mk (one k₁ (false :: z)) []⟩
      ⟨some (.inr .cp), false, mk (one k₁ (false :: z)) []⟩ :=
    ⟨1, le_rfl, Run.single (by
      simp [loopProg, TM2.stepAux, mk, update_mk_some, one, update_idem])⟩
  obtain ⟨v', h₃⟩ := cp_run P main k₀ k₁ (false :: z) [] (one k₁ (false :: z))
    (by simp [one]) false
  have h₄ := rst_run P main k₀ k₁ ((false :: z).reverse ++ []) (one k₁ []) v'
  have he : (one k₁ [] : K → List Bool) = fun _ => [] := update_eq_self k₁ _
  have h₅ : update (one k₁ []) k₀ (((false :: z).reverse ++ []).reverse ++ one k₁ [] k₀) =
      one k₀ (false :: z) := by rw [he]; simp [one]
  rw [update_one] at h₃
  rw [h₅] at h₄
  exact (h₁.trans (h₂.trans (h₃.trans h₄))).mono (by simp)

private theorem stop_run {B : ℕ} {y z : List Bool} {v : Bool}
    (h : RunLe P B ⟨some main, false, one k₀ y⟩ ⟨none, v, one k₁ (true :: z)⟩) :
    RunLe (loopProg P main k₀ k₁) (B + 1)
      ⟨some (.inl main), false, mk (one k₀ y) []⟩ ⟨none, true, mk (one k₁ z) []⟩ := by
  obtain ⟨n, hn, h⟩ := h
  have h₁ : RunLe (loopProg P main k₀ k₁) B _ _ := ⟨n, hn, run_lift P main k₀ k₁ h⟩
  refine h₁.trans ⟨1, le_rfl, Run.single ?_⟩
  simp [loopProg, TM2.stepAux, mk, update_mk_some, one, update_idem, lab]

end Loop

/-! ### Transfer to the multi-tape machine -/

section Transfer

variable {K Λ : Type} [DecidableEq K] {k : ℕ} (e : K ≃ Fin k)
  (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool)

private def emb : SEmb (fun _ : K => Bool) (fun _ : Fin k => Bool) :=
  ⟨e, e.injective, fun _ => Equiv.refl _⟩

private def numbered (l : Λ) : Stmt k Λ Bool := mapS (emb e) id (M l)

private theorem run_numbered {B : ℕ} {l l' : Option Λ} {v v' : Bool} {S T : K → List Bool}
    (h : RunLe M B ⟨l, v, S⟩ ⟨l', v', T⟩) :
    RunLe (numbered e M) B ⟨l, v, S ∘ e.symm⟩ ⟨l', v', T ∘ e.symm⟩ := by
  obtain ⟨T', h, hT, -⟩ := runLe_embed_exact (emb e) id (M' := numbered e M) (fun _ => rfl) h
    (S' := S ∘ e.symm) (fun k => by simp [emb])
  have : T' = T ∘ e.symm := by
    funext i
    have := hT (e.symm i)
    simpa [emb] using this
  simpa [this] using h

private theorem one_numbered (k : K) (x : List Bool) :
    one k x ∘ e.symm = loaded (e k) x := by
  funext i
  by_cases h : i = e k
  · subst h; simp [one, loaded]
  · have : e.symm i ≠ k := fun hh => h (by simp [← hh])
    simp [one, loaded, h, this]

end Transfer

private theorem mk_one {K : Type} [DecidableEq K] (k : K) (x : List Bool) :
    mk (one k x) [] = one (some k) x := by
  funext j
  cases j with
  | none => simp [mk, one]
  | some j => by_cases h : j = k <;> simp [mk, one, h]

section Machine

variable {k : ℕ} {Λ : Type} {input : List Bool}
variable (M : Λ → Stmt k Λ Bool) (start : Λ) (iIn iOut : Fin k)

-- A bounded run of the stack machine keeps the heads of its interpreter in a window.
private theorem advance [Fintype Λ] {d d' : StackCfg k Λ Bool}
    {c : Cfg k Bool (Control k Λ Bool) input} (hr : Represents M d c) (hi : Inv iOut c)
    {H Q S : ℕ} (hH : ∀ i, (d.stk i).length ≤ H) (h : RunLe M Q d d')
    (hS : H + cycleBound M * Q ≤ S) :
    ∃ c', Within (machine M start false iIn iOut) S c c' ∧ Represents M d' c' ∧
      c'.output = c.output ∧ Inv iOut c' := by
  obtain ⟨t, ht, hr', ho⟩ := run_le M start false iIn iOut h c hr
  exact ⟨_, Within.of_steps _ c (fun i => (natAbs_pos_le M iOut hr hi i).trans (hH i)) (by omega),
    hr', ho, inv_run M start false iIn iOut c hi t⟩

private theorem isRelabelling {N : ℕ} (f : Live M ≃ Fin N) :
    IsRelabelling (fun j => (f.symm j).val) (finMachine M start false iIn iOut f)
      (machine M start false iIn iOut) where
  q₀ := by simp [finMachine, machine]
  tr q a w := by
    simp only [finMachine, machine, MultiTapeTM.tr_ofTr, finTr, relabelAction]
    have key (q : Option (Control k Λ Bool)) (h : ∀ r, r ∈ q → Supported M r) :
        (q.pmap (fun q h => f ⟨q, h⟩) h).map (fun j => (f.symm j).val) = q := by
      cases q <;> simp
    rw [key]

private theorem length_loaded_le (i j : Fin k) (x : List Bool) :
    (loaded i x j).length ≤ x.length := by
  by_cases h : j = i
  · subst h; simp [loaded]
  · simp [loaded, h]

end Machine

/-- **Work space of an iterated stack machine.** The number
$k\,(2\,(2(n + 1) + 3B + c\,(T + 2B + 5) + 2) + 1)$, for natural numbers $k$, $c$, $n$, $B$ and
$T$. It is the bound on the number of work cells in `exists_loop_machine`, for a Turing machine with
$k$ work tapes and the constant $c$ of that result, an input of length $n$, intermediate words of
length at most $B$ and rounds of at most $T$ steps. -/
@[expose] public def loopSpace (k c n B T : ℕ) : ℕ :=
  k * (2 * (2 * (n + 1) + 3 * B + c * (T + 2 * B + 5) + 2) + 1)

/-- **Iterating a stack machine in bounded space.** Let $P$ be a program for a binary multi-stack
machine with finitely many stacks, finitely many labels and a Boolean internal state, let $q$ be a
label, and let $k_0$ and $k_1$ be stacks. Then there are natural numbers $k$, $N$ and $c$ and one
deterministic Turing machine with $k$ work tapes, $N$ states and the Boolean alphabet such that the
following holds for all bitstrings $x$ and $z$ and all natural numbers $B$, $T$ and $m > 0$. Suppose
that there are bitstrings $s_0, \dots, s_m$ of length at most $B$ such that

* $s_0$ is the bit $1$ followed by $x$, and $s_m$ is the bit $1$ followed by $z$;
* $s_i$ starts with the bit $0$ for $0 < i < m$;
* for every $i < m$, the program $P$, started at label $q$ with internal state false, with $s_i$ on
  stack $k_0$ and with all other stacks empty, halts after at most $T$ steps with $s_{i+1}$ on stack
  $k_1$ and all other stacks empty.

Then the Turing machine halts on input $x$ with output $z$, and it uses at most
$k\,(2\,(2(|x| + 1) + 3B + c\,(T + 2B + 5) + 2) + 1)$ work cells.

The space bound does not depend on the number $m$ of rounds.

Source: derived here. -/
public theorem exists_loop_machine {K Λ : Type} [DecidableEq K] [Finite K] [Finite Λ]
    (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool) (main : Λ) (k₀ k₁ : K) :
    ∃ (k N c : ℕ) (tm : MultiTapeTM k Bool (Fin N)),
      ∀ (x z : List Bool) (B T m : ℕ) (s : ℕ → List Bool), s 0 = true :: x →
        (∀ i < m, ∃ v, RunLe P T ⟨some main, false, update (fun _ => []) k₀ (s i)⟩
          ⟨none, v, update (fun _ => []) k₁ (s (i + 1))⟩) →
        (∀ i, 0 < i → i < m → ∃ w, s i = false :: w) → 0 < m → s m = true :: z →
        (∀ i ≤ m, (s i).length ≤ B) →
        ∃ t, tm.ComputesInTimeAndSpace x z t (loopSpace k c x.length B T) := by
  classical
  let _ := Fintype.ofFinite (Λ ⊕ Ctl)
  let _ := Fintype.ofFinite K
  let e := Fintype.equivFin (Option K)
  let M := numbered e (loopProg P main k₀ k₁)
  let start : Λ ⊕ Ctl := .inr .ini
  let iIn := e (some k₀)
  let iOut := e (some k₁)
  obtain ⟨N, ⟨f⟩⟩ := Finite.exists_equiv_fin (Live M)
  let g := machine M start false iIn iOut
  refine ⟨_, N, cycleBound M, finMachine M start false iIn iOut f,
    fun x z B T m s h0 hs hf hm hz hB => ?_⟩
  have hrel := isRelabelling M start iIn iOut f
  suffices ∃ t, g.ComputesInTimeAndSpace x z t (loopSpace _ (cycleBound M) x.length B T) by
    simpa only [MultiTapeTM.ComputesInTimeAndSpace, g, hrel.computes_iff, hrel.runsInTime_iff,
      hrel.runsInSpace_iff] using this
  set S := 2 * (x.length + 1) + 3 * B + cycleBound M * (T + 2 * B + 5) + 2 with hS
  have hx : x.length + 1 ≤ B := by simpa [h0] using hB 0 (Nat.zero_le _)
  -- the state of the interpreter at the start of round `i`
  have key : ∀ i < m, ∃ c, Within g S (g.initCfg x) c ∧
      Represents M ⟨some (.inl main), false, loaded iIn (s i)⟩ c ∧ c.output = [] ∧ Inv iOut c := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨hr, ho⟩ := load_input M start false iIn iOut (input := x)
      have hi := inv_run M start false iIn iOut _ (inv_init M start false iIn iOut (input := x))
        (x.length + 1 + (x.length + 1))
      have hw : Within g S (g.initCfg x) (g.runFrom (g.initCfg x)
          (x.length + 1 + (x.length + 1))) :=
        Within.of_steps g _ (B := 0) (by simp [g, Cfg.init]) (by omega)
      have h₁ := run_numbered e _ (ini_run P main k₀ k₁ x)
      rw [mk_one, mk_one, one_numbered, one_numbered] at h₁
      obtain ⟨c, hc, hr', ho', hi'⟩ := advance M start iIn iOut hr hi
        (length_loaded_le iIn · x) h₁ (S := S) (by
          have := Nat.mul_le_mul_left (cycleBound M) (show 1 ≤ T + 2 * B + 5 by omega)
          omega)
      exact ⟨c, hw.trans hc, by rwa [h0], ho'.trans ho, hi'⟩
    | succ i ih =>
      intro hi
      obtain ⟨c, hc, hr, ho, hinv⟩ := ih (by omega)
      obtain ⟨w, hw⟩ := hf (i + 1) (by omega) hi
      obtain ⟨v, hv⟩ := hs i (by omega)
      rw [hw] at hv
      have h₁ := run_numbered e _ (round_run P main k₀ k₁ hv)
      rw [mk_one, mk_one, one_numbered, one_numbered, ← hw] at h₁
      have hl : w.length + 1 ≤ B := by simpa [hw] using hB (i + 1) (by omega)
      obtain ⟨c', hc', hr', ho', hi'⟩ := advance M start iIn iOut hr hinv
        (fun j => (length_loaded_le iIn j _).trans (hB i (by omega))) h₁ (S := S) (by
          have : T + (1 + (w.length + 2 + (w.length + 2))) ≤ T + 2 * B + 5 := by omega
          have := Nat.mul_le_mul_left (cycleBound M) this
          omega)
      exact ⟨c', hc.trans hc', hr', ho'.trans ho, hi'⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c, hc, hr, ho, hinv⟩ := key n (by omega)
  obtain ⟨v, hv⟩ := hs n (by omega)
  rw [hz] at hv
  have h₁ := run_numbered e _ (stop_run P main k₀ k₁ hv)
  rw [mk_one, mk_one, one_numbered, one_numbered] at h₁
  have hl : z.length + 1 ≤ B := by simpa [hz] using hB (n + 1) le_rfl
  obtain ⟨c', hc', hr', ho', hi'⟩ := advance M start iIn iOut hr hinv
    (fun j => (length_loaded_le iIn j _).trans (hB n (by omega))) h₁ (S := S) (by
      have : T + 1 ≤ T + 2 * B + 5 := by omega
      have := Nat.mul_le_mul_left (cycleBound M) this
      omega)
  obtain ⟨hh, hout⟩ := flush_output M start false iIn iOut _ z c' hr'.1 hr'.2
    (by simp [loaded, iOut])
  have hw : Within g S c' (g.runFrom c' (2 * z.length + 2)) :=
    Within.of_steps g _ (B := B) (fun i => (natAbs_pos_le M iOut hr' hi' i).trans
      ((length_loaded_le iOut i z).trans (by omega))) (by omega)
  exact ((hc.trans hc').trans hw).computes hh (by rw [hout, ho', ho]; rfl)

end Cslib.Turing.MultiTapeTM.StackLoop
