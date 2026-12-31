/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.WalkCoverSafeSequences
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Inserting an empty loop preheader

A run records every visited node and store. A finite run ends at a return instruction, with
its value recorded in all remaining slots. These slots are not further program states.
`skip_contraction` identifies exactly the slots retained when deleting the fresh skip node.
-/

@[expose] public section

namespace Cslib.Languages.PreheaderSkip

variable {N M X V A : Type*}

/-- A pure expression with result type `A`. Its evaluator sees only the variables it reads. -/
structure Expr (X V A : Type*) where
  reads : Set X
  eval : (reads → V) → A

/-- Evaluate an expression in a total store. -/
def Expr.value (e : Expr X V A) (s : X → V) : A := e.eval fun x => s x

/-- An instruction carries its targets, in true-then-false order for a branch. -/
inductive Instr (N X V : Type*) where
  | assign (x : X) (e : Expr X V V) (next : N)
  | skip (next : N)
  | branch (test : Expr X V Bool) (yes no : N)
  | ret (e : Expr X V V)

/-- A graph with an entry and one instruction per node. -/
structure Program (N X V : Type*) where
  start : N
  code : N → Instr N X V

/-- A program state or the return value marking the end of the run. -/
inductive Frame (N X V : Type*) where
  | state (pc : N) (store : X → V)
  | result (value : V)

/-- Change node names without changing the store or a result. -/
def Frame.map (f : N → M) : Frame N X V → Frame M X V
  | .state n s => .state (f n) s
  | .result v => .result v

/-- A state at the fresh node `none`, as opposed to an old state or a return value. -/
def Frame.IsFresh (x : Frame (Option N) X V) : Prop := ∃ s, x = .state none s

open Classical in
/-- Execute one instruction in the current store. Return values persist as padding. -/
noncomputable def Program.step (P : Program N X V) : Frame N X V → Frame N X V
  | .result v => .result v
  | .state n s => match P.code n with
    | .assign x e w => .state w (Function.update s x (e.value s))
    | .skip w => .state w s
    | .branch b y z => .state (if b.value s then y else z) s
    | .ret e => .result (e.value s)

/-- A maximal run from the entry with initial store `s`. The recurrence forces every step
until a return, and excludes arbitrary continuations after a return. -/
def Run (P : Program N X V) (s : X → V) :=
  {u : ℕ → Frame N X V // u 0 = .state P.start s ∧ ∀ i, u (i + 1) = P.step (u i)}

/-- Rename all outgoing edges of one instruction, including both branch targets. -/
def Instr.map (f : N → M) : Instr N X V → Instr M X V
  | .assign x e w => .assign x e (f w)
  | .skip w => .skip (f w)
  | .branch b y z => .branch b (f y) (f z)
  | .ret e => .ret e

open Classical in
/-- Insert a skip to `h` at `none`. Redirect edges to `h` only from outside `L`, and
redirect the initial entry if the program starts at `h`. -/
noncomputable def Program.insert (P : Program N X V) (L : Set N) (h : N) :
    Program (Option N) X V where
  start := if P.start = h then none else some P.start
  code
    | none => .skip (some h)
    | some n => (P.code n).map fun w => if n ∉ L ∧ w = h then none else some w

variable {P : Program N X V} {L : Set N} {h : N} {s : X → V}

open Classical in
private noncomputable def pick (u : ℕ → Frame (Option N) X V) (j : ℕ) : ℕ :=
  if (u j).IsFresh then j + 1 else j

private noncomputable def time (u : ℕ → Frame (Option N) X V) : ℕ → ℕ
  | 0 => pick u 0
  | i + 1 => pick u (time u i + 1)

private theorem coverage (u : ℕ → Frame (Option N) X V) (j : ℕ) :
    j ∈ Set.range (time u) ∨ ((u j).IsFresh ∧ j + 1 ∈ Set.range (time u)) := by
  have visit (k : ℕ) (hk : pick u k ∈ Set.range (time u)) :
      k ∈ Set.range (time u) ∨ ((u k).IsFresh ∧ k + 1 ∈ Set.range (time u)) := by
    unfold pick at hk
    split at hk
    · exact .inr ⟨by assumption, hk⟩
    · exact .inl hk
  induction j with
  | zero => exact visit 0 ⟨0, rfl⟩
  | succ j ih =>
    rcases ih with ⟨i, rfl⟩ | ⟨_, hj⟩
    · exact visit _ ⟨i + 1, rfl⟩
    · exact .inl hj

private theorem step_map (P : Program N X V) (L : Set N) (h : N) (x : Frame N X V) :
    ((P.insert L h).step (x.map some)).map (·.getD h) = P.step x := by
  classical
  cases x with
  | result => rfl
  | state n s =>
    have decode (w : N) : (if n ∉ L ∧ w = h then none else some w).getD h = w := by
      split
      · next hw => exact hw.2.symm
      · rfl
    cases hc : P.code n with
    | branch b y z => cases hb : b.value s <;>
        simp [Frame.map, Program.step, Program.insert, hc, Instr.map, hb, decode]
    | _ => simp [Frame.map, Program.step, Program.insert, hc, Instr.map, decode]

private theorem pick_eq (u : Run (P.insert L h) s) (j : ℕ) :
    u.val (pick u.val j) = ((u.val j).map (·.getD h)).map some := by
  unfold pick
  cases hx : u.val j with
  | result => simp [Frame.IsFresh, Frame.map, hx]
  | state n a =>
    cases n with
    | some => simp [Frame.IsFresh, Frame.map, hx]
    | none =>
      rw [ite_eq_left ⟨a, rfl⟩, u.property.2, hx]
      rfl

private theorem match_time (u : Run (P.insert L h) s) (v : Run P s) (i : ℕ) :
    u.val (time u.val i) = (v.val i).map some := by
  induction i with
  | zero =>
    rw [time, pick_eq u, u.property.1, v.property.1]
    by_cases he : P.start = h <;> simp [Program.insert, Frame.map, he]
  | succ i ih =>
    rw [time, pick_eq u, u.property.2, ih, step_map, v.property.2]

/-- Each initial store gives exactly one maximal run. -/
noncomputable instance instUniqueRun (P : Program N X V) (s : X → V) : Unique (Run P s) where
  default := ⟨fun i => P.step^[i] (.state P.start s), rfl,
    fun i => Function.iterate_succ_apply' _ i _⟩
  uniq u := by
    apply Subtype.ext
    funext i
    change u.val i = P.step^[i] (.state P.start s)
    induction i with
    | zero => exact u.property.1
    | succ i ih => rw [u.property.2, ih, Function.iterate_succ_apply']

open Classical in
/-- The returned value, or `none` if the run continues forever without returning. -/
noncomputable def Run.observation (u : Run P s) : Option V :=
  let returns : V → Prop := fun r => ∃ i, u.val i = .result r
  if h : ∃ r, returns r then some h.choose else none

/-- `v` is obtained from `u` by deleting precisely the states at `none`, retaining the
order of all other states, their stores, and any final result. -/
def DeletesFresh {Q : Program (Option N) X V} (u : Run Q s) (v : Run P s) : Prop :=
  ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ j, j ∈ Set.range t ↔ ¬(u.val j).IsFresh) ∧
    ∀ i, u.val (t i) = (v.val i).map some

private theorem deletesFresh (u : Run (P.insert L h) s) (v : Run P s) : DeletesFresh u v := by
  refine ⟨time u.val, strictMono_nat_of_lt_succ ?_, ?_, match_time u v⟩
  · intro i
    rw [time, pick]
    split <;> omega
  · intro j
    constructor
    · rintro ⟨i, rfl⟩
      rw [match_time u v]
      cases v.val i <;> simp [Frame.map, Frame.IsFresh]
    · intro hj
      exact (coverage u.val j).resolve_right fun h => hj h.1

private theorem observation_eq {Q : Program (Option N) X V} {u : Run Q s} {v : Run P s}
    (hd : DeletesFresh u v) : u.observation = v.observation := by
  obtain ⟨t, _, hRange, hMatch⟩ := hd
  have same : (fun r => ∃ j, u.val j = .result r) = (fun r => ∃ i, v.val i = .result r) := by
    funext r
    apply propext
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := (hRange j).mpr (by simp [Frame.IsFresh, hj])
      rw [hMatch] at hj
      refine ⟨i, ?_⟩
      cases hx : v.val i <;> rw [hx] at hj <;> cases hj
      rfl
    · rintro ⟨i, hi⟩
      exact ⟨t i, by rw [hMatch, hi]; rfl⟩
  unfold Run.observation
  rw [same]

/-- For any node set `L` and header `h`, inserting a fresh skip on outside edges to `h`
and on initial entry at `h` gives a bijection by deletion for each store. The two runs
return the same value or both diverge. -/
theorem insert_preserves_runs (P : Program N X V) (L : Set N) (h : N) (s : X → V) :
    ∃ e : Run (P.insert L h) s ≃ Run P s,
      ∀ u, DeletesFresh u (e u) ∧ u.observation = (e u).observation := by
  refine ⟨Equiv.ofUnique _ _, fun u => ?_⟩
  exact ⟨deletesFresh _ _, observation_eq (deletesFresh _ _)⟩

/-- The syntactic control-flow graph, including both arms of each branch irrespective
of whether a store makes that arm feasible. A return has no successor. -/
def Program.graph (P : Program N X V) : Digraph N where
  Adj n w := match P.code n with
    | .assign _ _ y | .skip y => w = y
    | .branch _ y z => w = y ∨ w = z
    | .ret _ => False

/-- In a graph reachable from the start, `L` is the natural loop of a back edge `n → h`:
`h` dominates `n`, and `L` consists of `h` and the nodes dominated by `h` that can reach
`n` along a path avoiding `h`. -/
def Program.IsNaturalLoop (P : Program N X V) (L : Set N) (h : N) : Prop :=
  (∀ w, ∃ p, P.graph.IsPathBetween P.start w p) ∧
    ∃ n, P.graph.Adj n h ∧ P.graph.SDominates P.start h n ∧
      ∀ w, w ∈ L ↔ w = h ∨ (P.graph.SDominates P.start h w ∧
        ∃ p, P.graph.IsPathBetween w n p ∧ h ∉ p)

/-- **An empty preheader preserves runs.** For a natural loop `L` with header `h` in a
finite control-flow graph, redirect outside edges to `h` through a fresh skip, starting
there if `h` was the entry. For every store, removing exactly the fresh states bijects
maximal runs of the new graph with the old ones and preserves the returned value or
divergence. Finiteness and the natural-loop condition are not needed for this local change. -/
theorem skip_contraction [_finite : Finite N] (P : Program N X V) (L : Set N) (h : N)
    (_hL : P.IsNaturalLoop L h) (s : X → V) :
    ∃ e : Run (P.insert L h) s ≃ Run P s,
      ∀ u, DeletesFresh u (e u) ∧ u.observation = (e u).observation :=
  insert_preserves_runs P L h s

end Cslib.Languages.PreheaderSkip
