/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.HornFormula
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas

/-!
# Runs of space-bounded machines as LTL formulas

For a multi-tape Turing machine with a polynomial space bound and an input, a system of
propagation rules (`CSLibExt.Complexity.KeyTheorems.LTLPSPACE.HornFormula`) describes one step of
the machine through facts about its configuration: the state, the head positions, the contents of
the cells in a window, and the symbols under the heads. The LTL formula of the system is
satisfiable exactly when the machine never writes a given output symbol (`exists_run_formula`).

## References

* M. Y. Vardi, "An automata-theoretic approach to linear temporal logic", in *Logics for
  Concurrency: Structure versus Automata*, LNCS 1043, Springer, 1996, pp. 238-266, Theorem 24.
* A. P. Sistla and E. M. Clarke, "The complexity of propositional linear temporal logics",
  *J. ACM* 32 (1985), 733-749.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.Classes
open Cslib.LTL Turing

set_option autoImplicit false

/-! ### Facts about a configuration -/

variable {k : ℕ} {State : Type} {x : List Bool}

-- Facts about a configuration: the state, the input position and the symbol read there, the
-- position of a work head, the contents of a work cell and the symbol under a work head. Work
-- positions are shifted by the window size `s`. The fact `bad` never holds.
private inductive Fact (k : ℕ) (State : Type) where
  | state (q : State)
  | inp (p : ℕ)
  | rin (a : Option Bool)
  | head (i : Fin k) (j : ℕ)
  | cell (i : Fin k) (j : ℕ) (v : Option Bool)
  | rd (i : Fin k) (v : Option Bool)
  | bad

private def Holds (s : ℕ) (c : Cfg k Bool State x) : Fact k State → Prop
  | .state q => c.state = some q
  | .inp p => c.inputPos.val = p
  | .rin a => c.inputSymbol = a
  | .head i j => c.workTapePos i = (j : ℤ) - s
  | .cell i j v => c.workTapes i ((j : ℤ) - s) = v
  | .rd i v => c.workTapeSymbols i = v
  | .bad => False

private def sym : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

private theorem sym_injective : Function.Injective sym := by
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all [sym]

variable (e : State → ℕ)

private def code : Fact k State → List ℕ
  | .state q => [0, e q]
  | .inp p => [1, p]
  | .rin a => [2, sym a]
  | .head i j => [3, i, j]
  | .cell i j v => [4, i, j, sym v]
  | .rd i v => [5, i, sym v]
  | .bad => [6]

variable {e} in
private theorem code_injective (he : Function.Injective e) :
    Function.Injective (code (k := k) e) := by
  intro a b h
  cases a <;> cases b <;> simp_all [code, he.eq_iff, sym_injective.eq_iff, Fin.val_inj]

/-! ### Rules of a machine -/

variable (tm : MultiTapeTM k Bool State)

-- What a transition depends on: the state and the symbols under the heads.
private abbrev Sit (k : ℕ) (State : Type) := State × (Option Bool × (Fin k → Option Bool))

private def syms : List (Option Bool) := [none, some false, some true]

private theorem mem_syms (v : Option Bool) : v ∈ syms := by
  rcases v with _ | _ | _ <;> simp [syms]

-- The rules which read the symbols under the heads.
private def reads (k : ℕ) (x : List Bool) (W : List ℕ) : List Rule :=
  [([code (k := k) e (.inp 0)], (false, code (k := k) e (.rin none))),
    ([code (k := k) e (.inp (x.length + 1))], (false, code (k := k) e (.rin none)))] ++
  ((x.zipIdx.map fun y =>
    ([code (k := k) e (.inp (y.2 + 1))], (false, code (k := k) e (.rin (some y.1))))) ++
  (List.finRange k).flatMap fun i => syms.flatMap fun v => W.map fun j =>
    ([code e (.head i j), code e (.cell i j v)], (false, code e (.rd i v))))

-- The rules which keep the cells away from the heads.
private def frame (k : ℕ) (W : List ℕ) : List Rule :=
  (List.finRange k).flatMap fun i => syms.flatMap fun v => W.flatMap fun j => W.flatMap fun j' =>
    if j = j' then [] else
      [([code e (.head i j'), code e (.cell i j v)], (true, code e (.cell i j v)))]

private def prem (σ : Sit k State) : List (List ℕ) :=
  code (k := k) e (.state σ.1) :: code (k := k) e (.rin σ.2.1) ::
    (List.finRange k).map fun i => code e (.rd i (σ.2.2 i))

private noncomputable def act (σ : Sit k State) : Action k Bool State := tm.tr σ.1 σ.2.1 σ.2.2

-- A head at position `src m j` which moves by `m` goes to position `tgt m j`.
private def src : SignType → ℕ → ℕ
  | .neg, j => j + 1
  | _, j => j

private def tgt : SignType → ℕ → ℕ
  | .pos, j => j + 1
  | _, j => j

private def inpMove (n : ℕ) : SignType → ℕ → ℕ
  | .zero, p => p
  | .neg, p => p - 1
  | .pos, p => if p < n + 1 then p + 1 else n + 1

-- The next state; writing `b` is forbidden.
private noncomputable def control (b : Bool) (σ : Sit k State) : List Rule :=
  ((act tm σ).state.toList.map fun q => (prem e σ, (true, code (k := k) e (.state q)))) ++
    if (act tm σ).output = some b then [(prem e σ, (false, code (k := k) e .bad))] else []

-- The next head positions, and the next contents of the cells under the heads.
private noncomputable def moves (x : List Bool) (W : List ℕ) (σ : Sit k State) : List Rule :=
  ((List.range (x.length + 2)).map fun p => (code (k := k) e (.inp p) :: prem e σ,
    (true, code (k := k) e (.inp (inpMove x.length (act tm σ).inputTape p))))) ++
  (List.finRange k).flatMap fun i =>
    (W.map fun j => (code e (.head i (src ((act tm σ).workTapes i).2 j)) :: prem e σ,
      (true, code e (.head i (tgt ((act tm σ).workTapes i).2 j))))) ++
    match ((act tm σ).workTapes i).1 with
    | some w => W.map fun j => (code e (.head i j) :: prem e σ, (true, code e (.cell i j w)))
    | none => syms.flatMap fun v => W.map fun j =>
        (code e (.head i j) :: code e (.cell i j v) :: prem e σ, (true, code e (.cell i j v)))

private noncomputable def rules [Fintype State] (b : Bool) (x : List Bool) (W : List ℕ) :
    List Rule :=
  reads e k x W ++ (frame e k W ++ (Finset.univ : Finset (Sit k State)).toList.flatMap fun σ =>
    control e tm b σ ++ moves e tm x W σ)

private def start (k : ℕ) (q₀ : State) (s : ℕ) (W : List ℕ) : List (List ℕ) :=
  [code (k := k) e (.state q₀), code (k := k) e (.inp 1)] ++
    (List.finRange k).flatMap fun i => code e (.head i s) :: W.map fun j => code e (.cell i j none)

/-! ### The facts of a run form a model -/

variable {e tm} {s : ℕ}

private def facts (e : State → ℕ) (s : ℕ) (c : Cfg k Bool State x) : Set (List ℕ) :=
  {l | ∃ f, code e f = l ∧ Holds s c f}

private theorem mem_facts (he : Function.Injective e) (c : Cfg k Bool State x) (f : Fact k State) :
    code e f ∈ facts e s c ↔ Holds s c f := by
  constructor
  · rintro ⟨f', h, h'⟩
    rwa [← code_injective he h]
  · exact fun h => ⟨f, rfl, h⟩

private theorem prem_iff (he : Function.Injective e) (c : Cfg k Bool State x) (σ : Sit k State) :
    (∀ l ∈ prem e σ, l ∈ facts e s c) ↔
      c.state = some σ.1 ∧ c.inputSymbol = σ.2.1 ∧ c.workTapeSymbols = σ.2.2 := by
  simp only [prem, List.forall_mem_cons, mem_facts he, Holds, List.forall_mem_map,
    List.mem_finRange, forall_true_left, funext_iff]

private theorem val_inpMove {n : ℕ} (p : Fin (n + 2)) (m : SignType) :
    (moveInputPos p m).val = inpMove n m p.val := by
  have h := val_moveInputPos_eq p m
  have := p.isLt
  cases m <;> simp only [inpMove, SignType.cast] at h ⊢ <;> (try split) <;> omega

private theorem reads_sound (he : Function.Injective e) (W : List ℕ) (c : Cfg k Bool State x) :
    ∀ r ∈ reads e k x W, (∀ l ∈ r.1, l ∈ facts e s c) →
      r.2.2 ∈ facts e s (if r.2.1 then tm.step c else c) := by
  intro r hr hp
  simp only [reads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatMap] at hr
  rcases hr with (rfl | rfl) | ⟨⟨a, i⟩, hi, rfl⟩ | ⟨i, -, v, -, j, -, rfl⟩ <;>
    simp only [List.forall_mem_cons, mem_facts he, Holds, Bool.false_eq_true, ite_false] at hp ⊢
  · exact inputSymbol_eq_none_of_boundary (.inl hp.1)
  · exact inputSymbol_eq_none_of_boundary (.inr hp.1)
  · obtain ⟨h, ha⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hi)
    exact (inputSymbolInner i (hp.1.trans (Nat.add_comm _ _)) h).trans (congrArg some ha)
  · rw [Cfg.workTapeSymbols, hp.1, hp.2.1]

private theorem frame_sound (he : Function.Injective e) (W : List ℕ) (c : Cfg k Bool State x) :
    ∀ r ∈ frame e k W, (∀ l ∈ r.1, l ∈ facts e s c) →
      r.2.2 ∈ facts e s (if r.2.1 then tm.step c else c) := by
  intro r hr hp
  simp only [frame, List.mem_flatMap] at hr
  obtain ⟨i, -, v, -, j, -, j', -, hr⟩ := hr
  split at hr
  · simp at hr
  rename_i hj
  obtain rfl := List.mem_singleton.mp hr
  simp only [List.forall_mem_cons, mem_facts he, Holds, ite_true] at hp ⊢
  cases hq : c.state with
  | none => rw [MultiTapeTM.step_of_halt hq]; exact hp.2.1
  | some q =>
    rw [MultiTapeTM.step_workTapes_of_state hq]
    split
    · exact hp.2.1
    · rw [Function.update_of_ne (by rw [hp.1]; omega)]
      exact hp.2.1

private theorem step_eq (c : Cfg k Bool State x) {σ : Sit k State}
    (h : c.state = some σ.1 ∧ c.inputSymbol = σ.2.1 ∧ c.workTapeSymbols = σ.2.2) :
    tm.step c = (act tm σ).apply c := by
  rw [MultiTapeTM.step_of_state h.1, h.2.1, h.2.2]; rfl

private theorem control_sound (he : Function.Injective e) {b : Bool} (c : Cfg k Bool State x)
    (hb : ∀ q, c.state = some q → (tm.tr q c.inputSymbol c.workTapeSymbols).output ≠ some b)
    (σ : Sit k State) : ∀ r ∈ control e tm b σ, (∀ l ∈ r.1, l ∈ facts e s c) →
      r.2.2 ∈ facts e s (if r.2.1 then tm.step c else c) := by
  intro r hr hp
  simp only [control, List.mem_append, List.mem_map, Option.mem_toList] at hr
  rcases hr with ⟨q, hq, rfl⟩ | hr
  · rw [prem_iff he] at hp
    simp only [ite_true, step_eq c hp, mem_facts he, Holds, Action.apply_state]
    exact hq
  · split at hr
    · obtain rfl := List.mem_singleton.mp hr
      rw [prem_iff he] at hp
      refine absurd ?_ (hb _ hp.1)
      rwa [hp.2.1, hp.2.2]
    · simp at hr

private theorem moves_sound (he : Function.Injective e) (W : List ℕ) (c : Cfg k Bool State x)
    (σ : Sit k State) : ∀ r ∈ moves e tm x W σ, (∀ l ∈ r.1, l ∈ facts e s c) →
      r.2.2 ∈ facts e s (if r.2.1 then tm.step c else c) := by
  intro r hr hp
  simp only [moves, List.mem_append, List.mem_map, List.mem_flatMap] at hr
  rcases hr with ⟨p, -, rfl⟩ | ⟨i, -, ⟨j, -, rfl⟩ | hr⟩
  · rw [List.forall_mem_cons, prem_iff he, mem_facts he] at hp
    simp only [ite_true, step_eq c hp.2, mem_facts he, Holds, Action.apply_inputPos] at hp ⊢
    rw [val_inpMove, hp.1]
  · rw [List.forall_mem_cons, prem_iff he, mem_facts he] at hp
    simp only [ite_true, step_eq c hp.2, mem_facts he, Holds, Action.apply_workTapePos] at hp ⊢
    rw [hp.1]
    cases ((act tm σ).workTapes i).2 <;> simp [src, tgt, SignType.cast] <;> omega
  · split at hr
    · rename_i w hw
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
      rw [List.forall_mem_cons, prem_iff he, mem_facts he] at hp
      simp only [ite_true, step_eq c hp.2, mem_facts he, Holds, Action.apply_workTapes, hw] at hp ⊢
      rw [hp.1, Function.update_self]
    · rename_i hw
      simp only [List.mem_flatMap, List.mem_map] at hr
      obtain ⟨v, -, j, -, rfl⟩ := hr
      rw [List.forall_mem_cons, List.forall_mem_cons, prem_iff he, mem_facts he, mem_facts he] at hp
      simp only [ite_true, step_eq c hp.2.2, mem_facts he, Holds, Action.apply_workTapes, hw]
        at hp ⊢
      exact hp.2.1

private theorem rules_sound [Fintype State] (he : Function.Injective e) {b : Bool} (W : List ℕ)
    (c : Cfg k Bool State x)
    (hb : ∀ q, c.state = some q → (tm.tr q c.inputSymbol c.workTapeSymbols).output ≠ some b) :
    ∀ r ∈ rules e tm b x W, (∀ l ∈ r.1, l ∈ facts e s c) →
      r.2.2 ∈ facts e s (if r.2.1 then tm.step c else c) := by
  intro r hr
  simp only [rules, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and] at hr
  rcases hr with hr | hr | ⟨σ, hr | hr⟩
  · exact reads_sound he W c r hr
  · exact frame_sound he W c r hr
  · exact control_sound he c hb σ r hr
  · exact moves_sound he W c σ r hr

private theorem start_sound (he : Function.Injective e) (W : List ℕ) (q₀ : State) :
    ∀ l ∈ start e k q₀ s W, l ∈ facts e s (Cfg.init (k := k) q₀ x) := by
  intro l hl
  simp only [start, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_map] at hl
  rcases hl with (rfl | rfl) | ⟨i, -, rfl | ⟨j, -, rfl⟩⟩ <;> simp [mem_facts he, Holds]

/-! ### Every model contains the facts of the run -/

-- The set `M` contains the facts of `c` about the state, the heads and the cells of the window.
private def Known (e : State → ℕ) (s : ℕ) (W : List ℕ) (c : Cfg k Bool State x)
    (M : Set (List ℕ)) : Prop :=
  (∀ q, c.state = some q → code (k := k) e (.state q) ∈ M) ∧
    code (k := k) e (.inp c.inputPos.val) ∈ M ∧
    (∀ i, ∃ j ∈ W, c.workTapePos i = (j : ℤ) - s ∧ code e (.head i j) ∈ M) ∧
    ∀ i, ∀ j ∈ W, code e (.cell i j (c.workTapes i ((j : ℤ) - s))) ∈ M

private theorem known_start {W : List ℕ} (hW : ∀ j, j ∈ W ↔ j ≤ 2 * s) {q₀ : State}
    {M : Set (List ℕ)} (h : ∀ l ∈ start e k q₀ s W, l ∈ M) :
    Known e s W (Cfg.init (k := k) q₀ x) M := by
  refine ⟨?_, h _ (by simp [start]), fun i => ⟨s, (hW s).mpr (by omega), by simp, h _ ?_⟩,
    fun i j hj => h _ ?_⟩
  · rintro q ⟨⟩
    exact h _ (by simp [start])
  · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
    exact List.mem_cons_self
  · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, hj, rfl⟩)

section Model

variable [Fintype State] {b : Bool} {W : List ℕ} {N : ℕ → Set (List ℕ)} {t : ℕ}
  (hN : ∀ r ∈ rules e tm b x W, (∀ l ∈ r.1, l ∈ N t) → r.2.2 ∈ N (if r.2.1 then t + 1 else t))
  {c : Cfg k Bool State x} (hc : Known e s W c (N t)) {q : State} (hq : c.state = some q)

include hN hc hq

private theorem known_prem :
    ∀ l ∈ prem e (q, (c.inputSymbol, c.workTapeSymbols)), l ∈ N t := by
  have hr : ∀ r ∈ reads e k x W, (∀ l ∈ r.1, l ∈ N t) → r.2.2 ∈ N (if r.2.1 then t + 1 else t) :=
    fun r hr => hN r (List.mem_append_left _ hr)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc
  intro l hl
  simp only [prem, List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | rfl | ⟨i, -, rfl⟩
  · exact h₁ q hq
  · have hlt := c.inputPos.isLt
    by_cases h0 : c.inputPos.val = 0
    · rw [inputSymbol_eq_none_of_boundary (.inl h0)]
      rw [h0] at h₂
      exact hr ([code (k := k) e (.inp 0)], (false, code (k := k) e (.rin none)))
        (by simp [reads]) (by simpa)
    by_cases h1 : c.inputPos.val = x.length + 1
    · rw [inputSymbol_eq_none_of_boundary (.inr h1)]
      rw [h1] at h₂
      exact hr ([code (k := k) e (.inp (x.length + 1))], (false, code (k := k) e (.rin none)))
        (by simp [reads]) (by simpa)
    obtain ⟨p, hp⟩ : ∃ p, c.inputPos.val = p + 1 := ⟨c.inputPos.val - 1, by omega⟩
    have hpx : p < x.length := by omega
    rw [inputSymbolInner p (hp.trans (Nat.add_comm _ _)) hpx]
    rw [hp] at h₂
    refine hr ([code (k := k) e (.inp (p + 1))], (false, code (k := k) e (.rin (some x[p])))) ?_
      (by simpa)
    refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨(x[p], p), ?_, rfl⟩))
    exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hpx)
  · obtain ⟨j, hj, hp, hh⟩ := h₃ i
    have hv := h₄ i j hj
    rw [← hp] at hv
    refine hr ([code e (.head i j), code e (.cell i j (c.workTapes i (c.workTapePos i)))],
      (false, code e (.rd i (c.workTapes i (c.workTapePos i))))) ?_ (by simp [hh, hv])
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ⟨_, mem_syms _, List.mem_map.mpr
        ⟨j, hj, rfl⟩⟩⟩))

private theorem known_bad (ho : (tm.tr q c.inputSymbol c.workTapeSymbols).output = some b) :
    code (k := k) e .bad ∈ N t := by
  have hp := known_prem hN hc hq
  refine hN (prem e (q, (c.inputSymbol, c.workTapeSymbols)), (false, code (k := k) e .bad)) ?_ hp
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨(q, (c.inputSymbol, c.workTapeSymbols)), Finset.mem_toList.mpr (Finset.mem_univ _),
      List.mem_append_left _ ?_⟩))
  refine List.mem_append_right _ ?_
  rw [ite_eq_left (by exact ho)]
  exact List.mem_singleton_self _

private theorem known_step (hW : ∀ j, j ∈ W ↔ j ≤ 2 * s)
    (hs : ∀ i, ((tm.step c).workTapePos i).natAbs ≤ s) :
    Known e s W (tm.step c) (N (t + 1)) := by
  have hp := known_prem hN hc hq
  have hmem : ∀ r ∈ control e tm b (q, (c.inputSymbol, c.workTapeSymbols)) ++
      moves e tm x W (q, (c.inputSymbol, c.workTapeSymbols)), (∀ l ∈ r.1, l ∈ N t) →
        r.2.2 ∈ N (if r.2.1 then t + 1 else t) := fun r hr =>
    hN r (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, Finset.mem_toList.mpr (Finset.mem_univ _), hr⟩)))
  set σ : Sit k State := (q, (c.inputSymbol, c.workTapeSymbols)) with hσ
  have hstep : tm.step c = (act tm σ).apply c := step_eq c ⟨hq, rfl, rfl⟩
  obtain ⟨-, h₂, h₃, h₄⟩ := hc
  refine ⟨fun q' hq' => ?_, ?_, fun i => ?_, fun i j hj => ?_⟩
  · rw [hstep, Action.apply_state] at hq'
    refine hmem (prem e σ, (true, code (k := k) e (.state q'))) ?_ hp
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨q', Option.mem_toList.mpr hq', rfl⟩))
  · rw [hstep, Action.apply_inputPos, val_inpMove]
    refine hmem (code (k := k) e (.inp c.inputPos.val) :: prem e σ, (true, code (k := k) e
      (.inp (inpMove x.length (act tm σ).inputTape c.inputPos.val)))) ?_
        (List.forall_mem_cons.mpr ⟨h₂, hp⟩)
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨_, List.mem_range.mpr c.inputPos.isLt, rfl⟩))
  · obtain ⟨j, hj, hpos, hh⟩ := h₃ i
    have hs' : (c.workTapePos i + (((act tm σ).workTapes i).2 : ℤ)).natAbs ≤ s := by
      have h := hs i
      rwa [hstep] at h
    rw [hpos] at hs'
    rw [hW] at hj
    obtain ⟨j₀, hj₀, h, h'⟩ : ∃ j₀ ∈ W, src ((act tm σ).workTapes i).2 j₀ = j ∧
        tgt ((act tm σ).workTapes i).2 j₀ ∈ W ∧ (j : ℤ) - s + ((act tm σ).workTapes i).2 =
          (tgt ((act tm σ).workTapes i).2 j₀ : ℤ) - s := by
      cases hm : ((act tm σ).workTapes i).2 <;> rw [hm] at hs' <;>
        simp only [src, tgt, hW, SignType.cast] at hs' ⊢
      · exact ⟨j, by omega, rfl, by omega, by omega⟩
      · exact ⟨j - 1, by omega, by omega, by omega, by omega⟩
      · exact ⟨j, by omega, rfl, by omega, by omega⟩
    refine ⟨_, h'.1, ?_, hmem (code e (.head i (src ((act tm σ).workTapes i).2 j₀)) :: prem e σ,
      (true, code e (.head i (tgt ((act tm σ).workTapes i).2 j₀)))) ?_
        (List.forall_mem_cons.mpr ⟨by rwa [h], hp⟩)⟩
    · have : (tm.step c).workTapePos i = c.workTapePos i + ((act tm σ).workTapes i).2 := by
        rw [hstep]; rfl
      rw [this, hpos, h'.2]
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨i, List.mem_finRange i, List.mem_append_left _ (List.mem_map.mpr ⟨j₀, hj₀, rfl⟩)⟩))
  · obtain ⟨j', hj', hpos, hh⟩ := h₃ i
    have hcell := h₄ i j hj
    by_cases hjj : j = j'
    · subst hjj
      cases hw : ((act tm σ).workTapes i).1 with
      | none =>
        have : (tm.step c).workTapes i = c.workTapes i := by
          simp only [hstep, Action.apply_workTapes, hw]
        rw [this]
        refine hmem (code e (.head i j) :: code e (.cell i j (c.workTapes i ((j : ℤ) - s))) ::
          prem e σ, (true, code e (.cell i j (c.workTapes i ((j : ℤ) - s))))) ?_
            (List.forall_mem_cons.mpr ⟨hh, List.forall_mem_cons.mpr ⟨hcell, hp⟩⟩)
        refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_finRange i, List.mem_append_right _ ?_⟩))
        simp only [hw]
        exact List.mem_flatMap.mpr ⟨_, mem_syms _, List.mem_map.mpr ⟨j, hj, rfl⟩⟩
      | some w =>
        have : (tm.step c).workTapes i ((j : ℤ) - s) = w := by
          simp only [hstep, Action.apply_workTapes, hw, hpos, Function.update_self]
        rw [this]
        refine hmem (code e (.head i j) :: prem e σ, (true, code e (.cell i j w))) ?_
          (List.forall_mem_cons.mpr ⟨hh, hp⟩)
        refine List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_finRange i, List.mem_append_right _ ?_⟩))
        simp only [hw]
        exact List.mem_map.mpr ⟨j, hj, rfl⟩
    · have : (tm.step c).workTapes i ((j : ℤ) - s) = c.workTapes i ((j : ℤ) - s) := by
        cases hw : ((act tm σ).workTapes i).1 with
        | none => simp only [hstep, Action.apply_workTapes, hw]
        | some w =>
          simp only [hstep, Action.apply_workTapes, hw]
          exact Function.update_of_ne (by rw [hpos]; omega) _ _
      rw [this]
      refine hN ([code e (.head i j'), code e (.cell i j (c.workTapes i ((j : ℤ) - s)))],
        (true, code e (.cell i j (c.workTapes i ((j : ℤ) - s))))) ?_ (by simp [hh, hcell])
      refine List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ⟨c.workTapes i ((j : ℤ) - s), mem_syms _,
          List.mem_flatMap.mpr ⟨j, hj, List.mem_flatMap.mpr ⟨j', hj', ?_⟩⟩⟩⟩))
      rw [ite_eq_right hjj]
      exact List.mem_singleton_self _

end Model

/-! ### Polynomial time -/

section Poly

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyFlatMapConst {ι : Type} (L : List ι) {f : ι → α → List β}
    (h : ∀ i, PolyRaw (f i)) : PolyRaw fun a => L.flatMap fun i => f i a := by
  induction L with
  | nil => exact .nil
  | cons i L ih => exact ((h i).append ih).congr fun a => by simp

private theorem polyInp {p : α → ℕ} (hp : PolyRaw p) :
    PolyRaw fun a => code (k := k) e (.inp (p a)) := (PolyRaw.const 1).cons hp.singleton

private theorem polyHead (i : Fin k) {j : α → ℕ} (hj : PolyRaw j) :
    PolyRaw fun a => code e (.head i (j a)) :=
  (PolyRaw.const 3).cons ((PolyRaw.const i.val).cons hj.singleton)

private theorem polyCell (i : Fin k) (v : Option Bool) {j : α → ℕ} (hj : PolyRaw j) :
    PolyRaw fun a => code e (.cell i (j a) v) :=
  (PolyRaw.const 4).cons ((PolyRaw.const i.val).cons (hj.cons (.const [sym v])))

variable {W : List Bool → List ℕ} (hW : PolyRaw W)

include hW

private theorem polyReads : PolyRaw fun x => reads (k := k) e x (W x) := by
  have hl : PolyRaw fun x : List Bool => x.length + 1 := PolyRaw.length.comp .succ
  refine (((PolyRaw.const _).cons (((polyInp hl).singleton.pair (.const _)).singleton)).append
    ((PolyRaw.listMapIdx (h := fun x : List Bool => x) .id ?_).append
      (polyFlatMapConst _ fun i => polyFlatMapConst _ fun v =>
        PolyRaw.listMap (h := W) (f := fun _ j => ([code e (.head i j), code e (.cell i j v)],
          (false, code e (.rd i v)))) hW
          (((polyHead i .snd).cons (polyCell i v .snd).singleton).pair (.const _)))))
  refine ((polyInp ((PolyRaw.snd.comp .snd).comp .succ)).singleton).pair
    ((PolyRaw.const false).pair (((PolyRaw.snd.comp .fst).ite (.const [2, 2]) (.const [2, 1])).congr
      fun p => ?_))
  rcases p with ⟨_, _ | _, _⟩ <;> rfl

private theorem polyFrame : PolyRaw fun x => frame (k := k) e (W x) := by
  refine polyFlatMapConst _ fun i => polyFlatMapConst _ fun v => PolyRaw.listFlatMap (h := W)
    (f := fun x j => (W x).flatMap fun j' => if j = j' then [] else
      [([code e (.head i j'), code e (.cell i j v)], (true, code e (.cell i j v)))]) hW ?_
  refine PolyRaw.listFlatMap (h := fun p : List Bool × ℕ => W p.1)
    (f := fun p j' => if p.2 = j' then [] else [([code e (.head i j'), code e (.cell i p.2 v)],
      (true, code e (.cell i p.2 v)))]) (PolyRaw.fst.comp hW) ?_
  have h₁ : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.1.2 := PolyRaw.fst.comp .snd
  have h₂ : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.2 := .snd
  have hc := polyCell (e := e) i v h₁
  exact ((h₁.decide_eq h₂).ite .nil ((((polyHead (e := e) i h₂).cons hc.singleton).pair
    ((PolyRaw.const true).pair hc)).singleton)).congr fun q => by simp

private theorem polyMoves (σ : Sit k State) : PolyRaw fun x => moves e tm x (W x) σ := by
  have hl : PolyRaw fun x : List Bool => x.length + 1 := PolyRaw.length.comp .succ
  have hr : PolyRaw fun x : List Bool => List.range (x.length + 2) :=
    PolyRaw.range (hl.comp .succ) (Polynomial.X + 2) fun x => by
      simp [FrameLoop.length_bitEncode_bits]; omega
  have hp : PolyRaw fun p : List Bool × ℕ => p.2 := .snd
  refine PolyRaw.append (PolyRaw.listMap (h := fun x : List Bool => List.range (x.length + 2))
    (f := fun x p => (code (k := k) e (.inp p) :: prem e σ,
      (true, code (k := k) e (.inp (inpMove x.length (act tm σ).inputTape p))))) hr
      (((polyInp hp).cons (.const _)).pair ((PolyRaw.const true).pair (polyInp ?_))))
      (polyFlatMapConst _ fun i => PolyRaw.append (PolyRaw.listMap (h := W)
        (f := fun _ j => (code e (.head i (src ((act tm σ).workTapes i).2 j)) :: prem e σ,
          (true, code e (.head i (tgt ((act tm σ).workTapes i).2 j))))) hW
          (((polyHead i ?_).cons (.const _)).pair ((PolyRaw.const true).pair (polyHead i ?_)))) ?_)
  · cases (act tm σ).inputTape with
    | zero => exact hp
    | neg => exact hp.natSub (.const 1)
    | pos =>
      have hn : PolyRaw fun p : List Bool × ℕ => p.1.length + 1 := PolyRaw.fst.comp hl
      exact ((hp.decide_lt hn).ite (hp.comp .succ) hn).congr fun p => by simp [inpMove]
  · cases ((act tm σ).workTapes i).2 with
    | neg => exact hp.comp .succ
    | zero | pos => exact hp
  · cases ((act tm σ).workTapes i).2 with
    | pos => exact hp.comp .succ
    | zero | neg => exact hp
  · cases ((act tm σ).workTapes i).1 with
    | some w =>
      exact PolyRaw.listMap (h := W) (f := fun _ j => (code e (.head i j) :: prem e σ,
        (true, code e (.cell i j w)))) hW
          (((polyHead i hp).cons (.const _)).pair ((PolyRaw.const true).pair (polyCell i w hp)))
    | none =>
      exact polyFlatMapConst _ fun v => PolyRaw.listMap (h := W)
        (f := fun _ j => (code e (.head i j) :: code e (.cell i j v) :: prem e σ,
          (true, code e (.cell i j v)))) hW (((polyHead i hp).cons ((polyCell i v hp).cons
            (.const _))).pair ((PolyRaw.const true).pair (polyCell i v hp)))

private theorem polyRules [Fintype State] (b : Bool) :
    PolyRaw fun x => rules e tm b x (W x) :=
  (polyReads hW).append ((polyFrame hW).append (polyFlatMapConst _ fun σ =>
    (PolyRaw.const (control e tm b σ)).append (polyMoves hW σ)))

private theorem polyStart (q₀ : State) {s : List Bool → ℕ} (hs : PolyRaw s) :
    PolyRaw fun x => start e k q₀ (s x) (W x) :=
  (PolyRaw.const [code (k := k) e (.state q₀), code (k := k) e (.inp 1)]).append
    (polyFlatMapConst _ fun i => (polyHead i hs).cons (PolyRaw.listMap (h := W)
      (f := fun _ j => code e (.cell i j none)) hW (polyCell i none .snd)))

end Poly

/-! ### The reduction -/

private theorem exists_emit {o : Bool} {c : Cfg k Bool State x} (hc : c.output = []) {T : ℕ}
    (h : o ∈ (tm.step^[T] c).output) : ∃ t < T, ∃ q, (tm.step^[t] c).state = some q ∧
      (tm.tr q (tm.step^[t] c).inputSymbol (tm.step^[t] c).workTapeSymbols).output = some o := by
  induction T with
  | zero => simp [hc] at h
  | succ T ih =>
    rw [Function.iterate_succ_apply'] at h
    cases hq : (tm.step^[T] c).state with
    | none =>
      rw [MultiTapeTM.step_of_halt hq] at h
      obtain ⟨t, ht, h⟩ := ih h
      exact ⟨t, by omega, h⟩
    | some q =>
      rw [MultiTapeTM.step_of_state hq, Action.apply_output, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨t, ht, h⟩ := ih h
        exact ⟨t, by omega, h⟩
      · exact ⟨T, by omega, q, hq, Option.mem_toList.mp h⟩

private theorem mem_output_mono {o : Bool} {c : Cfg k Bool State x} (h : o ∈ c.output) (d : ℕ) :
    o ∈ (tm.step^[d] c).output := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    cases hq : (tm.step^[d] c).state with
    | none => rwa [MultiTapeTM.step_of_halt hq]
    | some q =>
      rw [MultiTapeTM.step_of_state hq, Action.apply_output, List.mem_append]
      exact .inl ih

/-- **Problems in polynomial space as satisfiability of LTL formulas.** Let $L$ be a decision
problem in $\mathrm{PSPACE}$ and let $b$ be a Boolean. Then there is a map $F$ from bitstrings to
LTL formulas with atoms in $\mathbb{N}$ such that the map sending $x$ to the token list of $F(x)$ is
raw polynomial-time and, for every bitstring $x$, some infinite word over sets of atoms satisfies
$F(x)$ if and only if $L(x) = b$.

Source: A. P. Sistla and E. M. Clarke, "The complexity of propositional linear temporal logics",
*J. ACM* 32 (1985), 733-749; M. Y. Vardi, "An automata-theoretic approach to linear temporal
logic", in *Logics for Concurrency: Structure versus Automata*, LNCS 1043, Springer, 1996,
pp. 238-266, Theorem 24 (hardness of satisfiability). -/
public theorem exists_run_formula {L : DecisionProblem} (hL : L ∈ PSPACE) (b : Bool) :
    ∃ F : List Bool → Formula ℕ, PolyRaw (fun x => (F x).tokens) ∧
      ∀ x, Satisfiable (fun (s : Set ℕ) a => a ∈ s) (F x) ↔ L x = b := by
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hL
  obtain ⟨c₁, c₂, k, State, _, tm, hdec, hsp, -⟩ :=
    Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mp hd
  have := Fintype.ofFinite State
  let e : State → ℕ := fun q => (Fintype.equivFin State q).val
  have he : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin State).injective
  let p : Polynomial ℕ := Polynomial.C c₁ * Polynomial.X ^ d + Polynomial.C c₂
  let s : List Bool → ℕ := fun x => p.eval x.length
  let W : List Bool → List ℕ := fun x => List.range (2 * s x + 1)
  have hs : PolyRaw s := PolyRaw.polyEval p .length
  have hW : PolyRaw W := PolyRaw.range (((PolyRaw.const 2).natMul hs).comp .succ) (2 * p + 1)
    fun x => by
      have := MetaMathlibExt.TM2Composition.eval_mono p (show x.length ≤ (bitEncode x).length by
        rw [FrameLoop.length_bitEncode_bits]; omega)
      have hsx : s x = p.eval x.length := rfl
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      omega
  have hWm (x : List Bool) (j : ℕ) : j ∈ W x ↔ j ≤ 2 * s x := by
    simp only [W, List.mem_range]; omega
  refine ⟨fun x => hornFormula (start e k tm.q₀ (s x) (W x),
    (rules e tm (!b) x (W x), code (k := k) e .bad)),
    ((polyStart hW _ hs).pair ((polyRules hW _).pair (.const _))).comp polyHornFormula,
    fun x => ?_⟩
  rw [satisfiable_hornFormula]
  obtain ⟨u, hu, hout⟩ := hdec x
  have hind : MultiTapeTM.indicator (langOf L) x = L x := by
    cases h : L x <;> simp [MultiTapeTM.indicator, langOf, h]
  rw [hind] at hout
  have hwin (t : ℕ) (i : Fin k) :
      ((tm.step^[t] (tm.initCfg x)).workTapePos i).natAbs ≤ s x := by
    have hsp' := hsp x (MultiTapeNTM.ComputationPath.ofDeterministic tm x t)
    have := MultiTapeNTM.RunPath.inWindow_of_space_le (s := s x) (fun i => rfl)
      (hsp'.trans (by simp [s, p])) _ (RelSeries.last_mem _) i
    exact mem_window.mp this
  constructor
  · rintro ⟨N, hI, hN⟩
    by_contra hb
    have hb' : L x = !b := by cases h : L x <;> cases b <;> simp_all
    have hmem : (!b) ∈ (tm.step^[u] (tm.initCfg x)).output := by
      change (!b) ∈ (tm.runFrom (tm.initCfg x) u).output
      rw [hout, hb']
      exact List.mem_singleton_self _
    obtain ⟨t, -, q, hq, ho⟩ := exists_emit rfl hmem
    have known : ∀ n, (tm.step^[n] (tm.initCfg x)).state ≠ none →
        Known e (s x) (W x) (tm.step^[n] (tm.initCfg x)) (N n) := by
      intro n
      induction n with
      | zero => exact fun _ => known_start (hWm x) hI
      | succ n ih =>
        intro hn
        have hw := hwin (n + 1)
        rw [Function.iterate_succ_apply'] at hn hw ⊢
        cases hq : (tm.step^[n] (tm.initCfg x)).state with
        | none => exact absurd (by rw [MultiTapeTM.step_of_halt hq]; exact hq) hn
        | some q => exact known_step (hN n).1 (ih (by rw [hq]; simp)) hq (hWm x) hw
    exact (hN t).2 (known_bad (hN t).1 (known t (by rw [hq]; simp)) hq ho)
  · intro hb
    refine ⟨fun t => facts e (s x) (tm.step^[t] (tm.initCfg x)), start_sound he _ _,
      fun t => ⟨fun r hr hp => ?_, fun h => (mem_facts he _ .bad).mp h⟩⟩
    have := rules_sound he (W x) _ (fun q hq ho => ?_) r hr hp
    · rw [← Function.iterate_succ_apply' tm.step] at this
      split <;> simp_all
    · have h₁ : (!b) ∈ (tm.step^[t + 1] (tm.initCfg x)).output := by
        rw [Function.iterate_succ_apply', MultiTapeTM.step_of_state hq, Action.apply_output]
        exact List.mem_append_right _ (Option.mem_toList.mpr ho)
      rcases Nat.lt_or_ge t u with h | h
      · have h₂ := mem_output_mono (tm := tm) h₁ (u - (t + 1))
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel h] at h₂
        change (!b) ∈ (tm.runFrom (tm.initCfg x) u).output at h₂
        rw [hout, hb] at h₂
        cases b <;> simp at h₂
      · have h₂ := MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg x) h hu
        change tm.step^[t] (tm.initCfg x) = _ at h₂
        rw [h₂, hu] at hq
        cases hq

end MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete
