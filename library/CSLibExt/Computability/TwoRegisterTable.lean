/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.CounterMachineTerminal
public import CSLibExt.TheoryOfComputation.CounterMachineEquivalence
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.ENat.Lattice
import Mathlib.Data.List.GetD

/-!
# Two-counter machines with a halting state

`Machine` is the model used for constrained walks. Its two changes are simultaneous, and it
stops on entry to the last state, independently of the counters. `compile` translates indexed
programs using registers 0 and 1 without combining a zero test with a decrement.
-/

@[expose] public section

namespace Cslib.Decidability.TwoRegisterTable

open CounterMachineEquivalenceWanted (instrReg)

/-- **Two-counter machines with a halting state.** With `live = m - 1 > 0`, states are
numbered from `0` to `live`, representing `1` through `m`. State `0` is initial and `live`
is final. On each nonfinal state and pair of positivity bits the table gives a next state
and two changes. Codes `0, 1, 2` mean `-1, 0, 1`, respectively. A zero counter cannot decrease.

Source: D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large
Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007),
257–265, https://doi.org/10.1287/moor.1060.0247, Section 4 in the numbering of
arXiv:math/0204268v1 (not read; unverified), for counter machines. The single halting state
is the convention of the roadmap page *Two-counter machines with a halting state*. -/
structure Machine where
  /-- Number of nonfinal states. -/
  live : ℕ
  /-- There are at least two states in total. -/
  pos : 0 < live
  /-- The next state and the two changes for each state and pair of positivity bits. -/
  table : Fin live → (Fin 2 → Bool) → Fin (live + 1) × (Fin 2 → Fin 3)
  /-- A negative change requires a positive counter. -/
  safe : ∀ i b j, b j = false → (table i b).2 j ≠ 0

namespace Machine

variable (M : Machine)

/-- A state and two nonnegative counters, indexed from zero. -/
abbrev Config := CounterMachine.Configuration (Fin (M.live + 1)) 2

/-- The initial state with both counters zero. -/
def initial : M.Config := (0, 0)

/-- The successor uses the positivity bits of the old counters. The last state has none. -/
def step (s : M.Config) : Option M.Config :=
  if h : s.1.val < M.live then
    let a := M.table ⟨s.1.val, h⟩ (fun j => decide (0 < s.2 j))
    some (a.1, fun j => s.2 j + (a.2 j).val - 1)
  else none

/-- On a live configuration, the successor has the prescribed state and adds both signed
changes exactly in `ℤ`, without truncation. -/
theorem step_live (s : M.Config) (h : s.1.val < M.live) :
    let a := M.table ⟨s.1.val, h⟩ (fun j => decide (0 < s.2 j))
    ∃ z : Fin 2 → ℕ, M.step s = some (a.1, z) ∧
      ∀ j, (z j : ℤ) = s.2 j + ((a.2 j).val : ℤ) - 1 := by
  intro a
  refine ⟨fun j => s.2 j + (a.2 j).val - 1, by rw [step, dite_eq_left h], ?_⟩
  intro j
  dsimp only
  have hpos : s.2 j = 0 → a.2 j ≠ 0 := fun hj => M.safe _ _ j (by simp [hj])
  omega

/-- A configuration has no successor exactly in the final state. -/
theorem step_eq_none_iff (s : M.Config) : M.step s = none ↔ s.1.val = M.live := by
  unfold step
  split <;> simp <;> omega

/-- The run starts at the initial configuration and stops after its first final state. -/
def run : ℕ → Option M.Config
  | 0 => some M.initial
  | t + 1 => (run t).bind M.step

/-- For comparing iteration counts, extend the run constantly after its last configuration. -/
def padded (t : ℕ) : M.Config :=
  (fun s => (M.step s).getD s)^[t] M.initial

/-- The first time the state is final, or infinity if it never is. -/
noncomputable def haltingTime : ℕ∞ :=
  ⨅ t : {t : ℕ // (M.padded t).1.val = M.live}, (t.val : ℕ∞)

/-- A machine halts if its halting time is finite. -/
def Halts : Prop := M.haltingTime < ⊤

/-- The initial state is live, so the halting time is at least one. -/
theorem one_le_haltingTime : 1 ≤ M.haltingTime := by
  refine le_iInf fun ⟨t, ht⟩ => ?_
  cases t with
  | zero => exact (M.pos.ne' ht.symm).elim
  | succ t => simp

private theorem haltingTime_le_iff (t : ℕ) :
    M.haltingTime ≤ t ↔ (M.padded t).1.val = M.live := by
  constructor
  · intro h
    rw [← ENat.lt_natCast_add_one_iff, haltingTime, iInf_lt_iff] at h
    obtain ⟨⟨u, hu⟩, h⟩ := h
    have hut : u ≤ t := ENat.natCast_le_natCast.mp (ENat.lt_natCast_add_one_iff.mp h)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hut
    have hs := (M.step_eq_none_iff _).mpr hu
    have hf : (fun s => (M.step s).getD s) (M.padded u) = M.padded u := by
      simp [hs]
    rw [hk, Nat.add_comm u k, padded, Function.iterate_add_apply]
    have he := Function.iterate_fixed (f := fun s => (M.step s).getD s) hf k
    exact (congrArg (fun s : M.Config => s.1.val) he).trans hu
  · intro h
    unfold haltingTime
    exact iInf_le (fun x : {t : ℕ // (M.padded t).1.val = M.live} => (x.val : ℕ∞)) ⟨t, h⟩

/-- The run contains precisely the times up to and including the first visit to the final state. -/
theorem run_eq (t : ℕ) :
    M.run t = if (t : ℕ∞) ≤ M.haltingTime then some (M.padded t) else none := by
  induction t with
  | zero => simp [run, padded]
  | succ t ih =>
    simp only [run, ih, Nat.cast_succ, ENat.natCast_add_one_le_iff]
    by_cases h : (t : ℕ∞) < M.haltingTime
    · rw [ite_eq_left h.le, ite_eq_left h, Option.bind_some]
      have hn : M.step (M.padded t) ≠ none := fun he =>
        h.not_ge ((M.haltingTime_le_iff t).mpr ((M.step_eq_none_iff _).mp he))
      unfold padded
      rw [Function.iterate_succ_apply']
      change M.step (M.padded t) = some ((M.step (M.padded t)).getD (M.padded t))
      cases hs : M.step (M.padded t) with
      | none => exact (hn hs).elim
      | some _ => rfl
    · rw [ite_eq_right h]
      split
      · exact (M.step_eq_none_iff _).mpr ((M.haltingTime_le_iff t).mp (le_of_not_gt h))
      · rfl

/-- A finite halting time `t` is exactly the index of the terminal configuration in the run. -/
theorem haltingTime_eq_iff (t : ℕ) : M.haltingTime = t ↔
    ∃ s, M.run t = some s ∧ s.1.val = M.live := by
  rw [le_antisymm_iff, M.haltingTime_le_iff, M.run_eq]
  split <;> simp_all

/-- A machine halts exactly when its run reaches the final state. This uses
`ENat.ne_top_iff_exists` and `haltingTime_eq_iff` to express finiteness by a visit. -/
theorem halts_iff : M.Halts ↔ ∃ t s, M.run t = some s ∧ s.1.val = M.live := by
  rw [Halts, lt_top_iff_ne_top, ENat.ne_top_iff_exists]
  exact exists_congr fun t => eq_comm.trans (M.haltingTime_eq_iff t)

/-- The time is infinite exactly when the run has a configuration at every natural index. -/
theorem haltingTime_eq_top_iff : M.haltingTime = ⊤ ↔ ∀ t, M.run t ≠ none := by
  rw [ENat.eq_top_iff_forall_ge]
  exact forall_congr' fun t => by rw [M.run_eq]; split <;> simp_all

end Machine

/-- An instruction is coded by its register and an opcode: `0` increments, `1` decrements,
and `q + 2` jumps to `q` on zero. -/
def instruction : CounterInstr → ℕ × ℕ
  | .inc r => (r, 0)
  | .dec r => (r, 1)
  | .jz r q => (r, q + 2)

/-- Destination before clipping, for instruction code `a` at position `i` and positivity
bits `b`. Register numbers are read modulo two for the zero test. -/
def target (i : ℕ) (a : ℕ × ℕ) (b : Fin 2 → Bool) : ℕ :=
  if a.2 < 2 then i + 1 else if b (Fin.ofNat 2 a.1) then i + 1 else a.2 - 2

/-- Change code for register `j` under instruction code `a` and positivity bits `b`.
An attempted decrement at zero gives the code for no change. -/
def change (a : ℕ × ℕ) (b : Fin 2 → Bool) (j : Fin 2) : Fin 3 :=
  if j.val = a.1 then
    if a.2 = 0 then 2 else if a.2 = 1 then (if b j then 0 else 1) else 1
  else 1

/-- **Compilation to a two-counter machine.** Use one live state per instruction and cap
all destinations at the final state. The empty program gets a single live state with a jump
to the final state. The translation is intended for programs using only registers 0 and 1. -/
def compile (p : List CounterInstr) : Machine where
  live := max p.length 1
  pos := by omega
  table i b :=
    let a := (p.map instruction).getD i.val (0, 3)
    (⟨min (target i.val a b) (max p.length 1), Nat.lt_succ_of_le (min_le_right ..)⟩,
      change a b)
  safe := by
    intro i b j hj
    simp only [change, hj, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> decide

/-- A finite code for a machine: the list of live rows, each indexed by the first and second
positivity bits (`1` means positive). Each entry contains the destination and both change codes.
The list length is the final state index. -/
def Machine.code (M : Machine) : List (Fin 2 → Fin 2 → ℕ × (Fin 2 → Fin 3)) :=
  List.ofFn fun i x y =>
    let a := M.table i (fun j => if j = 0 then x == 1 else y == 1)
    (a.1.val, a.2)

private def rows (p : List (ℕ × ℕ)) : List (Fin 2 → Fin 2 → ℕ × (Fin 2 → Fin 3)) :=
  (List.range (max p.length 1)).map fun i x y =>
    let b : Fin 2 → Bool := fun j => if j = 0 then x == 1 else y == 1
    let a := p.getD i (0, 3)
    (min (target i a b) (max p.length 1), change a b)

open Primrec in
private theorem primrec_rows : Primrec rows := by
  apply list_map (list_range.comp (nat_max.comp list_length (const 1)))
  unfold Primrec₂
  apply fin_curry.mpr
  unfold Primrec₂
  apply fin_curry.mpr
  unfold Primrec₂
  let X := ((List (ℕ × ℕ) × ℕ) × Fin 2) × Fin 2
  have hp : Primrec fun z : X => z.1.1.1 := fst.comp (fst.comp fst)
  have hi : Primrec fun z : X => z.1.1.2 := snd.comp (fst.comp fst)
  have ha := (list_getD (0, 3)).comp hp hi
  have hr := fst.comp ha
  have hop := snd.comp ha
  have hb : Primrec fun z : X => fun j : Fin 2 => if j = 0 then z.1.2 == 1 else z.2 == 1 :=
    (dom_finite (fun w : Fin 2 × Fin 2 => fun j : Fin 2 =>
      if j = 0 then w.1 == 1 else w.2 == 1)).comp ((snd.comp fst).pair snd)
  apply Primrec.pair
  · have hj : Primrec fun z : X => Fin.ofNat 2 (z.1.1.1.getD z.1.1.2 (0, 3)).1 :=
      fin_val_iff.mp (nat_mod.comp hr (const 2))
    have hnext := nat_add.comp hi (const 1)
    exact nat_min.comp (Primrec.ite (Primrec.nat_lt.comp hop (const 2)) hnext
      (Primrec.ite (Primrec.eq.comp (fin_app.comp hb hj) (const true)) hnext
        (nat_sub.comp hop (const 2)))) (nat_max.comp (list_length.comp hp) (const 1))
  · apply fin_curry.mpr
    unfold Primrec₂
    exact Primrec.ite (Primrec.eq.comp (fin_val.comp snd) (hr.comp fst))
      (Primrec.ite (Primrec.eq.comp (hop.comp fst) (const 0)) (const 2)
        (Primrec.ite (Primrec.eq.comp (hop.comp fst) (const 1))
          (Primrec.ite (Primrec.eq.comp (fin_app.comp (hb.comp fst) snd) (const true))
            (const 0) (const 1)) (const 1))) (const 1)

/-- **Effective compilation.** A single primitive recursive function takes the list of
register-opcode pairs of any program to the full finite table of its compiled machine.
In particular, the algorithm works for all programs using just registers `0` and `1`. -/
theorem primrec_compile :
    ∃ f : List (ℕ × ℕ) → List (Fin 2 → Fin 2 → ℕ × (Fin 2 → Fin 3)),
      Primrec f ∧ ∀ p, f (p.map instruction) = (compile p).code := by
  refine ⟨rows, primrec_rows, fun p => ?_⟩
  apply List.ext_getElem
  · simp [rows, Machine.code, compile]
  · intro i hi hj
    simp [rows, Machine.code, compile]

private def project (p : List CounterInstr) (s : CounterState) : (compile p).Config :=
  (⟨min s.pc (max p.length 1), Nat.lt_succ_of_le (min_le_right ..)⟩, fun j => s.regs j.val)

private theorem project_step (p : List CounterInstr) (hp : ∀ a ∈ p, instrReg a < 2)
    (hl : 1 ≤ p.length) : Function.Semiconj (project p) (counterStep p)
      (fun s => ((compile p).step s).getD s) := by
  intro s
  by_cases h : s.pc < p.length
  · have hr := hp p[s.pc] (List.getElem_mem h)
    have hm : s.pc < (p.map instruction).length := by simpa using h
    simp only [Machine.step, project, compile, max_eq_left hl, min_eq_left h.le,
      h, ↓reduceDIte, List.getD_eq_getElem _ _ hm, List.getElem_map, Option.getD_some,
      counterStep, List.getElem?_eq_getElem h, Prod.mk.injEq, Fin.mk.injEq]
    cases he : p[s.pc] with
    | inc r =>
      refine ⟨rfl, funext fun j => ?_⟩
      by_cases hj : j.val = r <;> simp [change, instruction, hj]
    | dec r =>
      refine ⟨rfl, funext fun j => ?_⟩
      by_cases hj : j.val = r
      · simp [change, instruction, hj]
        split <;> omega
      · simp [change, instruction, hj]
    | jz r q =>
      rw [he] at hr
      have hreg : r % 2 = r := Nat.mod_eq_of_lt hr
      refine ⟨?_, funext fun j => ?_⟩
      · simp [target, instruction, hreg, Nat.pos_iff_ne_zero]
      · simp [change, instruction]
  · rw [counterStep_sticky (not_lt.mp h)]
    simp [Machine.step, project, compile, max_eq_left hl, min_eq_right (not_lt.mp h)]

/-- **Exact first hit for a nonempty two-register program.** If every instruction uses register
`0` or `1` and the length is positive, the halting time of the compiled machine is the least
number of steps from the zero initialization until the program counter reaches or exceeds the
program length. Both times are infinite if that never happens. -/
theorem compile_exact_first_hit (p : List CounterInstr) (hp : ∀ a ∈ p, instrReg a < 2)
    (hl : 1 ≤ p.length) :
    (compile p).haltingTime =
      ⨅ t : {t : ℕ // p.length ≤ (counterExecN p t (counterInit [])).pc}, (t.val : ℕ∞) := by
  have init : project p (counterInit []) = (compile p).initial := by
    refine Prod.ext (Fin.ext ?_) (funext fun j => ?_) <;>
      simp [project, counterInit, Machine.initial]
  have hit (t : ℕ) : ((compile p).padded t).1.val = (compile p).live ↔
      p.length ≤ (counterExecN p t (counterInit [])).pc := by
    have h := (project_step p hp hl).iterate_right t (counterInit [])
    rw [init] at h
    rw [Machine.padded, ← h]
    simp [project, compile, max_eq_left hl, counterExecN]
  simp only [Machine.haltingTime, iInf_subtype, hit]

/-- The machine for the empty program enters its final state at time one, although the
program counter is already past the end at time zero. -/
theorem compile_empty : (compile []).haltingTime = 1 := by
  apply ((compile []).haltingTime_eq_iff 1).mpr
  exact ⟨_, rfl, rfl⟩

/-- **Preservation and reflection of halting.** For every indexed program that uses only
registers `0` and `1`, its compiled machine halts exactly when the program counter reaches or
passes the end after finitely many steps from program counter zero and all registers zero. -/
theorem compile_halts_iff (p : List CounterInstr) (hp : ∀ a ∈ p, instrReg a < 2) :
    (compile p).Halts ↔ ∃ t, p.length ≤ (counterExecN p t (counterInit [])).pc := by
  by_cases hl : 1 ≤ p.length
  · rw [Machine.Halts, compile_exact_first_hit p hp hl, ENat.iInf_natCast_lt_top]
    exact nonempty_subtype
  · have h : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    simp [Machine.Halts, compile_empty]

end Cslib.Decidability.TwoRegisterTable
