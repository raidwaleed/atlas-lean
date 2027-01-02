/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Function.Basic

/-!
# Acceptance within a storage bound

Only work heads contribute to storage. A unit-step head visits an interval of integers, so
counting distinct positions gives the same budget test as measuring the inclusive span.
-/

open Set

namespace MathlibExt

/-- A machine with finite control `Q`, a read-only end-marked input over a finite alphabet `A`,
and `k` two-way infinite work tapes over a finite alphabet `Γ`. Each tape has one head.
An action gives the new state, symbols to write, input move and work moves. -/
public structure StorageMachine (A Q Γ : Type*) (k : ℕ)
    [Fintype A] [Fintype Q] [Fintype Γ] where
  /-- Initial control state. -/
  initial : Q
  /-- Symbol initially filling every work tape. -/
  blank : Γ
  /-- States in which a finite run accepts. -/
  accepting : Set Q
  /-- States from which a run cannot continue. -/
  halting : Set Q
  /-- Finite choices given the current state, input symbol and scanned work symbols.
  The left and right markers are `none` and `some none`, respectively. -/
  actions : Q → Option (Option A) → (Fin k → Γ) → Finset (Q × (Fin k → Γ) × ℤ × (Fin k → ℤ))
  /-- Each input or work head moves by at most one cell per transition. -/
  moves : ∀ q c s, ∀ a ∈ actions q c s, a.2.2.1.natAbs ≤ 1 ∧ ∀ j, (a.2.2.2 j).natAbs ≤ 1

variable {A Q Γ : Type*} [Fintype A] [Fintype Q] [Fintype Γ] {k : ℕ}

namespace StorageMachine

/-- A run of `n` transitions on `x` with state trace `q` and work head positions `h`.
The read-only input head starts at the left marker and stays between the two markers,
inclusive. Work heads start at zero on blank tapes. Each step writes at the old positions
before moving. The run may end in any state, but cannot step from a halting state. -/
@[expose] public def Run (M : StorageMachine A Q Γ k) (x : List A) (n : ℕ)
    (q : ℕ → Q) (h : ℕ → Fin k → ℤ) : Prop :=
  ∃ (i : ℕ → ℤ) (t : ℕ → Fin k → ℤ → Γ), q 0 = M.initial ∧ i 0 = 0 ∧ h 0 = 0 ∧
    (∀ j z, t 0 j z = M.blank) ∧ (∀ r ≤ n, i r ∈ Icc 0 ((x.length : ℤ) + 1)) ∧ ∀ r < n,
      let c := if i r = 0 then none else some (x[(i r).toNat - 1]?)
      q r ∉ M.halting ∧ ∃ a ∈ M.actions (q r) c (fun j => t r j (h r j)), q (r + 1) = a.1 ∧
        i (r + 1) = i r + a.2.2.1 ∧ h (r + 1) = h r + a.2.2.2 ∧
        ∀ j, t (r + 1) j = Function.update (t r j) (h r j) (a.2.1 j)

/-- Work cells scanned by head `j` from time zero through time `n`, including both endpoints. -/
@[expose] public def visited (n : ℕ) (h : ℕ → Fin k → ℤ) (j : Fin k) : Finset ℤ :=
  (Finset.range (n + 1)).image fun r => h r j

/-- Number of distinct positions scanned on work tape `j`, including the initial position. -/
@[expose] public def counted (n : ℕ) (h : ℕ → Fin k → ℤ) (j : Fin k) : ℤ :=
  (visited n h j).card

/-- Inclusive length of the interval from the leftmost to the rightmost work head position. -/
@[expose] public def spanCost (n : ℕ) (h : ℕ → Fin k → ℤ) (j : Fin k) : ℤ :=
  (visited n h j).sup' (by simp [visited]) id - (visited n h j).inf' (by simp [visited]) id + 1

/-- Each word `x ∈ U` has an accepting run of cost at most `L x.length` per work tape.
No run may accept a nonmember, even over budget. The default cost counts distinct scanned
work cells, including the initial cell on each tape. With no work tapes the budget test is
vacuous. The input tape is never charged. -/
@[expose] public def AcceptsWithin (M : StorageMachine A Q Γ k) (L : ℕ → ℕ) (U : Set (List A))
    (cost : ℕ → (ℕ → Fin k → ℤ) → Fin k → ℤ := counted) : Prop :=
  (∀ x ∈ U, ∃ n q h, M.Run x n q h ∧ q n ∈ M.accepting ∧ ∀ j, cost n h j ≤ L x.length) ∧
    ∀ x n q h, M.Run x n q h → q n ∈ M.accepting → x ∈ U

/-- On every input `x` there exists a halting run of cost exactly `L x.length` on each
work tape. The default cost counts distinct scanned cells rather than writes. -/
@[expose] public def ExactUse (M : StorageMachine A Q Γ k) (L : ℕ → ℕ)
    (cost : ℕ → (ℕ → Fin k → ℤ) → Fin k → ℤ := counted) : Prop :=
  ∀ x : List A, ∃ n q h, M.Run x n q h ∧ q n ∈ M.halting ∧ ∀ j, cost n h j = L x.length

/-- A single-work-tape machine measures `L` if it has at most one action for each observation
and halts on every word `x` after scanning exactly `L x.length` distinct work cells. -/
@[expose] public def Measures (M : StorageMachine A Q Γ 1) (L : ℕ → ℕ) : Prop :=
  (∀ q c s, (M.actions q c s).card ≤ 1) ∧ M.ExactUse L

/-- A storage bound is measurable over a finite input alphabet `A` if some deterministic
one-work-tape machine measures it. The states and work symbols are numbered by finite types. -/
@[expose] public def MeasurableBound (A : Type*) [Fintype A] (L : ℕ → ℕ) : Prop :=
  ∃ q b : ℕ, ∃ M : StorageMachine A (Fin q) (Fin b) 1, M.Measures L

-- If a cell is missed, all positions must stay strictly on the same side of it.
private lemma walk_span (v : ℕ → ℤ) (n : ℕ) (step : ∀ r < n, (v (r + 1) - v r).natAbs ≤ 1) :
    let s := (Finset.range (n + 1)).image v
    (s.card : ℤ) = s.sup' (by simp [s]) id - s.inf' (by simp [s]) id + 1 := by
  intro s
  have hs : s.Nonempty := by simp [s]
  have mem (r : ℕ) (hr : r ≤ n) : v r ∈ s :=
    Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩
  have interval : s = Finset.Icc (s.inf' hs id) (s.sup' hs id) := by
    ext z
    rw [Finset.mem_Icc]
    refine ⟨fun hz => ⟨Finset.inf'_le id hz, Finset.le_sup' id hz⟩, ?_⟩
    rintro ⟨hl, hu⟩
    by_contra hz
    have avoid (r) (hr : r ≤ n) : v r ≠ z := fun he => hz (he ▸ mem r hr)
    have side (r) (hr : r ≤ n) : v r < z ↔ v 0 < z := by
      induction r with
      | zero => rfl
      | succ r ih =>
        have h := step r hr
        have hp := avoid r (by omega)
        have hq := avoid (r + 1) hr
        exact Iff.trans (by omega : v (r + 1) < z ↔ v r < z) (ih (by omega))
    obtain ⟨a, ha, ha'⟩ := (Finset.inf'_le_iff hs).mp hl
    obtain ⟨b, hb, hb'⟩ := (Finset.le_sup'_iff hs).mp hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hi hj
    exact (not_lt_of_ge hb') ((side j hj).mpr ((side i hi).mp (lt_of_le_of_ne ha' (avoid i hi))))
  have lo : s.inf' hs id ≤ v 0 := Finset.inf'_le id (mem 0 n.zero_le)
  have hi : v 0 ≤ s.sup' hs id := Finset.le_sup' id (mem 0 n.zero_le)
  calc
    (s.card : ℤ) = ((Finset.Icc (s.inf' hs id) (s.sup' hs id)).card : ℤ) :=
      congrArg (fun t : Finset ℤ => (t.card : ℤ)) interval
    _ = _ := by rw [Int.card_Icc]; omega

end StorageMachine

open StorageMachine

/-- For any finite control, finite input and work alphabets, and `k` work tapes with all
head displacements of absolute value at most one, the number of distinct cells scanned on
each work tape in any finite run equals its inclusive span. For any language `U` and length
bound `L`, the two costs give equivalent bounded acceptance, and for a deterministic
single-work-tape machine they give equivalent exact halting use.

The last clause retains `_hk` and `_hdet` to specialize to deterministic one-tape measurement,
though changing costs on a fixed run needs neither restriction. -/
public theorem scanned_cells_span_acceptance (k : ℕ) (q₀ : Q) (blank : Γ)
    (acc halt : Set Q) (L : ℕ → ℕ) (U : Set (List A))
    (δ : Q → Option (Option A) → (Fin k → Γ) → Finset (Q × (Fin k → Γ) × ℤ × (Fin k → ℤ)))
    (hδ : ∀ q x s, ∀ a ∈ δ q x s, a.2.2.1.natAbs ≤ 1 ∧ ∀ j, (a.2.2.2 j).natAbs ≤ 1) :
    let M : StorageMachine A Q Γ k := ⟨q₀, blank, acc, halt, δ, hδ⟩
    (∀ x n q h, M.Run x n q h → ∀ j, counted n h j = spanCost n h j) ∧
      (M.AcceptsWithin L U ↔ M.AcceptsWithin L U spanCost) ∧
      (∀ (_hk : k = 1) (_hdet : ∀ q x s, (δ q x s).card ≤ 1),
        M.ExactUse L ↔ M.ExactUse L spanCost) := by
  intro M
  have he (x n q h) (hr : M.Run x n q h) (j : Fin k) : counted n h j = spanCost n h j := by
    refine walk_span (fun r => h r j) n ?_
    obtain ⟨i, t, -, -, -, -, -, steps⟩ := hr
    intro r hr
    obtain ⟨-, a, ha, -, -, hh, -⟩ := steps r hr
    simp only [hh, Pi.add_apply, add_sub_cancel_left]
    exact (M.moves _ _ _ _ ha).2 j
  refine ⟨he, ?_, fun _ _ => ?_⟩
  · unfold AcceptsWithin
    refine and_congr_left' (forall_congr' fun x => forall_congr' fun _ =>
      exists_congr fun n => exists_congr fun q => exists_congr fun h =>
        and_congr_right fun hr => ?_)
    simp only [he x n q h hr]
  · unfold ExactUse
    refine forall_congr' fun x => exists_congr fun n => exists_congr fun q =>
      exists_congr fun h => and_congr_right fun hr => ?_
    simp only [he x n q h hr]

/-- For a storage machine `M`, a bound `L` and a language `U`, acceptance within `c * L`
for some positive integer `c` independent of the input agrees for the scanned-cell count
and the inclusive span. -/
public theorem StorageMachine.acceptsWithin_factor_iff (M : StorageMachine A Q Γ k)
    (L : ℕ → ℕ) (U : Set (List A)) :
    (∃ c : ℕ, 0 < c ∧ M.AcceptsWithin (fun n => c * L n) U) ↔
      ∃ c : ℕ, 0 < c ∧ M.AcceptsWithin (fun n => c * L n) U spanCost := by
  exact exists_congr fun c => and_congr_right' (scanned_cells_span_acceptance k M.initial
    M.blank M.accepting M.halting (fun n => c * L n) U M.actions M.moves).2.1

end MathlibExt
