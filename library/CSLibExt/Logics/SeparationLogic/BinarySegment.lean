/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.SeparationLogic.InductiveEntailment
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.List.Basic

/-!
# Binary words in two-field heaps

We use the heap, disjointness and union of `Cslib.SeparationLogic.InductiveEntailment`.
The parameters `x`, `y` and `mark` give the values of the two endpoint variables and the
two letter variables in the store. Binding a fresh variable leaves those values unchanged.
-/

@[expose] public section

namespace BinarySegment

open Cslib.SeparationLogic.InductiveEntailment

variable {L : Type*}

/-- A heap encodes a nonempty word from `x` to `y` when its domain consists exactly of
one distinct address per letter. Each cell contains the letter's store value and the
next address. All addresses, including `y`, avoid `bot`. Only the allocated indices must
be injective: `y` can be allocated and the two letter values may coincide.

Source: ATLAS, *Heap segment encoding a binary word*, with the heap convention of
`Cslib.SeparationLogic.InductiveEntailment.Heap`. -/
def enc (bot : L) (mark : Bool → L) (h : Heap L) (x y : L) (w : List Bool) : Prop :=
  w ≠ [] ∧ ∃ a : ℕ → L, a 0 = x ∧ a w.length = y ∧
    (∀ i ≤ w.length, a i ≠ bot) ∧ Set.InjOn a (Set.Iio w.length) ∧
    (∀ l, h l ≠ none ↔ ∃ i < w.length, a i = l) ∧
    ∀ i (hi : i < w.length), h (a i) = some [mark w[i], a (i + 1)]

private theorem index_split (a : ℕ → L) (m n : ℕ) (l : L) :
    (∃ i < m + n, a i = l) ↔ (∃ i < m, a i = l) ∨ ∃ j < n, a (m + j) = l := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases lt_or_ge i m with h | h
    · exact .inl ⟨i, h, rfl⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact .inr ⟨j, by omega, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨m + j, by omega, rfl⟩

variable {bot x y c : L} {mark : Bool → L} {h g k : Heap L} {u v : List Bool}

private theorem join (hd : Heap.Disjoint g k) (hg : enc bot mark g x c u)
    (hk : enc bot mark k c y v) : enc bot mark (Heap.union g k) x y (u ++ v) := by
  obtain ⟨hu, a, ax, ac, an, ai, ad, af⟩ := hg
  obtain ⟨_, b, bc, by', bn, bi, bd, bf⟩ := hk
  let d (i : ℕ) := if i < u.length then a i else b (i - u.length)
  have right (j : ℕ) : d (u.length + j) = b j := by simp [d]
  -- The successor of the last cell of u is the first address of v.
  have left {i : ℕ} (hi : i ≤ u.length) : d i = a i := by
    rcases hi.eq_or_lt with rfl | hlt
    · simp [d, ac, bc]
    · exact ite_eq_left hlt
  have cross {i j : ℕ} (hi : i < u.length) (hj : j < v.length) : a i ≠ b j := by
    intro e
    exact (bd _).mpr ⟨j, hj, e.symm⟩ ((hd _).resolve_left ((ad _).mpr ⟨i, hi, rfl⟩))
  refine ⟨by simp [hu], d, (left (Nat.zero_le _)).trans ax, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, right, by']
  · intro i hi
    rw [List.length_append] at hi
    rcases lt_or_ge i u.length with hlt | hge
    · rw [left hlt.le]
      exact an i hlt.le
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [right]
      exact bn j (by omega)
  · intro i hi j hj e
    simp only [Set.mem_Iio, List.length_append] at hi hj
    rcases lt_or_ge i u.length with il | ir
    · rw [left il.le] at e
      rcases lt_or_ge j u.length with jl | jr
      · rw [left jl.le] at e
        exact ai il jl e
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le jr
        rw [right] at e
        exact (cross il (by omega) e).elim
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le ir
      rw [right] at e
      rcases lt_or_ge j u.length with jl | jr
      · rw [left jl.le] at e
        exact (cross jl (by omega) e.symm).elim
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le jr
        rw [right] at e
        exact congrArg (u.length + ·) (bi (show p < v.length by omega)
          (show q < v.length by omega) e)
  · intro l
    have alloc : Heap.union g k l ≠ none ↔ g l ≠ none ∨ k l ≠ none := by
      cases e : g l <;> simp [Heap.union, e]
    rw [alloc, ad, bd, List.length_append, index_split]
    refine or_congr ?_ (by simp only [right])
    exact exists_congr fun i => and_congr_right fun hi => by rw [left hi.le]
  · intro i hi
    rw [List.length_append] at hi
    rcases lt_or_ge i u.length with il | ir
    · rw [left il.le, left il, List.getElem_append_left il]
      simp [Heap.union, af i il]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ir
      have hj : j < v.length := by omega
      have e := (hd (b j)).resolve_right ((bd _).mpr ⟨j, hj, rfl⟩)
      rw [right, Nat.add_assoc, right, List.getElem_append_right (by omega)]
      simp [Heap.union, e, bf j hj]

private theorem cut (hu : u ≠ []) (hv : v ≠ []) (he : enc bot mark h x y (u ++ v)) :
    ∃ c g k, c ≠ bot ∧ Heap.Disjoint g k ∧ h = Heap.union g k ∧
      enc bot mark g x c u ∧ enc bot mark k c y v := by
  classical
  obtain ⟨_, a, ax, ay, an, ai, ad, af⟩ := he
  rw [List.length_append] at ay an ai
  let P (l : L) := ∃ i < u.length, a i = l
  let Q (l : L) := ∃ j < v.length, a (u.length + j) = l
  have dom (l : L) : h l ≠ none ↔ P l ∨ Q l := by
    rw [ad, List.length_append, index_split]
  have apart {l : L} (hl : Q l) : ¬ P l := by
    obtain ⟨j, hj, rfl⟩ := hl
    rintro ⟨i, hi, e⟩
    have := ai (show i < u.length + v.length by omega)
      (show u.length + j < u.length + v.length by omega) e
    omega
  let g (l : L) := if P l then h l else none
  let k (l : L) := if P l then none else h l
  refine ⟨a u.length, g, k, an _ (by omega), ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : P l <;> simp [g, k, hl]
  · funext l
    by_cases hl : P l <;> cases e : h l <;> simp [Heap.union, g, k, hl, e]
  · refine ⟨hu, a, ax, rfl, fun i hi => an i (by omega),
      ai.mono (Set.Iio_subset_Iio (Nat.le_add_right _ _)), ?_, ?_⟩
    · intro l
      change g l ≠ none ↔ P l
      by_cases hl : P l
      · exact iff_of_true (by simpa [g, hl] using (dom l).mpr (.inl hl)) hl
      · simp [g, hl]
    · intro i hi
      have hp : P (a i) := ⟨i, hi, rfl⟩
      have hi' : i < (u ++ v).length := by simp only [List.length_append]; omega
      simpa only [g, ite_eq_left hp, List.getElem_append_left hi] using af i hi'
  · refine ⟨hv, fun j => a (u.length + j), by simp, ay, fun j hj => an _ (by omega),
      ?_, ?_, ?_⟩
    · intro i hi j hj e
      exact Nat.add_left_cancel (ai (Nat.add_lt_add_left hi u.length)
        (Nat.add_lt_add_left hj u.length) e)
    · intro l
      change k l ≠ none ↔ Q l
      by_cases hl : P l
      · have hn : ¬ Q l := fun hq => apart hq hl
        simp [k, hl, hn]
      · simp only [k, ite_eq_right hl, dom, hl, false_or]
    · intro j hj
      have hn := apart (l := a (u.length + j)) ⟨j, hj, rfl⟩
      have hj' : u.length + j < (u ++ v).length := by simp only [List.length_append]; omega
      simpa only [k, ite_eq_right hn, List.getElem_append_right (Nat.le_add_right u.length j),
        Nat.add_sub_cancel_left, Nat.add_assoc] using af (u.length + j) hj'

/-- A heap encodes the concatenation of two nonempty binary words iff it is the disjoint
union of their encodings meeting at a non-bottom location `c`. Here `c` represents the
value of a fresh variable after the store update. Only the allocated domains must be
disjoint: the final endpoint may belong to either domain, and the letter values may coincide.

Source: ATLAS, *Decomposing a nonempty heap word at an interior cut*, derived from the
heap encoding above.

Source: For the reduction context only, M. Echenim, R. Iosif and N. Peltier, *Unifying
Decidable Entailments in Separation Logic with Inductive Definitions*, CADE 28, LNCS 12699,
Springer, 2021, pp. 183–199, doi:10.1007/978-3-030-79876-5_11 (not read; unverified). -/
theorem interior_cut (bot : L) (mark : Bool → L) (h : Heap L) (x y : L) (u v : List Bool)
    (hu : u ≠ []) (hv : v ≠ []) :
    enc bot mark h x y (u ++ v) ↔ ∃ c g k, c ≠ bot ∧ Heap.Disjoint g k ∧ h = Heap.union g k ∧
      enc bot mark g x c u ∧ enc bot mark k c y v := by
  refine ⟨cut hu hv, ?_⟩
  rintro ⟨c, g, k, _, hd, rfl, hg, hk⟩
  exact join hd hg hk

end BinarySegment
