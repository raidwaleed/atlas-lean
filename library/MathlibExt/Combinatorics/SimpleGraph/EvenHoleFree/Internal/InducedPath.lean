/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Interval.Finset.Nat

/-!
# Induced paths and parity in even-hole-free graphs

An induced path is given by the sequence of its vertices (`IsIndPath`). If two induced paths of an
even-hole-free graph together form an induced cycle, the sum of their lengths is odd
(`EvenHoleFree.odd_add`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/- `G.ReachIn U u v`: a walk from `u` to `v` has all its vertices after `u` in `U`. -/
def ReachIn (G : SimpleGraph V) (U : Set V) : V → V → Prop :=
  Relation.ReflTransGen fun x y ↦ G.Adj x y ∧ y ∈ U

theorem ReachIn.mem {U : Set V} {u v : V} (h : G.ReachIn U u v) (hu : u ∈ U) : v ∈ U := by
  induction h with
  | refl => exact hu
  | tail _ h _ => exact h.2

theorem ReachIn.symm {U : Set V} {u v : V} (h : G.ReachIn U u v) (hu : u ∈ U) :
    G.ReachIn U v u := by
  induction h with
  | refl => exact .refl
  | @tail b c hb h ih => exact .head ⟨h.1.symm, ReachIn.mem hb hu⟩ ih

theorem ReachIn.mono {U U' : Set V} (h : U ⊆ U') {x y : V} (hr : G.ReachIn U x y) :
    G.ReachIn U' x y := by
  induction hr with
  | refl => exact .refl
  | tail _ h' ih => exact .tail ih ⟨h'.1, h h'.2⟩

/- The vertices reached from `u` in `U` are reached from `u` within the set they form. -/
theorem reachIn_component {U : Set V} {u v : V} (h : G.ReachIn U u v) :
    G.ReachIn {w | G.ReachIn U u w} u v := by
  induction h with
  | refl => exact .refl
  | @tail b c hb h ih => exact .tail ih ⟨h.1, .tail hb h⟩

/- In an even-hole-free graph every induced cycle of length at least four, listed by its vertices
in cyclic order, has odd length. -/
private theorem EvenHoleFree.odd_of_cycle (hG : G.EvenHoleFree) {n : ℕ} (hn : 4 ≤ n) (f : ℕ → V)
    (hf : ∀ i j, i < j → j < n →
      f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ j = i + 1 ∨ (i = 0 ∧ j + 1 = n))) : Odd n := by
  by_contra ho
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho
  obtain rfl : n = 2 * k := by omega
  refine hG k (by omega) ⟨⟨⟨fun i ↦ f i, ?_⟩, ?_⟩⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact (hf i j h j.2).1 hij
    · exact (hf j i h i.2).1 hij.symm
  · intro i j
    change G.Adj (f i) (f j) ↔ _
    rw [cycleGraph_adj']
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · rw [(hf i j h j.2).2]
      have := j.2
      rw [Fin.sub_val_of_le (Fin.le_def.mpr h.le), Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr h)]
      omega
    · obtain rfl := Fin.ext h
      rw [Fin.sub_val_of_le le_rfl]
      simp
    · rw [G.adj_comm, (hf j i h i.2).2]
      have := i.2
      rw [Fin.sub_val_of_le (Fin.le_def.mpr h.le), Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr h)]
      omega

/- An even-hole-free graph has no induced four-cycle. -/
theorem EvenHoleFree.not_square (hG : G.EvenHoleFree) {p q r s : V} (hpq : G.Adj p q)
    (hqr : G.Adj q r) (hrs : G.Adj r s) (hsp : G.Adj s p) (hpr : p ≠ r) (hqs : q ≠ s) :
    G.Adj p r ∨ G.Adj q s := by
  by_contra! h
  have := hG.odd_of_cycle le_rfl
    (fun n ↦ if n = 0 then p else if n = 1 then q else if n = 2 then r else s) (by
      intro i j hij hj
      have := hpq.ne; have := hqr.ne; have := hrs.ne; have := hsp.ne
      have h1 := h.1; have h2 := h.2; have h3 := hsp.symm
      interval_cases j <;> interval_cases i <;> simp_all [eq_comm])
  exact absurd this (by decide)

/- `p 0, …, p n` are the vertices, in order, of an induced path of `G` of length `n`. -/
def IsIndPath (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ n → p i ≠ p j ∧ (G.Adj (p i) (p j) ↔ j = i + 1)

namespace IsIndPath

variable {p q : ℕ → V} {m n : ℕ}

theorem ne (h : G.IsIndPath p n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) : p i ≠ p j := by
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact (h i j h' hj).1
  · exact (h j i h' hi).1.symm

theorem adj_iff (h : G.IsIndPath p n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    G.Adj (p i) (p j) ↔ j = i + 1 ∨ i = j + 1 := by
  rcases lt_trichotomy i j with h' | rfl | h'
  · rw [(h i j h' hj).2]; omega
  · simp
  · rw [G.adj_comm, (h j i h' hi).2]; omega

theorem adj_succ (h : G.IsIndPath p n) {i : ℕ} (hi : i < n) : G.Adj (p i) (p (i + 1)) :=
  (h.adj_iff hi.le hi).2 (.inl rfl)

theorem segment (h : G.IsIndPath p n) {k l : ℕ} (hk : k + l ≤ n) :
    G.IsIndPath (fun i ↦ p (k + i)) l := by
  intro i j hij hj
  have := h (k + i) (k + j) (by omega) (by omega)
  refine ⟨this.1, this.2.trans (by omega)⟩

theorem mono (h : G.IsIndPath p n) (hm : m ≤ n) : G.IsIndPath p m :=
  fun i j hij hj ↦ h i j hij (hj.trans hm)

theorem reverse (h : G.IsIndPath p n) : G.IsIndPath (fun i ↦ p (n - i)) n := by
  intro i j hij hj
  refine ⟨h.ne (by omega) (by omega) (by omega), ?_⟩
  rw [h.adj_iff (by omega) (by omega)]
  omega

end IsIndPath

/- A single vertex is an induced path of length zero. -/
theorem isIndPath_zero (p : ℕ → V) : G.IsIndPath p 0 := fun i j hij hj ↦ by omega

namespace EvenHoleFree

variable {p q : ℕ → V} {m n : ℕ}

/- Let two disjoint induced paths be joined by exactly two edges, from the end of the first to the
start of the second and from the end of the second to the start of the first. If the sum of their
lengths is at least two, it is odd. -/
theorem odd_add (hG : G.EvenHoleFree) (hp : G.IsIndPath p m) (hq : G.IsIndPath q n)
    (hmn : 2 ≤ m + n) (hne : ∀ i ≤ m, ∀ j ≤ n, p i ≠ q j)
    (hadj : ∀ i ≤ m, ∀ j ≤ n, G.Adj (p i) (q j) ↔ (i = m ∧ j = 0) ∨ (i = 0 ∧ j = n)) :
    Odd (m + n) := by
  have := hG.odd_of_cycle (n := m + n + 2) (by omega)
    (fun i ↦ if i ≤ m then p i else q (i - (m + 1))) (by
      intro i j hij hj
      by_cases hi : i ≤ m
      · by_cases hj' : j ≤ m
        · simp only [hi, hj', ite_true]
          refine ⟨(hp i j hij hj').1, (hp i j hij hj').2.trans (by omega)⟩
        · simp only [hi, hj', ite_true, ite_false]
          refine ⟨hne i hi _ (by omega), (hadj i hi _ (by omega)).trans (by omega)⟩
      · have hj' : ¬ j ≤ m := by omega
        simp only [hi, hj', ite_false]
        have := hq (i - (m + 1)) (j - (m + 1)) (by omega) (by omega)
        refine ⟨this.1, this.2.trans (by omega)⟩)
  rw [Nat.odd_iff] at this ⊢
  omega

/- An induced path whose ends, and no other vertices, are adjacent to a vertex off the path has odd
length, if its length is at least two. -/
theorem odd_of_apex (hG : G.EvenHoleFree) (hp : G.IsIndPath p n) (hn : 2 ≤ n) {z : V}
    (hz : ∀ i ≤ n, p i ≠ z) (hadj : ∀ i ≤ n, G.Adj z (p i) ↔ i = 0 ∨ i = n) : Odd n := by
  have := hG.odd_add hp (isIndPath_zero fun _ ↦ z) (by omega) (fun i hi j _ ↦ hz i hi)
    (fun i hi j hj ↦ by rw [G.adj_comm, hadj i hi]; omega)
  simpa using this

end EvenHoleFree

/- A shortest path through a connected set: if two different vertices `x` and `y` both have
neighbours in the connected set `U`, some induced path joins them with all inner vertices in `U`. -/
theorem exists_isIndPath {U : Set V} (hU : ∀ u ∈ U, ∀ v ∈ U, G.ReachIn U u v) {x y : V}
    (hxy : x ≠ y) (hx : ∃ u ∈ U, G.Adj x u) (hy : ∃ u ∈ U, G.Adj y u) :
    ∃ (p : ℕ → V) (n : ℕ), G.IsIndPath p n ∧ p 0 = x ∧ p n = y ∧ 1 ≤ n ∧
      ∀ i, 0 < i → i < n → p i ∈ U := by
  classical
  -- Walks from `x` in the graph induced by `U` and the two endpoints.
  let S := insert x (insert y U)
  let P (z : V) (n : ℕ) := ∃ p : ℕ → V, p 0 = x ∧ p n = z ∧
    ∀ i < n, G.Adj (p i) (p (i + 1)) ∧ p (i + 1) ∈ S
  have step {z w : V} {n : ℕ} (hz : P z n) (e : G.Adj z w ∧ w ∈ S) : P w (n + 1) := by
    obtain ⟨p, h0, rfl, hp⟩ := hz
    refine ⟨fun i ↦ if i ≤ n then p i else w, by simp [h0], by simp, ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · simpa using e
    · simpa [h.le, show i + 1 ≤ n from h] using hp i h
  have walk {z : V} (hz : G.ReachIn S x z) : ∃ n, P z n := by
    induction hz with
    | refl => exact ⟨0, fun _ ↦ x, rfl, rfl, by simp⟩
    | tail _ h ih => exact ⟨_, step ih.choose_spec h⟩
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hyv⟩ := hy
  have sub : U ⊆ S := fun _ h ↦ Or.inr (Or.inr h)
  have hP : ∃ n, P y n := walk (.head ⟨hxu, sub hu⟩
    (.tail (ReachIn.mono sub (hU u hu v hv)) ⟨hyv.symm, by simp [S]⟩))
  obtain ⟨p, h0, hn, hp⟩ := Nat.find_spec hP
  set n := Nat.find hP
  -- Every prefix is shortest: a shorter one could be extended by the next edge.
  have shortest {j i : ℕ} (hj : j ≤ n) (h : P (p j) i) : j ≤ i := by
    induction hj using Nat.decreasingInduction generalizing i with
    | self => rw [hn] at h; exact Nat.find_min' hP h
    | of_succ j hj ih => exact Nat.le_of_succ_le_succ (ih (step h (hp j hj)))
  have mem (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) : p j ∈ S := by
    simpa [Nat.sub_add_cancel hj] using (hp (j - 1) (by omega)).2
  have path : G.IsIndPath p n := by
    intro i j hij hj
    have pref : P (p i) i := ⟨p, h0, rfl, fun k hk ↦ hp k (by omega)⟩
    refine ⟨fun e ↦ hij.not_ge (shortest hj (e ▸ pref)), fun h ↦ ?_, ?_⟩
    · exact Nat.le_antisymm (shortest hj (step pref ⟨h, mem j (by omega) hj⟩)) hij
    · rintro rfl; exact (hp i hj).1
  refine ⟨p, n, path, h0, hn, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero fun e ↦ hxy (h0.symm.trans (e ▸ hn))
  · intro i hi hi'
    rcases mem i hi hi'.le with hx | hy | hu
    · exact (path.ne hi'.le (Nat.zero_le _) hi.ne' (hx.trans h0.symm)).elim
    · exact (path.ne hi'.le le_rfl hi'.ne (hy.trans hn.symm)).elim
    · exact hu

end SimpleGraph
