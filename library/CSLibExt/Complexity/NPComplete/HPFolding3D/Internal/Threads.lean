/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Word
import Mathlib.Tactic

/-!
# The beads of a folding lie on the edges of the cube

In a folding whose hydrophobic residues fill a cube, the two polar neighbours of a bead are outside
the cube, so the bead is on an edge of the cube. Two consecutive beads of a block are at adjacent
sites, because the way from one to the other outside the cube has only two sites.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

open StatMech.Lattice Finset

/- One of the two extreme coordinates of the cube of side `m`. -/
def Extreme (m : ℕ) (t : ℤ) : Prop := t = 0 ∨ t = m - 1

/- The place of the first residue of block `b`. -/
def start (l : List (ℕ × ℕ)) (b : ℕ) : ℕ := (Data.word (l.take b)).length

/- The beads of a folding, for the blocks in the list `l`: `r b i` is the site of bead `i` of block
`b`. The beads are at distinct sites on the edges of the cube, and consecutive beads of a block are
at adjacent ones. The distance from the last bead of a block to the first bead of the next one is
bounded by the length of the stretch between them, and the parity of the distance of two beads is
that of their distance in the string. -/
structure Threads (m : ℕ) (l : List (ℕ × ℕ)) (r : ℕ → ℕ → Site 3) : Prop where
  cube : ∀ b i, b < l.length → i < (l.getD b (0, 0)).1 → InCube 0 m (r b i)
  edge : ∀ b i, b < l.length → i < (l.getD b (0, 0)).1 →
    ∃ j k, j ≠ k ∧ Extreme m (r b i j) ∧ Extreme m (r b i k)
  step : ∀ b i, b < l.length → i + 1 < (l.getD b (0, 0)).1 →
    (hypercubicLattice 3).Adj (r b i) (r b (i + 1))
  inj : ∀ b i b' i', b < l.length → i < (l.getD b (0, 0)).1 → b' < l.length →
    i' < (l.getD b' (0, 0)).1 → r b i = r b' i' → b = b' ∧ i = i'
  link : ∀ b n, b + 1 < l.length → (l.getD b (0, 0)).1 = n + 1 → 0 < (l.getD (b + 1) (0, 0)).1 →
    ∑ a, (r b n a - r (b + 1) 0 a).natAbs ≤ (l.getD b (0, 0)).2 + 3
  parity : ∀ b i b' i', b < l.length → i < (l.getD b (0, 0)).1 → b' < l.length →
    i' < (l.getD b' (0, 0)).1 → start l b + 3 * i ≤ start l b' + 3 * i' →
      2 ∣ ∑ a, r b' i' a - ∑ a, r b i a - ((start l b' + 3 * i' : ℤ) - (start l b + 3 * i))

private theorem getD_beads (l : List Bool) : ∀ n i, i < n →
    (beads n ++ l).getD (3 * i) false = false ∧ (beads n ++ l).getD (3 * i + 1) false = true ∧
      (beads n ++ l).getD (3 * i + 2) false = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by simp [beads]
  | n + 1, i + 1, h => by
    have := getD_beads l n i (by omega)
    simpa [beads, Nat.mul_add, Nat.add_right_comm] using this

theorem start_succ (l : List (ℕ × ℕ)) {b : ℕ} (hb : b < l.length) :
    start l (b + 1) = start l b + 3 * (l.getD b (0, 0)).1 + (l.getD b (0, 0)).2 := by
  rw [start, List.take_add_one, List.getElem?_eq_getElem hb, Data.word, List.flatMap_append,
    List.length_append, List.getD_eq_getElem _ _ hb]
  simp [length_beads, start, Data.word]
  omega

private theorem start_mono (l : List (ℕ × ℕ)) {b b' : ℕ} (h : b ≤ b') : start l b ≤ start l b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [start, start, List.take_add, Data.word, Data.word, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/- The three residues of bead `i` of block `b`. -/
private theorem getD_word (l : List (ℕ × ℕ)) (e : List Bool) {b i : ℕ} (hb : b < l.length)
    (hi : i < (l.getD b (0, 0)).1) :
    (Data.word l ++ e).getD (start l b + 3 * i) false = false ∧
      (Data.word l ++ e).getD (start l b + 3 * i + 1) false = true ∧
        (Data.word l ++ e).getD (start l b + 3 * i + 2) false = false := by
  have hl : l = l.take b ++ l.getD b (0, 0) :: l.drop (b + 1) := by
    rw [List.getD_eq_getElem _ _ hb, ← List.drop_eq_getElem_cons hb, List.take_append_drop]
  have hs : Data.word l ++ e = Data.word (l.take b) ++ (beads (l.getD b (0, 0)).1 ++
      (List.replicate (l.getD b (0, 0)).2 false ++ (Data.word (l.drop (b + 1)) ++ e))) := by
    refine congrArg (· ++ e) ((congrArg Data.word hl).trans List.flatMap_append) |>.trans ?_
    simp only [Data.word, List.flatMap_cons, List.append_assoc]
  have key (j : ℕ) : (Data.word l ++ e).getD (start l b + j) false = (beads (l.getD b (0, 0)).1 ++
      (List.replicate (l.getD b (0, 0)).2 false ++ (Data.word (l.drop (b + 1)) ++ e))).getD j
        false := by
    rw [hs, start, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  simp only [Nat.add_assoc, key]
  exact getD_beads _ _ _ hi

/- The coordinate of the cube nearest to `t`. -/
private def clamp (m : ℕ) (t : ℤ) : ℤ := max 0 (min t (m - 1))

/- The site of the cube nearest to a neighbour of `x` outside the cube is `x`. -/
private theorem clamp_eq {m : ℕ} {x u : Site 3} (hx : InCube 0 m x) (hu : ¬InCube 0 m u)
    (h : (hypercubicLattice 3).Adj x u) (a : Fin 3) : clamp m (u a) = x a := by
  simp only [InCube, not_forall] at hu
  obtain ⟨b, hb⟩ := hu
  rw [hypercubicLattice_adj, Fin.sum_univ_three] at h
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  simp only [Pi.zero_apply, zero_add] at h₀ h₁ h₂ hb
  unfold clamp
  fin_cases b <;> fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hb ⊢ <;> omega

private theorem dist_clamp_le (m : ℕ) (s t : ℤ) :
    (clamp m s - clamp m t).natAbs ≤ (s - t).natAbs := by
  unfold clamp
  omega

/- If a way of three steps between two distinct sites of the cube is outside the cube in between,
the two sites are adjacent. -/
private theorem adj_of_outside {m : ℕ} {x u v y : Site 3} (hx : InCube 0 m x) (hu : ¬InCube 0 m u)
    (hv : ¬InCube 0 m v) (hy : InCube 0 m y) (hxu : (hypercubicLattice 3).Adj x u)
    (huv : (hypercubicLattice 3).Adj u v) (hvy : (hypercubicLattice 3).Adj v y) (hxy : x ≠ y) :
    (hypercubicLattice 3).Adj x y := by
  have hle : ∑ a, (x a - y a).natAbs ≤ 1 := by
    rw [hypercubicLattice_adj] at huv
    rw [← huv]
    refine sum_le_sum fun a _ => ?_
    rw [← clamp_eq hx hu hxu a, ← clamp_eq hy hv hvy.symm a]
    exact dist_clamp_le _ _ _
  have hne : ∑ a, (x a - y a).natAbs ≠ 0 := fun h => hxy (funext fun a => by
    have := (sum_eq_zero_iff.mp h) a (mem_univ a)
    omega)
  rw [hypercubicLattice_adj]
  omega

/- A site of a cube of side at least two that has two neighbours outside the cube is on an edge. -/
private theorem exists_extreme {m : ℕ} (hm : 2 ≤ m) {x u v : Site 3} (hx : InCube 0 m x)
    (hu : ¬InCube 0 m u) (hv : ¬InCube 0 m v) (hxu : (hypercubicLattice 3).Adj x u)
    (hxv : (hypercubicLattice 3).Adj x v) (huv : u ≠ v) :
    ∃ j k, j ≠ k ∧ Extreme m (x j) ∧ Extreme m (x k) := by
  have out {w : Site 3} (hw : ¬InCube 0 m w) (hxw : (hypercubicLattice 3).Adj x w) :
      ∃ j, Extreme m (x j) ∧ (w j = -1 ∨ w j = m) ∧ ∀ l ≠ j, w l = x l := by
    simp only [InCube, not_forall] at hw
    obtain ⟨j, hj⟩ := hw
    have hxj := hx j
    rw [hypercubicLattice_adj, ← add_sum_erase _ _ (mem_univ j)] at hxw
    simp only [Pi.zero_apply, zero_add] at hj hxj
    have h0 : ∑ l ∈ univ.erase j, (x l - w l).natAbs = 0 := by omega
    refine ⟨j, by unfold Extreme; omega, by omega, fun l hl => ?_⟩
    have := sum_eq_zero_iff.mp h0 l (mem_erase.mpr ⟨hl, mem_univ l⟩)
    omega
  obtain ⟨j, hj, hju, hjl⟩ := out hu hxu
  obtain ⟨k, hk, hkv, hkl⟩ := out hv hxv
  refine ⟨j, k, fun h => huv (funext fun l => ?_), hj, hk⟩
  subst h
  by_cases hl : l = j
  · subst hl
    rw [hypercubicLattice_adj, ← add_sum_erase _ _ (mem_univ l)] at hxu hxv
    omega
  · rw [hjl l hl, hkl l hl]

private theorem adj_iff_sum (x y : Site 3) :
    (hypercubicLattice 3).Adj x y ↔ ∑ a, (x a - y a).natAbs = 1 := hypercubicLattice_adj _ _ _

/- Along a path the distance grows by at most one, and the parity of the coordinates alternates. -/
private theorem walk {n : ℕ} {F : ℕ → Site 3}
    (h : ∀ i, i + 1 < n → (hypercubicLattice 3).Adj (F i) (F (i + 1))) (i k : ℕ) (hk : i + k < n) :
    ∑ a, (F i a - F (i + k) a).natAbs ≤ k ∧ 2 ∣ ∑ a, F (i + k) a - ∑ a, F i a - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have h₃ := (adj_iff_sum _ _).mp (h (i + k) hk)
    rw [Fin.sum_univ_three] at h₁ h₃ ⊢
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h₂ ⊢
    rw [← add_assoc]
    push_cast
    constructor <;> omega

/- The beads of a folding whose hydrophobic residues fill the cube. -/
theorem threads {m : ℕ} (hm : 2 ≤ m) {l : List (ℕ × ℕ)} {e : List Bool} {F : ℕ → Site 3}
    (hF : Traces m (Data.word l ++ e) F) :
    Threads m l fun b i => F (start l b + 3 * i + 1) := by
  have hlast (b i) (hb : b < l.length) (hi : i < (l.getD b (0, 0)).1) :
      start l b + 3 * i + 2 < start l (b + 1) := by
    rw [start_succ l hb]; omega
  have hlen (b) (hb : b < l.length) : start l (b + 1) ≤ (Data.word l ++ e).length := by
    refine (start_mono l hb).trans ?_
    rw [start, List.take_length, List.length_append]
    exact Nat.le_add_right _ _
  have hlt (b i) (hb : b < l.length) (hi : i < (l.getD b (0, 0)).1) :
      start l b + 3 * i + 2 < (Data.word l ++ e).length := (hlast b i hb hi).trans_le (hlen b hb)
  have hin (b i) (hb : b < l.length) (hi : i < (l.getD b (0, 0)).1) :
      ¬InCube 0 m (F (start l b + 3 * i)) ∧ InCube 0 m (F (start l b + 3 * i + 1)) ∧
        ¬InCube 0 m (F (start l b + 3 * i + 2)) := by
    have h := hlt b i hb hi
    have hw := getD_word l e hb hi
    exact ⟨fun k => Bool.false_ne_true (hw.1.symm.trans ((hF.colour _ (by omega)).mpr k)),
      (hF.colour _ (by omega)).mp hw.2.1,
      fun k => Bool.false_ne_true (hw.2.2.symm.trans ((hF.colour _ h).mpr k))⟩
  constructor
  · exact fun b i hb hi => (hin b i hb hi).2.1
  · intro b i hb hi
    have h := hlt b i hb hi
    obtain ⟨h₀, h₁, h₂⟩ := hin b i hb hi
    exact exists_extreme hm h₁ h₀ h₂ (hF.step _ (by omega)).symm (hF.step _ h)
      fun k => by have := hF.inj _ _ (by omega) h k; omega
  · intro b i hb hi
    have h := hlt b (i + 1) hb hi
    have h₁ := hin b i hb (by omega)
    have h₂ := hin b (i + 1) hb hi
    have e : start l b + 3 * (i + 1) = start l b + 3 * i + 2 + 1 := by omega
    rw [e] at h h₂ ⊢
    exact adj_of_outside h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 (hF.step _ (by omega)) (hF.step _ (by omega))
      (hF.step _ (by omega)) fun k => by have := hF.inj _ _ (by omega) (by omega) k; omega
  · intro b i b' i' hb hi hb' hi' h
    have h := hF.inj _ _ (by have := hlt b i hb hi; omega) (by have := hlt b' i' hb' hi'; omega) h
    have hbb : b = b' := by
      rcases lt_trichotomy b b' with k | k | k
      · have := hlast b i hb hi
        have := start_mono l (show b + 1 ≤ b' from k)
        omega
      · exact k
      · have := hlast b' i' hb' hi'
        have := start_mono l (show b' + 1 ≤ b from k)
        omega
    subst hbb
    exact ⟨rfl, by omega⟩
  · intro b n hb hn h0
    have h := hlt (b + 1) 0 hb h0
    have hs := start_succ l (show b < l.length by omega)
    have := (walk hF.step (start l b + 3 * n + 1) ((l.getD b (0, 0)).2 + 3) (by omega)).1
    rwa [show start l b + 3 * n + 1 + ((l.getD b (0, 0)).2 + 3) = start l (b + 1) + 3 * 0 + 1 by
      omega] at this
  · intro b i b' i' hb hi hb' hi' hle
    have h := hlt b' i' hb' hi'
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have := (walk hF.step (start l b + 3 * i + 1) k (by omega)).2
    rw [show start l b + 3 * i + 1 + k = start l b' + 3 * i' + 1 by omega] at this
    convert this using 1
    zify at hk
    rw [hk]
    ring

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
