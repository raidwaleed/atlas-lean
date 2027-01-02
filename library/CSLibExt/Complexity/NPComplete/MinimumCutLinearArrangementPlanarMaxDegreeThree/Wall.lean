/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementMemNP
public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanarSatDecPolyManyOneRedMinimumCutLinearArrangementTwoSubdivisionPlanar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Walls and lanes: the construction

Shared definitions of the reduction to MINIMUM CUT LINEAR ARRANGEMENT for planar graphs of
maximum degree 3 (see the map at the top of the theorem's file, which ends in
`...PlanarMaxDegreeThreeSatDecPolyManyOneRedMinimumCutLinearArrangementPlanarMaxDegreeThree`).

A weighted graph on `0, ..., m - 1` is a list of weighted edges `(u, v, w)`. Its *thickening*
replaces every vertex `u` by a cylindrical wall of `W` rings and `L u` columns, and every
weighted edge `(u, v, w)` by `lam * w` lanes, each a single edge between two outer-ring vertices
(*ports*) of the walls of `u` and `v`. Under the hypotheses `Thick.Good`, every vertex of the
thickening has degree at most 3 (`Thick.degree_le`, chapter 2).

The vertex `(u, c, r, b)` (wall `u`, column `c`, ring `r`, half `b < 2`) is the number
`off u + 2 * (W * c + r) + b`. Ring `r` of wall `u` is the cycle
`(c, r, 0) - (c, r, 1) - (c + 1, r, 0) - ...` (columns mod `L u`); column `c` is the path
`(c, 0, 0) - (c, 0, 1) - (c, 1, 0) - ... - (c, W - 1, 1)`. The port of column `c` is its last
vertex `(c, W - 1, 1)`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
namespace Internal

open Finset

/- A weighted edge `(u, v, w)`. -/
@[nolint docBlame] abbrev WEdge := ℕ × ℕ × ℕ

/- The cut after position `J` separates `x` and `y`: the predicate `Sep` of the 2-subdivision
module. -/
@[nolint docBlame] abbrev Apart (pos : ℕ → ℕ) (J x y : ℕ) : Prop :=
  MinimumCutLinearArrangementTwoSubdivisionPlanar.Sep pos J x y

theorem apart_iff {pos : ℕ → ℕ} {J x y : ℕ} :
    Apart pos J x y ↔ (pos x ≤ J ∧ J < pos y) ∨ (pos y ≤ J ∧ J < pos x) := Iff.rfl

/- Total weight of the edges separated by the cut after position `J`. -/
@[nolint docBlame] def wcut (pos : ℕ → ℕ) (E : List WEdge) (J : ℕ) : ℕ :=
  ((E.filter fun e => decide (Apart pos J e.1 e.2.1)).map fun e => e.2.2).sum

/- The weighted graph on `0, ..., m - 1` has a layout with every weighted cut at most `K`:
positions that are injective on these vertices. -/
@[nolint docBlame] def WLayout (m : ℕ) (E : List WEdge) (K : ℕ) : Prop :=
  ∃ pos : ℕ → ℕ, (∀ u < m, ∀ v < m, pos u = pos v → u = v) ∧ ∀ J, wcut pos E J ≤ K

/- The data of a thickening: the weighted graph (`m` vertices, weighted edges `E`), rings `W`,
lanes per unit of weight `lam`, columns `L u` of each wall, and for the lane `k` of the edge of
index `i` the columns `port i k` of its two ports. -/
@[nolint docBlame] structure Thick where
  m : ℕ
  E : List WEdge
  W : ℕ
  lam : ℕ
  L : ℕ → ℕ
  port : ℕ → ℕ → ℕ × ℕ

attribute [nolint docBlame] Thick.m Thick.E Thick.W Thick.lam Thick.L Thick.port

-- Reduction modulo `L` below `2 L`.
theorem mod_two_lt {x L : ℕ} (h : x < 2 * L) : x % L = if x < L then x else x - L := by
  split_ifs with hx
  · exact Nat.mod_eq_of_lt hx
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

namespace Thick

variable (T : Thick)

/- First vertex number of wall `u`. -/
@[nolint docBlame] def off (u : ℕ) : ℕ := 2 * T.W * ∑ i ∈ range u, T.L i

/- The vertex `(u, c, r, b)`. -/
@[nolint docBlame] def vx (u c r b : ℕ) : ℕ := T.off u + 2 * (T.W * c + r) + b

/- Number of vertices. -/
@[nolint docBlame] def size : ℕ := T.off T.m

/- Edges of the rings. -/
@[nolint docBlame] def ringEdges : List (ℕ × ℕ) :=
  (List.range T.m).flatMap fun u => (List.range (T.L u)).flatMap fun c =>
    (List.range T.W).flatMap fun r =>
      [(T.vx u c r 0, T.vx u c r 1), (T.vx u c r 1, T.vx u ((c + 1) % T.L u) r 0)]

/- Radial edges, joining consecutive rings inside each column. -/
@[nolint docBlame] def radialEdges : List (ℕ × ℕ) :=
  (List.range T.m).flatMap fun u => (List.range (T.L u)).flatMap fun c =>
    (List.range (T.W - 1)).map fun r => (T.vx u c r 1, T.vx u c (r + 1) 0)

/- Lanes: `lam * w` edges between ports for each weighted edge `(u, v, w)`. -/
@[nolint docBlame] def laneEdges : List (ℕ × ℕ) :=
  T.E.zipIdx.flatMap fun p => (List.range (T.lam * p.1.2.2)).map fun k =>
    (T.vx p.1.1 (T.port p.2 k).1 (T.W - 1) 1, T.vx p.1.2.1 (T.port p.2 k).2 (T.W - 1) 1)

/- All edges of the thickening. -/
@[nolint docBlame] def edges : List (ℕ × ℕ) := T.ringEdges ++ T.radialEdges ++ T.laneEdges

/- The cut bound of the thickening for the weighted bound `K`. -/
@[nolint docBlame] def bound (K : ℕ) : ℕ := 2 * T.W + 1 + T.lam * K

/- The thickened instance. -/
@[nolint docBlame]
def inst (K : ℕ) : MinimumCutLinearArrangement.MinimumCutLinearArrangementInstance :=
  (T.size, T.edges, T.bound K)

/- A lane end is given by the edge index `i`, the lane `k` and the side `s` (`0`: first
endpoint). This is its wall. -/
@[nolint docBlame]
def endWall (i s : ℕ) : ℕ := if s = 0 then (T.E.getD i (0, 0, 0)).1 else (T.E.getD i (0, 0, 0)).2.1

/- The column of the port of a lane end. -/
@[nolint docBlame] def endCol (i k s : ℕ) : ℕ := if s = 0 then (T.port i k).1 else (T.port i k).2

/- A lane end exists: `i` indexes an edge, `k` is one of its lanes, `s` a side. -/
@[nolint docBlame]
def IsEnd (i k s : ℕ) : Prop := i < T.E.length ∧ k < T.lam * (T.E.getD i (0, 0, 0)).2.2 ∧ s < 2

/- Cyclic distance between two columns of a wall with `L` columns. -/
@[nolint docBlame] def cdist (L c d : ℕ) : ℕ := min ((c + L - d) % L) ((d + L - c) % L)

/- Hypotheses on the data, for the weighted bound `K`. Every weighted edge joins two different
vertices below `m`; ports lie inside their walls; different lane ends at the same wall have ports
at cyclic distance at least `bound K + 3`; every wall has at least that many columns; the rings
outweigh the rest of the bound (`2 W > 1 + lam K`, so `4 W > bound K`); and there are at least
three lanes per unit of weight. -/
@[nolint docBlame] structure Good (K : ℕ) : Prop where
  ends : ∀ e ∈ T.E, e.1 < T.m ∧ e.2.1 < T.m ∧ e.1 ≠ e.2.1
  col_lt : ∀ i k s, T.IsEnd i k s → T.endCol i k s < T.L (T.endWall i s)
  sep : ∀ i k s i' k' s', T.IsEnd i k s → T.IsEnd i' k' s' → (i, k, s) ≠ (i', k', s') →
    T.endWall i s = T.endWall i' s' →
      T.bound K + 3 ≤ cdist (T.L (T.endWall i s)) (T.endCol i k s) (T.endCol i' k' s')
  wall_large : ∀ u < T.m, T.bound K + 3 ≤ T.L u
  rings : 1 + T.lam * K < 2 * T.W
  lam_ge : 3 ≤ T.lam

-- A column is at cyclic distance `0` from itself.
theorem cdist_self (L c : ℕ) : cdist L c c = 0 := by
  unfold cdist
  rw [show c + L - c = L by omega, Nat.mod_self, Nat.min_self]

/-! ### Decoding vertices -/

theorem off_succ (u : ℕ) : T.off (u + 1) = T.off u + 2 * T.W * T.L u := by
  unfold off; rw [Finset.sum_range_succ]; ring

theorem off_mono {u u' : ℕ} (h : u ≤ u') : T.off u ≤ T.off u' := by
  unfold off
  exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h))

private theorem vx_lt {u c r b : ℕ} (hc : c < T.L u) (hr : r < T.W) (hb : b < 2) :
    T.vx u c r b < T.off (u + 1) := by
  rw [off_succ]
  unfold vx
  have : T.W * c + r + 1 ≤ T.W * T.L u := by
    have : T.W * (c + 1) ≤ T.W * T.L u := Nat.mul_le_mul_left _ hc
    rw [Nat.mul_succ] at this
    omega
  nlinarith

private theorem off_le_vx (u c r b : ℕ) : T.off u ≤ T.vx u c r b := by unfold vx; omega

theorem vx_lt_size {u c r b : ℕ} (hu : u < T.m) (hc : c < T.L u) (hr : r < T.W) (hb : b < 2) :
    T.vx u c r b < T.size :=
  lt_of_lt_of_le (T.vx_lt hc hr hb) (T.off_mono hu)

theorem vx_wall {u c r b u' c' r' b' : ℕ} (hc : c < T.L u) (hr : r < T.W) (hb : b < 2)
    (hc' : c' < T.L u') (hr' : r' < T.W) (hb' : b' < 2)
    (h : T.vx u c r b = T.vx u' c' r' b') : u = u' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · have := T.vx_lt hc hr hb
    have := T.off_mono (show u + 1 ≤ u' by omega)
    have := T.off_le_vx u' c' r' b'
    omega
  · have := T.vx_lt hc' hr' hb'
    have := T.off_mono (show u' + 1 ≤ u by omega)
    have := T.off_le_vx u c r b
    omega

theorem vx_inj {u c r b u' c' r' b' : ℕ} (hc : c < T.L u) (hr : r < T.W) (hb : b < 2)
    (hc' : c' < T.L u') (hr' : r' < T.W) (hb' : b' < 2)
    (h : T.vx u c r b = T.vx u' c' r' b') : u = u' ∧ c = c' ∧ r = r' ∧ b = b' := by
  have hu := T.vx_wall hc hr hb hc' hr' hb' h
  subst hu
  unfold vx at h
  have hb2 : b = b' := by omega
  subst hb2
  have h2 : T.W * c + r = T.W * c' + r' := by omega
  have hcc : c = c' := by
    have e1 : (T.W * c + r) / T.W = c := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr]
      simp
    have e2 : (T.W * c' + r') / T.W = c' := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr']
      simp
    rw [← e1, ← e2, h2]
  subst hcc
  exact ⟨rfl, rfl, by omega, rfl⟩

/-! ### The edges of the walls and the lanes -/

theorem mem_ring_intra {u c r : ℕ} (hu : u < T.m) (hc : c < T.L u) (hr : r < T.W) :
    (T.vx u c r 0, T.vx u c r 1) ∈ T.edges := by
  unfold edges ringEdges
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
  exact Or.inl (Or.inl ⟨u, hu, c, hc, r, hr, Or.inl rfl⟩)

theorem mem_ring_inter {u c r : ℕ} (hu : u < T.m) (hc : c < T.L u) (hr : r < T.W) :
    (T.vx u c r 1, T.vx u ((c + 1) % T.L u) r 0) ∈ T.edges := by
  unfold edges ringEdges
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
  exact Or.inl (Or.inl ⟨u, hu, c, hc, r, hr, Or.inr (Or.inl rfl)⟩)

theorem mem_radial {u c r : ℕ} (hu : u < T.m) (hc : c < T.L u) (hr : r + 1 < T.W) :
    (T.vx u c r 1, T.vx u c (r + 1) 0) ∈ T.edges := by
  unfold edges radialEdges
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inl (Or.inr ⟨u, hu, c, hc, r, by omega, rfl⟩)

/- The lane `k` of the edge of index `i`. -/
@[nolint docBlame] def lane (i k : ℕ) : ℕ × ℕ :=
  (T.vx (T.endWall i 0) (T.endCol i k 0) (T.W - 1) 1,
    T.vx (T.endWall i 1) (T.endCol i k 1) (T.W - 1) 1)

theorem mem_lane {i k : ℕ} (hi : i < T.E.length) (hk : k < T.lam * (T.E.getD i (0, 0, 0)).2.2) :
    T.lane i k ∈ T.edges := by
  unfold edges laneEdges lane endWall endCol
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  have hg : T.E.getD i (0, 0, 0) = T.E[i] := List.getD_eq_getElem _ _ hi
  rw [hg] at hk
  refine Or.inr ⟨(T.E[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]), k, hk, ?_⟩
  simp only [hg, ite_true, show (1 : ℕ) ≠ 0 by omega, ite_false]

theorem endWall_lt {K : ℕ} (hG : T.Good K) {i : ℕ} (hi : i < T.E.length) (s : ℕ) :
    T.endWall i s < T.m := by
  have h := hG.ends _ (List.getElem_mem hi)
  unfold endWall
  rw [List.getD_eq_getElem _ _ hi]
  split_ifs
  · exact h.1
  · exact h.2.1

-- Under `Good`, both ends of every edge are vertices of the thickening.
theorem edges_lt {K : ℕ} (hG : T.Good K) : ∀ e ∈ T.edges, e.1 < T.size ∧ e.2 < T.size := by
  have hW : 0 < T.W := by have := hG.rings; omega
  have hL : ∀ u < T.m, 0 < T.L u := fun u hu => by have := hG.wall_large u hu; omega
  intro e he
  unfold edges ringEdges radialEdges laneEdges at he
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false] at he
  rcases he with ((⟨u, hu, c, hc, r, hr, rfl | rfl⟩ | ⟨u, hu, c, hc, r, hr, rfl⟩) |
    ⟨p, hp, k, hk, rfl⟩)
  · exact ⟨T.vx_lt_size hu hc hr (by omega), T.vx_lt_size hu hc hr (by omega)⟩
  · exact ⟨T.vx_lt_size hu hc hr (by omega),
      T.vx_lt_size hu (Nat.mod_lt _ (hL u hu)) hr (by omega)⟩
  · exact ⟨T.vx_lt_size hu hc (by omega) (by omega), T.vx_lt_size hu hc (by omega) (by omega)⟩
  · obtain ⟨hi, hpe⟩ := List.mem_zipIdx' (show (p.1, p.2) ∈ T.E.zipIdx from hp)
    have hg : T.E.getD p.2 (0, 0, 0) = p.1 := by rw [List.getD_eq_getElem _ _ hi, hpe]
    have hend : T.IsEnd p.2 k 0 ∧ T.IsEnd p.2 k 1 := by
      unfold IsEnd; rw [hg]; exact ⟨⟨hi, hk, by omega⟩, ⟨hi, hk, by omega⟩⟩
    have c0 := hG.col_lt _ _ _ hend.1
    have c1 := hG.col_lt _ _ _ hend.2
    have w0 := T.endWall_lt hG hi 0
    have w1 := T.endWall_lt hG hi 1
    simp only [endWall, endCol, hg, ite_true, show (1 : ℕ) ≠ 0 by omega, ite_false] at c0 c1 w0 w1
    exact ⟨T.vx_lt_size w0 c0 (by omega) (by omega), T.vx_lt_size w1 c1 (by omega) (by omega)⟩

end Thick

end Internal
end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
