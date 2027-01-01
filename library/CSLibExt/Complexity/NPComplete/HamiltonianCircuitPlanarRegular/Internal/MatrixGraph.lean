/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The graph of a matrix

For a Boolean matrix `B` with rows `0, …, m - 1` and columns `0, …, n - 1`, where `0 < n`, this
module and those of the folder `MatrixGraph` study a graph `graph B m n`.

* It is bipartite, every vertex has degree two or three, and the first neighbour of a vertex of
  degree three has degree two (this module and `MatrixGraph.Tours`).
* It has three vertex orders, and so it is planar (`graph_orders` in `MatrixGraph.Layout`).
* It is Hamiltonian if and only if some set of columns contains exactly one true entry of every row
  (`graph_isHamiltonian_iff` in `MatrixGraph.Connected`).
* It can be written in polynomial time (`MatrixGraph.PolyTime`).

## The construction

The vertices lie in cells `(i, j)` with `i ≤ m` and `j < n`; a vertex is a triple `(i, j, t)` of its
cell and its kind `t`.

*Tracks.* Every row `i` of cells carries a closed track. Its upper line passes through
`a0, a1, …, a7` in each cell, from left to right, and its lower line through `b0, b1, …, b5`. The
two lines are joined by `l0, l1, l2` on the left of the first cell and by `r` on the right of the
last one. In both lines there is a gap, between `a0` and `a1` and between `b0` and `b1`.

*Rails.* The gaps of a column `j` are closed by paths whose inner vertices have degree two: the path
`x0 x1 x2 x3` between the two gaps of a cell, and the path `y0 y1 y2 y3` between the lower gap of a
cell and the upper gap of the cell below. Besides, the first gap of the column (`i = 0`) and its
last gap (`i = m`) can be closed by an edge. A Hamiltonian cycle runs through every one of these
paths, and so there are two possibilities for the whole column: each gap is closed by the path below
it (and the last one by its edge), or each gap is closed by the path above it (and the first one by
its edge). In the second case the column is *chosen*.

*Flips.* Between `b3` and `b4` the lower line has the path `z0 z1 z2 z3`. If `B i j` is true, then
`x3` is joined to `z3` and `z0` to `b1`, instead of `x3` to `b1`, and `b3` and `b4` are joined to
`a4` and `a5` in the cell below. If the column is chosen, then a Hamiltonian cycle uses these four
edges and none of `b3 z0`, `z3 b4` and, in the cell below, `a4 a5`. So the tracks `i` and `i + 1`
exchange their ends in this column.

The chosen columns therefore turn the `m + 1` tracks into a family of closed curves through all
vertices, with one flip between the tracks `i` and `i + 1` for each chosen column `j` with `B i j`.
There is a single curve exactly when there is one flip between any two neighbouring tracks: without
a flip the upper tracks are cut off, and two flips next to each other cut off the part between them.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph

/- The kinds of the vertices of a cell: the upper line, the lower line, the three paths, and the
left and right ends of a track. -/
inductive Kind
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7
  | b0 | b1 | b2 | b3 | b4 | b5
  | x0 | x1 | x2 | x3
  | y0 | y1 | y2 | y3
  | z0 | z1 | z2 | z3
  | l0 | l1 | l2 | r
  deriving DecidableEq

open Kind

/- All kinds. -/
def kinds : List Kind := [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, x0, x1, x2, x3,
  y0, y1, y2, y3, z0, z1, z2, z3, l0, l1, l2, r]

theorem mem_kinds (t : Kind) : t ∈ kinds := by cases t <;> decide

/- A row, a column and a kind. -/
abbrev Vtx := ℕ × ℕ × Kind

/- The vertices of the graph. The paths `y0 y1 y2 y3` start in all rows but the last one, and the
vertices at both ends of a track are listed under the first column. -/
def IsVtx (m n : ℕ) (v : Vtx) : Prop :=
  v.1 ≤ m ∧ v.2.1 < n ∧ (v.2.2 ∈ [y0, y1, y2, y3] → v.1 < m) ∧ (v.2.2 ∈ [l0, l1, l2, r] → v.2.1 = 0)

theorem isVtx_of_notMem {m n i j : ℕ} (hi : i ≤ m) (hj : j < n) {t : Kind}
    (ht : t ∉ [y0, y1, y2, y3, l0, l1, l2, r]) : IsVtx m n (i, j, t) :=
  ⟨hi, hj, fun h => absurd (List.mem_append_left [l0, l1, l2, r] h) ht,
    fun h => absurd (List.mem_append_right [y0, y1, y2, y3] h) ht⟩

theorem isVtx_of_lt {m n i j : ℕ} (hi : i < m) (hj : j < n) {t : Kind}
    (ht : t ∉ [l0, l1, l2, r]) : IsVtx m n (i, j, t) :=
  ⟨hi.le, hj, fun _ => hi, fun h => absurd h ht⟩

instance instFiniteVtx (m n : ℕ) : Finite {v : Vtx // IsVtx m n v} :=
  (((Set.finite_Iic m).prod ((Set.finite_Iio n).prod kinds.toFinset.finite_toSet)).subset
    (t := {v | IsVtx m n v}) fun v hv => ⟨hv.1, hv.2.1, by simp [mem_kinds]⟩).to_subtype

/- The neighbours of a vertex. At a vertex of degree three, a Hamiltonian cycle uses the edge to the
first one always, the edge to the second one if the column is not chosen, and the edge to the third
one if the column is chosen. -/
def nbrs (B : ℕ → ℕ → Bool) (m n : ℕ) : Vtx → List Vtx
  | (i, j, a0) => [if j = 0 then (i, 0, l0) else (i, j - 1, a7), (i, j, x0),
      if i = 0 then (i, j, a1) else (i - 1, j, y0)]
  | (i, j, a1) => [(i, j, a2), (i, j, x3), if i = 0 then (i, j, a0) else (i - 1, j, y3)]
  | (i, j, a2) => [(i, j, a1), (i, j, a3)]
  | (i, j, a3) => [(i, j, a2), (i, j, a4)]
  | (i, j, a4) => if 0 < i ∧ B (i - 1) j then [(i, j, a3), (i, j, a5), (i - 1, j, b3)] else
      [(i, j, a3), (i, j, a5)]
  | (i, j, a5) => if 0 < i ∧ B (i - 1) j then [(i, j, a6), (i, j, a4), (i - 1, j, b4)] else
      [(i, j, a4), (i, j, a6)]
  | (i, j, a6) => [(i, j, a5), (i, j, a7)]
  | (i, j, a7) => [(i, j, a6), if j + 1 = n then (i, 0, r) else (i, j + 1, a0)]
  | (i, j, b0) => [if j = 0 then (i, 0, l2) else (i, j - 1, b5),
      if i = m then (i, j, b1) else (i, j, y0), (i, j, x0)]
  | (i, j, b1) => [(i, j, b2), if i = m then (i, j, b0) else (i, j, y3),
      if B i j then (i, j, z0) else (i, j, x3)]
  | (i, j, b2) => [(i, j, b3), (i, j, b1)]
  | (i, j, b3) => if B i j then [(i, j, b2), (i, j, z0), (i + 1, j, a4)] else
      [(i, j, z0), (i, j, b2)]
  | (i, j, b4) => if B i j then [(i, j, b5), (i, j, z3), (i + 1, j, a5)] else
      [(i, j, b5), (i, j, z3)]
  | (i, j, b5) => [if j + 1 = n then (i, 0, r) else (i, j + 1, b0), (i, j, b4)]
  | (i, j, x0) => [(i, j, x1), (i, j, a0), (i, j, b0)]
  | (i, j, x1) => [(i, j, x0), (i, j, x2)]
  | (i, j, x2) => [(i, j, x1), (i, j, x3)]
  | (i, j, x3) => [(i, j, x2), (i, j, a1), if B i j then (i, j, z3) else (i, j, b1)]
  | (i, j, y0) => [(i, j, y1), (i, j, b0), (i + 1, j, a0)]
  | (i, j, y1) => [(i, j, y0), (i, j, y2)]
  | (i, j, y2) => [(i, j, y1), (i, j, y3)]
  | (i, j, y3) => [(i, j, y2), (i, j, b1), (i + 1, j, a1)]
  | (i, j, z0) => if B i j then [(i, j, z1), (i, j, b3), (i, j, b1)] else [(i, j, z1), (i, j, b3)]
  | (i, j, z1) => [(i, j, z2), (i, j, z0)]
  | (i, j, z2) => [(i, j, z3), (i, j, z1)]
  | (i, j, z3) => if B i j then [(i, j, z2), (i, j, b4), (i, j, x3)] else [(i, j, b4), (i, j, z2)]
  | (i, _, l0) => [(i, 0, a0), (i, 0, l1)]
  | (i, _, l1) => [(i, 0, l0), (i, 0, l2)]
  | (i, _, l2) => [(i, 0, l1), (i, 0, b0)]
  | (i, _, r) => [(i, n - 1, a7), (i, n - 1, b5)]

variable {B : ℕ → ℕ → Bool} {m n : ℕ} {u v : Vtx}

theorem nodup_nbrs (B : ℕ → ℕ → Bool) (m n : ℕ) (u : Vtx) : (nbrs B m n u).Nodup := by
  obtain ⟨i, j, t⟩ := u
  cases t <;> simp only [nbrs] <;> (try split_ifs) <;> simp

theorem nbrs_eq (B : ℕ → ℕ → Bool) (m n : ℕ) (u : Vtx) :
    (∃ a b, nbrs B m n u = [a, b]) ∨ ∃ a b c, nbrs B m n u = [a, b, c] := by
  obtain ⟨i, j, t⟩ := u
  cases t <;> simp only [nbrs] <;> (try split_ifs) <;> simp

/- The two colour classes. -/
def color : Kind → Bool
  | a0 | a2 | a4 | a6 | b0 | b2 | b4 | x1 | x3 | y1 | y3 | z0 | z2 | l1 | r => false
  | a1 | a3 | a5 | a7 | b1 | b3 | b5 | x0 | x2 | y0 | y2 | z1 | z3 | l0 | l2 => true

theorem color_of_mem_nbrs (h : v ∈ nbrs B m n u) : color v.2.2 = !color u.2.2 := by
  obtain ⟨i, j, t⟩ := u
  cases t <;> grind [nbrs, color]

/- The table of neighbours is symmetric, and it lists only vertices. -/
theorem nbrs_symm (hB : ∀ i j, B i j = true → i < m) (hu : IsVtx m n u) (h : v ∈ nbrs B m n u) :
    IsVtx m n v ∧ u ∈ nbrs B m n v := by
  obtain ⟨i, j, t⟩ := u
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hu
  have hb := hB i j
  have hb' := hB (i - 1) j
  dsimp only at h₁ h₂ h₃ h₄
  cases t <;> simp only [nbrs] at h <;> (try split_ifs at h) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
    casesm* _ ∨ _ <;> subst h <;> simp_all [IsVtx, nbrs] <;> grind

/- The graph of a matrix with rows `0, …, m - 1` and columns `0, …, n - 1`. -/
def graph (B : ℕ → ℕ → Bool) (m n : ℕ) (hB : ∀ i j, B i j = true → i < m) :
    SimpleGraph {v : Vtx // IsVtx m n v} where
  Adj u v := v.1 ∈ nbrs B m n u.1
  symm := ⟨fun u _ h => (nbrs_symm hB u.2 h).2⟩
  loopless := ⟨fun _ h => by simpa using color_of_mem_nbrs h⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph
