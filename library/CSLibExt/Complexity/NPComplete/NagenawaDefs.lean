/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Set.Card

/-!
# NAGENAWA: definitions

In Nagenawa (Bordin, Braga, de Mello and Feitosa 2026), outlines group the cells of a rectangular
grid into regions, and a region may carry a number. A solution consists of rectangular loops,
however many, drawn with horizontal and vertical segments from cell center to cell center, such
that:
1. whenever a region carries a number, exactly that many of its cells lie on a loop;
2. loops may cross, but no corner and no edge belongs to two of them;
3. nothing else is drawn: each segment belongs to a loop, so no line has a free end.

INSTANCE: a rectangular grid separated into regions, some of them numbered.
QUESTION: can rectangular loops be drawn so that rules 1-3 hold?

A rectangular loop is `(r₁, c₁, r₂, c₂)` with `r₁ < r₂` and `c₁ < c₂` inside the grid: the boundary
of the rectangle whose corner cells are `(r₁, c₁)`, `(r₁, c₂)`, `(r₂, c₁)`, `(r₂, c₂)` (rows
`0, …, m - 1` top to bottom, columns `0, …, n - 1`). It crosses the cells of rows `r₁` and `r₂`
between columns `c₁` and `c₂` and the cells of columns `c₁` and `c₂` between rows `r₁` and `r₂`;
its edges are the unit segments joining the centers of consecutive crossed cells. Rule 2 says that
two distinct loops of a solution have no common corner cell and no common unit segment, so a cell
crossed by both is a crossing of a horizontal and a vertical side. Rule 3 holds because a solution
is a list of rectangular loops.

The board lists the region indices row by row, starting at the upper left. The clue list
records which regions are numbered and how many of their cells must be crossed. Each region
is nonempty and connected by side adjacency. A rectangular loop turns at its four corner
cells. Two loops can cross, but cannot share an edge or a corner. A cell crossed by both
counts only once toward its region's clue. The decision problem rejects both undecodable
bitstrings and malformed instances.

A region's cells are connected through cells of the region sharing a side, as in Mathlib's grid
graph `pathGraph m □ pathGraph n` on `Fin m × Fin n`. The clue list is the second component of the
instance; its entry `k` is the pair `(numbered, number)` of region `k`. `WellFormed` requires at
least one row and one column, rows of equal length, region indices in range, every region connected
(in particular nonempty), and the number `0` stored for every unnumbered region (no ignored
payload).

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`.

`nagenawa_npComplete` in `CSLibExt.Complexity.NPComplete.NagenawaNPComplete` proves that the
problem is NP-complete, in the same form as the results under
`CSLibExt.Computability.Complexity.Karp`: membership in `MetaMathlibExt.ComplexityTheory.NP`, plus
a polynomial-time many-one reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).

Source:
L. T. Bordin, A. de A. S. Braga, B. A. de Mello and S. da S. Feitosa, "Nagenawa is
NP-complete", Journal of Information Processing 34 (2026), 112-120,
doi:10.2197/ipsjjip.34.112.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Nagenawa

/-- An instance: the grid row by row (the region index of each cell), and for each region whether
it is numbered and its number. -/
abbrev NagenawaInstance := List (List ℕ) × List (Bool × ℕ)

/-- The number of rows. -/
abbrev rows (i : NagenawaInstance) : ℕ := i.1.length

/-- The number of columns, the length of the first row. -/
abbrev cols (i : NagenawaInstance) : ℕ := (i.1.headD []).length

/-- The cells of the grid. -/
abbrev Cell (i : NagenawaInstance) := Fin (rows i) × Fin (cols i)

/-- The region of the cell in row `p.1` and column `p.2`. -/
def region (i : NagenawaInstance) (p : Cell i) : ℕ := (i.1.getD p.1 []).getD p.2 0

/-- The grid graph: cells are adjacent when they share a side. -/
abbrev grid (h w : ℕ) : SimpleGraph (Fin h × Fin w) :=
  SimpleGraph.pathGraph h □ SimpleGraph.pathGraph w

/-- Well-formedness of an instance: at least one row and one column, rows of equal length,
region indices in range, every region connected, and `0` stored for unnumbered regions. -/
def WellFormed (i : NagenawaInstance) : Prop :=
  0 < rows i ∧ 0 < cols i ∧ (∀ row ∈ i.1, row.length = cols i) ∧
    (∀ row ∈ i.1, ∀ k ∈ row, k < i.2.length) ∧
    (∀ k < i.2.length, ((grid (rows i) (cols i)).induce {p | region i p = k}).Connected) ∧
    ∀ e ∈ i.2, e.1 = false → e.2 = 0

/-- A rectangular loop `(r₁, c₁, r₂, c₂)`: the boundary of the rectangle with corner cells
`(r₁, c₁)` and `(r₂, c₂)`. -/
abbrev Loop := ℕ × ℕ × ℕ × ℕ

/-- The loop `L` lies in an `m × n` grid and is a rectangle: `r₁ < r₂ < m` and `c₁ < c₂ < n`. -/
def IsLoop (m n : ℕ) (L : Loop) : Prop :=
  L.1 < L.2.2.1 ∧ L.2.2.1 < m ∧ L.2.1 < L.2.2.2 ∧ L.2.2.2 < n

/-- The loop `L` crosses the cell `(r, c)`. -/
def Crosses (L : Loop) (r c : ℕ) : Prop :=
  ((r = L.1 ∨ r = L.2.2.1) ∧ L.2.1 ≤ c ∧ c ≤ L.2.2.2) ∨
    ((c = L.2.1 ∨ c = L.2.2.2) ∧ L.1 ≤ r ∧ r ≤ L.2.2.1)

/-- The cell `(r, c)` is a corner of the loop `L`. -/
def IsCorner (L : Loop) (r c : ℕ) : Prop :=
  (r = L.1 ∨ r = L.2.2.1) ∧ (c = L.2.1 ∨ c = L.2.2.2)

/-- The unit segment from the center of cell `(r, c)` to the center of cell `(r, c + 1)` is an
edge of the loop `L`. -/
def HasHorizontalEdge (L : Loop) (r c : ℕ) : Prop :=
  (r = L.1 ∨ r = L.2.2.1) ∧ L.2.1 ≤ c ∧ c + 1 ≤ L.2.2.2

/-- The unit segment from the center of cell `(r, c)` to the center of cell `(r + 1, c)` is an
edge of the loop `L`. -/
def HasVerticalEdge (L : Loop) (r c : ℕ) : Prop :=
  (c = L.2.1 ∨ c = L.2.2.2) ∧ L.1 ≤ r ∧ r + 1 ≤ L.2.2.1

/-- Two loops share no corner and no edge. -/
def Compatible (L L' : Loop) : Prop :=
  ∀ r c, ¬ (IsCorner L r c ∧ IsCorner L' r c) ∧
    ¬ (HasHorizontalEdge L r c ∧ HasHorizontalEdge L' r c) ∧
    ¬ (HasVerticalEdge L r c ∧ HasVerticalEdge L' r c)

/-- The list of loops `S` solves the instance: every member is a rectangular loop in the grid,
distinct members share no corner and no edge, and every numbered region has exactly its number
of cells crossed by some loop. -/
def Solves (i : NagenawaInstance) (S : List Loop) : Prop :=
  (∀ L ∈ S, IsLoop (rows i) (cols i) L) ∧ S.Pairwise Compatible ∧
    ∀ k < i.2.length, (i.2.getD k (false, 0)).1 = true →
      {p : Cell i | region i p = k ∧ ∃ L ∈ S, Crosses L p.1 p.2}.ncard =
        (i.2.getD k (false, 0)).2

/-- Some list of rectangular loops solves the instance. -/
def NagenawaFeasible (i : NagenawaInstance) : Prop :=
  ∃ S : List Loop, Solves i S

open Classical in
/-- NAGENAWA as a decision problem over bitstrings. -/
noncomputable def nagenawaDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := NagenawaInstance) x with
  | some i => decide (WellFormed i ∧ NagenawaFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.Nagenawa
