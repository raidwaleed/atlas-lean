/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Function
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# RIKUDO: definitions

Nguyen and Perrot (2022), Section 2, set Rikudo on the hexagonal grid whose cells have a corner on
top (pointy orientation). Let `C` be the set of its cells. The cells of a set `τ ⊂ C` are the
vertices of a graph `G_τ` without loops, in which two cells are joined when they have a common
edge; `τ` is called connected if `G_τ` is. The data of a game are a finite connected set `τ` of
`n = |τ|` cells and
* numbers from `{1, …, n}` that already stand in some of the cells, none of them twice: an
  injective map `m` into `{1, …, n}`, defined on a part of `τ`;
* some pairs of cells with a common edge, given as links: a set `p` of adjacent pairs.

A solution writes each of the numbers `1, …, n` into one cell of `τ`, so it is a bijection `s` from
`τ` to `{1, …, n}`. Let `↔_s` be the symmetric relation between cells whose numbers differ by
exactly `1`. The solution has to satisfy:
* cells related by `↔_s` always have a common edge, so the cells of `τ`, taken in the order of
  their numbers, form a Hamiltonian path of `G_τ`;
* the numbers that already stand there are kept: `s(c) = m(c)` wherever `m` is defined;
* the two cells of every given link are related by `↔_s`: `p ⊆ ↔_s`.

RIKUDO asks whether a game admits a solution. Theorem 1 shows it NP-hard; the authors remark that
it clearly lies in NP.

A finite board is listed in nonnegative axial coordinates. A solution numbers the cells from
one to the board size, respecting the given numbers and links. Successive numbers must occupy
adjacent cells. `rikudoDec` rejects malformed boards and inputs that fail to decode.

Cells are given in axial coordinates of the pointy hexagonal grid: in `ℤ²`, cell `(q, r)` shares
an edge with exactly the six cells `(q ± 1, r)`, `(q, r ± 1)`, `(q + 1, r - 1)` and
`(q - 1, r + 1)`. Every finite instance can be translated into non-negative coordinates, which
preserves adjacency, so cells are pairs of natural numbers and `HexAdj` compares them in `ℤ²`.
The map `s` is a function on cells whose restriction to `τ` is a bijection onto `{1, ..., n}`;
`↔_s ⊆` adjacency is stated as: cells of `τ` with consecutive numbers share an edge.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`.

`rikudo_npComplete` in `CSLibExt.Complexity.NPComplete.RikudoNPComplete` proves that the problem is
NP-complete, in the same form as the results under `CSLibExt.Computability.Complexity.Karp`:
membership in `MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one reduction from
every language in `NP` (`Cslib.CookLevin.PolyManyOneRed`).

Source:
V.-H. Nguyen and K. Perrot, "Rikudo is NP-complete", Theoretical Computer Science 910 (2022),
34-47, doi:10.1016/j.tcs.2022.01.034 (arXiv:2101.09332).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Rikudo

/-- A cell of the hexagonal grid, in non-negative axial coordinates `(q, r)`. -/
abbrev HexCell := ℕ × ℕ

/-- Two cells share an edge: their axial coordinates differ by one of the six offsets
`(±1, 0)`, `(0, ±1)`, `(1, -1)`, `(-1, 1)`. -/
def HexAdj (c d : HexCell) : Prop :=
  ((d.1 : ℤ) - c.1, (d.2 : ℤ) - c.2) ∈
    ([(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)] : List (ℤ × ℤ))

/-- The adjacency graph of the hexagonal grid. -/
def hexGraph : SimpleGraph HexCell := SimpleGraph.fromRel HexAdj

/-- An instance: the cells of `τ`, the placed numbers `m` as `(cell, number)` pairs, and the
given adjacencies `p` as pairs of cells. -/
abbrev RikudoInstance := List HexCell × List (HexCell × ℕ) × List (HexCell × HexCell)

/-- Well-formedness of an instance: `τ` is a duplicate-free list of cells forming a connected
graph `G_τ`; `m` is a partial injective map from `τ` to `{1, ..., n}`; every given adjacency
joins two cells of `τ` that share an edge. -/
def WellFormed (i : RikudoInstance) : Prop :=
  i.1.Nodup ∧ (hexGraph.induce {c | c ∈ i.1}).Connected ∧
    (∀ e ∈ i.2.1, e.1 ∈ i.1 ∧ 1 ≤ e.2 ∧ e.2 ≤ i.1.length) ∧
    (i.2.1.map Prod.fst).Nodup ∧ (i.2.1.map Prod.snd).Nodup ∧
    ∀ e ∈ i.2.2, e.1 ∈ i.1 ∧ e.2 ∈ i.1 ∧ HexAdj e.1 e.2

/-- The game admits a solution `s`. -/
def RikudoFeasible (i : RikudoInstance) : Prop :=
  ∃ s : HexCell → ℕ, Set.BijOn s {c | c ∈ i.1} (Set.Icc 1 i.1.length) ∧
    -- `↔_s` is contained in the adjacency relation
    (∀ c ∈ i.1, ∀ d ∈ i.1, s c + 1 = s d → HexAdj c d) ∧
    -- respect given numbers
    (∀ e ∈ i.2.1, s e.1 = e.2) ∧
    -- respect given adjacencies
    ∀ e ∈ i.2.2, s e.1 + 1 = s e.2 ∨ s e.2 + 1 = s e.1

open Classical in
/-- RIKUDO as a decision problem over bitstrings. -/
noncomputable def rikudoDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := RikudoInstance) x with
  | some i => decide (WellFormed i ∧ RikudoFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.Rikudo
