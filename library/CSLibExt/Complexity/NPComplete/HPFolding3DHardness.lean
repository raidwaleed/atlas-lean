/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PROTEIN FOLDING IN THE 3D HP MODEL is NP-complete

Source:
B. Berger and T. Leighton, "Protein folding in the hydrophobic-hydrophilic (HP) model is
NP-complete", Journal of Computational Biology 5 (1998), 27-40, doi:10.1089/cmb.1998.5.27.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HPFoldingDefs
import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Reduction
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# PROTEIN FOLDING IN THE 3D HP MODEL is NP-complete

INSTANCE: a string `s` over `{H, P}` and an integer `K`. QUESTION: is there a folding of `s` in
the cubic lattice `ℤ³` (a self-avoiding walk: a one-to-one map of the residues to lattice points
sending consecutive residues to adjacent points) with at least `K` H-H contacts (pairs of `H`
residues not consecutive in `s` that are mapped to adjacent lattice points)?

This is PROTEIN FOLDING IN THE HP MODEL (`HPFoldingHardness`, which proves the square-lattice
case) on the cubic lattice: the instance type `HPFolding.HPFoldingInstance`, the foldings
`HPFolding.IsFolding`, the contacts `HPFolding.contacts` and the decision problem
`HPFolding.hpFoldingDec` are reused with dimension `3`, i.e., on MathlibExt's
`StatMech.Lattice.hypercubicLattice 3`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings are no-instances.

Membership in NP is proved in `CSLibExt.Complexity.NPComplete.HPFolding3DMemNP`. This module
proves the remaining polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
from SAT (`Cslib.CookLevin.satDec`) to `HPFolding.hpFoldingDec 3`.

## Credit
The NP-hardness is the result of Berger and Leighton. Their paper was not consulted: the string used
here was made for this proof, and it may differ from theirs. This formalization makes no claim of
independence or priority.

## Map of the proof
The files are in `HPFolding3D/Internal`, and the names without a namespace are in `Internal`.

- **Source problem** (`Encode`, `Reduction`). SAT reduces to 3-PARTITION with polynomially bounded
  numbers (`ThreePartition.satDec_polyManyOneRed_threePartition_bounded`), so the numbers can be
  written in unary. An instance without numbers goes to the empty string with the bound `0` on the
  contacts, and one whose numbers have the wrong count or the wrong sum to the empty string with the
  bound `1` (`build`). Otherwise a large number is added to each of the `3 p` numbers, and three
  times this number to the sum of a bin (`data`). A full bin then has exactly three items, so the
  items fill `p` bins exactly when the instance has a solution (`packs_iff`).
- **The string** (`Word`). A bead is a hydrophobic residue between two polar ones. The string has a
  run of beads for each item, with `Data.scale` beads for each unit of the item, `p + 1` runs of two
  beads, the separators, and three long runs. Polar stretches join the runs, and a stretch of
  hydrophobic residues ends the string (`Data.blocks`, `Data.chain`). It has `m ^ 3` hydrophobic
  residues in all.
- **Contacts and cubes** (`Cube`, `Contacts`, `Word`). A folding has at least the required number of
  contacts exactly when the hydrophobic residues fill a cube of side `m` (`le_contacts_iff`,
  `feasible_iff_traces`). By the Loomis-Whitney inequality for three projections, of the sets of
  `m ^ 3` sites only a cube has so many adjacent pairs (`cube_of_pairs`).
- **From a folding to a packing** (`Threads`, `Runs`, `Line`, `Unpack`).
  - The polar neighbours of a bead are outside the cube, so a bead lies on an edge of the cube, and
    consecutive beads of a run lie at adjacent sites (`threads`). So a run is a path on the edges.
  - The lengths of the long runs leave no choice: these runs cover the eight corners and fill eleven
    of the twelve edges (`Long.free_edge`). The items and the separators are on the last edge.
  - An end of a long run is next to a corner that is not on the last edge (`Long.end_corner`). The
    polar stretches from there to the first and the last separator are only a little longer than the
    side of the cube, so each of these two separators is near an end of the last edge. By the parity
    of lattice distances the two ends are different. So there is no room for an item beyond the
    outermost separators.
  - Consecutive separators are so close to each other that a gap between separators has room for one
    bin and a surplus that is smaller than one unit of an item. So no gap holds more than a bin, and
    since `p` gaps hold all items, every bin is full (`Line.packs`, `unpack`).
- **From a packing to a folding** (`Route`, `Beads`, `Frame`, `Loops`, `Train`, `Solid`, `Pack`).
  The long runs are laid along eleven edges, and the separators and the items of each bin along the
  last one. The polar stretch between two of these short runs makes a loop outside the cube in a
  plane of its own, so no two loops meet (`train`). The last stretch of hydrophobic residues fills
  the rest of the cube (`solid_run`). Together this is a folding (`pack`).
- **Polynomial time** (`Encode`). The string is computed from the bound in unary and the 3-PARTITION
  instance in polynomial time (`poly_build`).
- **This module** composes the two reductions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open KeyTheorems.PHCollapse (polyConst polyEncode)
open HPFolding

/-- **SAT reduces to PROTEIN FOLDING IN THE 3D HP MODEL.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Berger and Leighton (1998). -/
public theorem satDec_polyManyOneRed_hpFolding3D :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (HPFolding.hpFoldingDec 3) := by
  obtain ⟨f, hf, hsat, p, hp⟩ :=
    ThreePartition.satDec_polyManyOneRed_threePartition_bounded
  obtain ⟨C, hC, hCe⟩ : PolyCanonical ThreePartition.ThreePartitionInstance :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat
  have hdec : PolyDecodable ThreePartition.ThreePartitionInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  obtain ⟨G, hG, hGe⟩ := Internal.poly_build
  -- The bound on the numbers, in unary.
  let u (x : List Bool) : List Bool := List.replicate (p.eval x.length) true
  have hfold (i : HPFoldingInstance) :
      hpFoldingDec 3 (bitEncode i) = true ↔ HPFoldingFeasible 3 i := by simp [hpFoldingDec]
  -- A bit string that does not decode goes to the empty string, which has no contact.
  refine ⟨fun x => if (bitDecode (α := ThreePartition.ThreePartitionInstance) (f x)).isSome then
      G (delimit (bitEncode (u x)) ++ C (f x)) else bitEncode (([], 1) : HPFoldingInstance),
    polyIte (hdec _ hf) ((polyPack ((polyReplicate p).comp polyEncode) (hf.comp hC)).comp hG)
      (polyConst _), fun x => ?_⟩
  rw [hsat x, Bool.eq_iff_iff]
  simp only [ThreePartition.threePartitionDec]
  cases hi : bitDecode (α := ThreePartition.ThreePartitionInstance) (f x) with
  | none =>
    simp [hfold, Internal.empty_feasible_iff]
  | some i =>
    obtain ⟨l, b⟩ := i
    obtain ⟨hl, hb⟩ := hp x (l, b) hi
    have hu : (u x).length = p.eval x.length := List.length_replicate
    simp only [Option.isSome_some, ite_true, decide_eq_true_eq]
    rw [hCe _ _ hi, ← PolyRaw.encode_pair, hGe, hfold]
    exact Internal.build_spec (u x) (hu ▸ hb) fun a ha => hu ▸ hl a ha

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D
