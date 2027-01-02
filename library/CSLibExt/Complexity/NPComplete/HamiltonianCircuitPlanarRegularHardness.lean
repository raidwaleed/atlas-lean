/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegularDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.Reduction
import CSLibExt.Computability.Complexity.Basic
import MathlibExt.Computability.TuringMachine.Composition

/-!
# HAMILTONIAN CIRCUIT on planar k-regular graphs (k = 4, 5) is NP-hard

For `k = 4` and for `k = 5`, SAT reduces to HAMILTONIAN CIRCUIT restricted to planar `k`-regular
graphs. That these problems are NP-hard is a theorem of C. Picouleau, *Complexity of the Hamiltonian
cycle in regular graph problem*, Theoretical Computer Science 131(2) (1994), 463-473,
doi:10.1016/0304-3975(94)90185-6 (abstract, as quoted in `HamiltonianCircuitPlanarRegularDefs`).

The reduction of this module goes through exact hitting set: given a list of finite sets, is there a
set that contains exactly one element of each of them? Its parts are in the folder
`HamiltonianCircuitPlanarRegular/Internal`.

1. A list of sets gives a Boolean matrix (`HittingSet`), and the matrix gives a planar graph in
   which every vertex has degree two or three (`MatrixGraph`). This graph is Hamiltonian if and only
   if the answer for the list is yes.
2. An edge with an end of degree two is forced: every Hamiltonian cycle of the graph contains it. A
   small planar graph is put on every forced edge, such that all vertices get degree `k`
   (`Thicken`). The new graph is Hamiltonian if and only if the old one has a Hamiltonian cycle
   through all forced edges (`EdgeGadgetHamiltonian`), and so if and only if the old one is
   Hamiltonian.
3. A graph is planar if its vertices have three orders of a certain kind (`ThreeOrders`). For the
   old graph they come from a layout in columns (`MatrixGraph/Layout`), and they extend to the new
   vertices (`EdgeGadget`).
4. The vertices of the new graph have labels. The list of the labels and the test whether two of
   them are adjacent can be computed in polynomial time (`LabelGraph`, `Reduction`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open ExactHittingSet (ExactHittingSetInstance exactHittingSetDec)
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance)
open Internal (valid valid_iff rawValid thickOf rawThickOf wellFormed_thickOf feasible_thickOf_iff)

/-- **SAT reduces to HAMILTONIAN CIRCUIT on planar `k`-regular graphs for `k = 4` and `k = 5`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Picouleau (1994) (abstract). -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitPlanarRegular (k : ℕ)
    (_hk : k = 4 ∨ k = 5) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (hamiltonianCircuitPlanarRegularDec k) := by
  classical
  -- instances that are not well formed go to the graph without vertices
  let g (p : ExactHittingSetInstance) : HamiltonianCycleUndirectedInstance :=
    if valid p then thickOf k p.2 else (0, [])
  have hg : PolyRaw g := rawValid.ite (PolyRaw.snd.comp rawThickOf) (.const _)
  have hc : PolyCanonical ExactHittingSetInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have hd : PolyDecodable ExactHittingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have bad : ¬WellFormed k (0, []) := fun h => lt_irrefl _ h.1.1
  refine ExactHittingSet.satDec_polyManyOneRed_exactHittingSet.trans
    ⟨_, (hg.decodeElim hc hd (0, [])).comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  simp only [exactHittingSetDec, hamiltonianCircuitPlanarRegularDec]
  cases hx : bitDecode (α := ExactHittingSetInstance) x with
  | none => simp [hx, bad]
  | some p =>
    by_cases hp : ExactHittingSet.WellFormed p
    · simp [hx, g, valid_iff, hp, wellFormed_thickOf _hk, feasible_thickOf_iff _hk _ (r := p.1) hp]
    · simp [hx, g, valid_iff, hp, bad]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular
