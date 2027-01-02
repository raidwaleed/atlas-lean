/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitDecision
public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit.Reduction

/-!
# HAMILTONIAN CIRCUIT IN GRID GRAPHS is NP-hard

The theorem `satDec_polyManyOneRed_gridGraphHamiltonianCircuit` reduces satisfiability to
HAMILTONIAN CIRCUIT IN GRID GRAPHS. The reduction sends a formula to a grid graph. The modules of
the folder `GridGraphHamiltonianCircuit` build this graph and prove the reduction correct: `Tour`
describes a Hamiltonian circuit of a grid graph by the edges that it uses, `Blocks` draws the graph
of a formula in blocks of eight by eight positions and checks the single blocks, `Correctness` puts
the blocks together, and `Reduction` writes the points in polynomial time.

The NP-hardness is a theorem of Itai, Papadimitriou and Szwarcfiter, formalized here with a graph
drawn for this purpose.

## References

* [A. Itai, C. H. Papadimitriou and J. L. Szwarcfiter,
  *Hamilton paths in grid graphs*][itai1982hamilton] (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit

open MetaMathlibExt.BitstringEncoding

/-- **SAT reduces to HAMILTONIAN CIRCUIT IN GRID GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Itai, Papadimitriou and Szwarcfiter (1982). -/
public theorem satDec_polyManyOneRed_gridGraphHamiltonianCircuit :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec gridGraphHamiltonianCircuitDec := by
  obtain ⟨G, hG, h⟩ := Blocks.exists_reduction
  refine ⟨fun w => bitEncode (G w), hG, fun w => ?_⟩
  obtain ⟨-, hw, hs⟩ := h w
  rw [Bool.eq_iff_iff, hs]
  simp only [gridGraphHamiltonianCircuitDec, bitDecode_bitEncode, hw, true_and, decide_eq_true_eq]

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
