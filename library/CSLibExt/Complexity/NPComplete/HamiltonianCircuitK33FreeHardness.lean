/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitK33FreeDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnectedHardness
import MathlibExt.Combinatorics.SimpleGraph.PlanarK33

/-!
# SAT reduces to HAMILTONIAN CIRCUIT for K₃,₃-free graphs

The reduction is the one to HAMILTONIAN CIRCUIT on 2-connected cubic planar bipartite graphs. Each
of its outputs is the instance `(0, [])`, which both problems reject, or a well-formed instance with
a planar graph. A planar graph contains no subdivision of `K₃,₃`, so on such an instance the two
problems ask the same question.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitK33Free

open BitstringEncoding
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedFeasible)

/-- **SAT reduces to HAMILTONIAN CIRCUIT for K₃,₃-free graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37], comment; Johnson (1985),
Table 1; de Figueiredo, de Melo, Sasaki and Silva (2022), Table 1. -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitK33Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitK33FreeDec := by
  apply HamiltonianCircuitCubicPlanarBipartiteBiconnected.satDec_polyManyOneRed_of_agree
  · intro i hw _ hp _
    have h : WellFormed i := ⟨hw, fun ⟨_, _, p, hab, _, h⟩ => hp.not_subdivision_K33 hab p h⟩
    simp only [hamiltonianCircuitK33FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact and_iff_right h
  · simp [hamiltonianCircuitK33FreeDec, bitDecode_bitEncode, HamiltonianCycleUndirectedFeasible]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitK33Free
