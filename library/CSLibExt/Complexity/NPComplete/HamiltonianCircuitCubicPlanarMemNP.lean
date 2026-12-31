/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedMemNP
import CSLibExt.Complexity.NPComplete.HamiltonianPathCubicPlanarMemNP
import CSLibExt.Computability.Complexity.PairedCertificates

/-!
# HAMILTONIAN CIRCUIT on planar cubic graphs belongs to NP

A graph with a Hamiltonian circuit has a Hamiltonian path. So the problem is the conjunction of
HAMILTONIAN CIRCUIT on all graphs and HAMILTONIAN PATH on planar cubic graphs. Both belong to NP.
The second one supplies planarity and the degree condition.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanar

open BitstringEncoding
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible hamiltonianCycleUndirectedDec
  hamiltonianCycleUndirected_mem_NP)
open HamiltonianPathCubicPlanar (hamiltonianPathCubicPlanarDec hamiltonianPathCubicPlanar_mem_NP)
open HamiltonianPathUndirected (HamiltonianPathUndirectedFeasible)

/-- Without its first vertex, a Hamiltonian circuit is a Hamiltonian path. -/
private theorem path_of_circuit {i : HamiltonianCycleUndirectedInstance}
    (h : HamiltonianCycleUndirectedFeasible i) : HamiltonianPathUndirectedFeasible i := by
  obtain ⟨hn, hG⟩ := h
  obtain ⟨a, p, hp⟩ := hG (by rw [Fintype.card_fin]; omega)
  have ht := hp.isHamiltonian_tail
  refine ⟨p.tail.support, ht.isPath.support_nodup, ?_, ht.mem_support, fun j hj => ?_⟩
  · rw [SimpleGraph.Walk.length_support, ht.length_add_one_eq, Fintype.card_fin]
  · exact List.isChain_iff_getElem.mp p.tail.isChain_adj_support j hj

/-- **HAMILTONIAN CIRCUIT ON PLANAR CUBIC GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitCubicPlanar_mem_NP :
    hamiltonianCircuitCubicPlanarDec ∈ Cslib.Complexity.NP := by
  have h : hamiltonianCircuitCubicPlanarDec =
      fun x => hamiltonianCycleUndirectedDec x && hamiltonianPathCubicPlanarDec x := by
    funext x
    cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
    | none => simp [hamiltonianCircuitCubicPlanarDec, hamiltonianCycleUndirectedDec, hx]
    | some i =>
      rw [Bool.eq_iff_iff]
      simp only [hamiltonianCircuitCubicPlanarDec, hamiltonianCycleUndirectedDec,
        hamiltonianPathCubicPlanarDec, hx, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨⟨⟨hw, hr⟩, hp⟩, hf⟩ => ⟨⟨hw, hf⟩, ⟨hw, hr, hp⟩, path_of_circuit hf⟩,
        fun ⟨⟨hw, hf⟩, ⟨_, hr, hp⟩, _⟩ => ⟨⟨⟨hw, hr⟩, hp⟩, hf⟩⟩
  rw [h]
  exact Cslib.Complexity.and_mem_NP hamiltonianCycleUndirected_mem_NP
    hamiltonianPathCubicPlanar_mem_NP

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanar
