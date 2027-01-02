/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBiconnectedDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnectedHardness
import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedMemNP
import CSLibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanarHardness
import CSLibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanarMemNP
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.Preimage

/-!
# HAMILTONIAN CIRCUIT on 2-connected cubic planar graphs: membership in NP and NP-hardness

* **Membership.** Every graph with a vertex has an independent set with one vertex. So INDEPENDENT
  SET on 2-connected cubic planar graphs, with the bound `1`, recognizes the 2-connected cubic
  planar graphs. The problem is the conjunction of this one and HAMILTONIAN CIRCUIT on all graphs.
  Both belong to NP.
* **Hardness.** The reduction from SAT is the one to HAMILTONIAN CIRCUIT on 2-connected cubic planar
  bipartite graphs. Each of its outputs is the instance `(0, [])`, which both problems reject, or a
  well-formed instance whose graph is cubic, planar and bipartite. A yes-instance is 2-connected,
  because a Hamiltonian circuit without one of its vertices is a path through all the others.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBiconnected

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open KeyTheorems.PHCollapse (polyEncode)
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible hamiltonianCycleUndirectedDec
  hamiltonianCycleUndirected_mem_NP)
open IndependentSetTwoConnectedCubicPlanar (independentSetTwoConnectedCubicPlanarDec
  independentSetTwoConnectedCubicPlanar_mem_NP isVertexConnected_two_of_isHamiltonian)

/-- The instance of INDEPENDENT SET with the same graph and the bound `1`, as a bit string. -/
private def boundOne (x : List Bool) : List Bool :=
  (bitDecode x).elim [] fun i : HamiltonianCycleUndirectedInstance => bitEncode (i.1, i.2, 1)

private theorem polyBoundOne : IsPolyTime boundOne :=
  PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (.comp (.pair .fst (.pair .snd (.const 1))) ⟨bitEncode, polyEncode, fun _ => rfl⟩) []

/-- **HAMILTONIAN CIRCUIT on 2-connected cubic planar graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitCubicPlanarBiconnected_mem_NP :
    hamiltonianCircuitCubicPlanarBiconnectedDec ∈ Cslib.Complexity.NP := by
  have h : hamiltonianCircuitCubicPlanarBiconnectedDec = fun x =>
      hamiltonianCycleUndirectedDec x &&
        (independentSetTwoConnectedCubicPlanarDec ∘ boundOne) x := by
    funext x
    cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
    | none =>
      simp [hamiltonianCircuitCubicPlanarBiconnectedDec, hamiltonianCycleUndirectedDec, hx]
    | some i =>
      rw [Bool.eq_iff_iff]
      simp only [hamiltonianCircuitCubicPlanarBiconnectedDec, hamiltonianCycleUndirectedDec,
        independentSetTwoConnectedCubicPlanarDec, Function.comp_apply, boundOne, hx,
        Option.elim_some, bitDecode_bitEncode, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hw, hc, hr, hp⟩, hf⟩
        exact ⟨⟨hw, hf⟩, ⟨hw.2, hc, hr, hp, Nat.one_pos, hw.1⟩, {⟨0, hw.1⟩}, by simp, by simp⟩
      · rintro ⟨⟨hw, hf⟩, ⟨-, hc, hr, hp, -⟩, -⟩
        exact ⟨⟨hw, hc, hr, hp⟩, hf⟩
  rw [h]
  exact Cslib.Complexity.and_mem_NP hamiltonianCycleUndirected_mem_NP
    (comp_mem_NP independentSetTwoConnectedCubicPlanar_mem_NP polyBoundOne)

/-- **SAT reduces to HAMILTONIAN CIRCUIT on 2-connected cubic planar graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey, Johnson and Tarjan (1976); Garey and Johnson (1979),
[GT37] (parent problem). -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitCubicPlanarBiconnected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitCubicPlanarBiconnectedDec := by
  apply HamiltonianCircuitCubicPlanarBipartiteBiconnected.satDec_polyManyOneRed_of_agree
  · intro i hw hr hp _
    simp only [hamiltonianCircuitCubicPlanarBiconnectedDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨And.right, fun hf => ⟨⟨hw, isVertexConnected_two_of_isHamiltonian hf.2 ?_, hr, hp⟩, hf⟩⟩
    rw [Fintype.card_fin]
    exact hf.1
  · simp [hamiltonianCircuitCubicPlanarBiconnectedDec, bitDecode_bitEncode,
      HamiltonianCycleUndirectedFeasible]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBiconnected
