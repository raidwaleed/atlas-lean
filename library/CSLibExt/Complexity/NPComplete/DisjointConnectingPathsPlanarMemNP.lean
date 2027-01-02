/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsPlanarDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.Preimage

/-!
# DISJOINT CONNECTING PATHS for planar graphs belongs to NP

The problem is the conjunction of DISJOINT CONNECTING PATHS and planarity of the graph. Both belong
to NP. The planarity test reads the number of vertices and the list of edges, without the pairs of
vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPathsPlanar

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open KeyTheorems.PHCollapse (polyEncode)
open DisjointConnectingPaths (DisjointConnectingPathsInstance disjointConnectingPathsDec
  disjointConnectingPaths_mem_NP)
open PlanarKernelDegreeBounded (planarDec planar_mem_np)

/-- The graph of an instance as a bit string, without the pairs of vertices. -/
private def graphBits (x : List Bool) : List Bool :=
  (bitDecode x).elim [] fun i : DisjointConnectingPathsInstance => bitEncode (i.1, i.2.1)

private theorem polyGraphBits : IsPolyTime graphBits := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  exact PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd hd))
    (.comp (.pair .fst (.comp .snd .fst)) ⟨bitEncode, polyEncode, fun _ => rfl⟩) []

/-- **DISJOINT CONNECTING PATHS for planar graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem disjointConnectingPathsPlanar_mem_NP :
    disjointConnectingPathsPlanarDec ∈ Cslib.Complexity.NP := by
  have h : disjointConnectingPathsPlanarDec =
      fun x => disjointConnectingPathsDec x && (planarDec ∘ graphBits) x := by
    funext x
    cases hx : bitDecode (α := DisjointConnectingPathsInstance) x with
    | none => simp [disjointConnectingPathsPlanarDec, disjointConnectingPathsDec, hx]
    | some i =>
      rw [Bool.eq_iff_iff]
      simp only [disjointConnectingPathsPlanarDec, disjointConnectingPathsDec, planarDec,
        Function.comp_apply, graphBits, hx, Option.elim_some, bitDecode_bitEncode,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hw, hp⟩, hf⟩
        refine ⟨⟨hw, hf⟩, ⟨hw.1.1, fun e he => ?_⟩, hp⟩
        obtain ⟨hu, hv, hne, -⟩ := hw.1.2 e he
        exact ⟨hu, hv, hne⟩
      · rintro ⟨⟨hw, hf⟩, -, hp⟩
        exact ⟨⟨hw, hp⟩, hf⟩
  rw [h]
  exact Cslib.Complexity.and_mem_NP disjointConnectingPaths_mem_NP
    (comp_mem_NP planar_mem_np polyGraphBits)

end MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPathsPlanar
