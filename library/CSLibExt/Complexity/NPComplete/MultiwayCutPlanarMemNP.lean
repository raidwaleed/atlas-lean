/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MultiwayCutMemNP
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.Preimage

/-!
# MULTIWAY CUT ON PLANAR GRAPHS belongs to NP

`multiwayCutPlanar_mem_NP` proves that the restriction of MULTIWAY CUT to planar graphs and
positive bounds belongs to `Cslib.Complexity.NP`. The problem and its sources are recorded in
`CSLibExt.Complexity.NPComplete.MultiwayCutPlanarDefs`.

The proof combines two problems in NP: MULTIWAY CUT itself, and the recognition of planar graphs
given by a list of arcs (`PlanarKernelDegreeBounded.planar_mem_np`). The second one gets the edges
of the instance as its arcs. If the bound is `0`, it gets a loop instead, which it rejects.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding FrameLoop
open MultiwayCut (MultiwayCutInstance multiwayCutDec multiwayCut_mem_NP)
open PlanarKernelDegreeBounded (planarDec planar_mem_np)

/-- The edges of an instance as a list of arcs, or a loop if the bound is `0`. -/
private def arcs (i : MultiwayCutInstance) : Kernel.KernelInstance :=
  (i.1, if 0 < i.2.2.2 then i.2.1 else [(0, 0)])

/-- The arcs of the instance encoded by a bit string, as a bit string. -/
private def arcBits (x : List Bool) : List Bool := bitEncode ((bitDecode x).elim (0, []) arcs)

/-- **MULTIWAY CUT ON PLANAR GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiwayCutPlanar_mem_NP :
    multiwayCutPlanarDec ∈ Cslib.Complexity.NP := by
  have hpoly : IsPolyTime arcBits := (PolyRaw.decodeElim
    (by apply_rules [polyCanonical_prod, polyCanonical_list, polyCanonical_nat])
    (by apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat])
    (by unfold arcs; fun_prop) (0, [])).comp KeyTheorems.PHCollapse.polyEncode
  have h : multiwayCutPlanarDec = fun x => multiwayCutDec x && planarDec (arcBits x) := by
    funext x
    cases hx : bitDecode (α := MultiwayCutInstance) x with
    | none => simp [multiwayCutPlanarDec, multiwayCutDec, hx]
    | some i =>
      rw [Bool.eq_iff_iff]
      simp only [multiwayCutPlanarDec, multiwayCutDec, planarDec, arcBits, hx, Option.elim_some,
        bitDecode_bitEncode, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hK : 0 < i.2.2.2
      · rw [show arcs i = (i.1, i.2.1) by simp [arcs, hK]]
        constructor
        · rintro ⟨⟨hw, hp, -⟩, hf⟩
          refine ⟨⟨hw, hf⟩, ⟨hw.1, fun e he => ?_⟩, hp⟩
          obtain ⟨h₁, h₂, h₃, -⟩ := hw.2.1 e he
          exact ⟨h₁, h₂, h₃⟩
        · rintro ⟨⟨hw, hf⟩, -, hp⟩
          exact ⟨⟨hw, hp, hK⟩, hf⟩
      · refine iff_of_false (fun h => hK h.1.2.2) fun h => ?_
        exact (h.2.1.2 (0, 0) (by simp [arcs, hK])).2.2 rfl
  rw [h]
  exact Cslib.Complexity.and_mem_NP multiwayCut_mem_NP (comp_mem_NP planar_mem_np hpoly)

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar
