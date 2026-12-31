/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBoundedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphGrundyNumberingMemNP
import CSLibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBoundedHardness
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
import CSLibExt.Computability.Complexity.PairedCertificates

/-!
# GRAPH GRUNDY NUMBERING for planar digraphs with degree bounds belongs to NP

The vertices at which a Grundy numbering is zero form a kernel. So the problem is the conjunction
of GRAPH GRUNDY NUMBERING on all digraphs and KERNEL on planar digraphs with the same degree
bounds. Both belong to NP. The second one supplies planarity and the degree bounds.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBounded

open BitstringEncoding
open GraphGrundyNumbering (GraphGrundyNumberingInstance graphGrundyNumberingDec
  graphGrundyNumbering_mem_NP)
open PlanarKernelDegreeBounded (planarKernelDegreeBoundedDec)

/-- **GRAPH GRUNDY NUMBERING for planar digraphs with degree bounds belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem planarGrundyNumberingDegreeBounded_mem_NP :
    planarGrundyNumberingDegreeBoundedDec ∈ Cslib.Complexity.NP := by
  have h : planarGrundyNumberingDegreeBoundedDec =
      fun x => graphGrundyNumberingDec x && planarKernelDegreeBoundedDec x := by
    funext x
    cases hx : bitDecode (α := GraphGrundyNumberingInstance) x with
    | none => simp [planarGrundyNumberingDegreeBoundedDec, graphGrundyNumberingDec, hx]
    | some i =>
      rw [Bool.eq_iff_iff]
      simp only [planarGrundyNumberingDegreeBoundedDec, graphGrundyNumberingDec,
        planarKernelDegreeBoundedDec, hx, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨hw, hf⟩ => ⟨⟨hw.1, hf⟩, hw, kernel_of_grundy hf⟩,
        fun ⟨⟨_, hf⟩, hw, _⟩ => ⟨hw, hf⟩⟩
  rw [h]
  exact Cslib.Complexity.and_mem_NP graphGrundyNumbering_mem_NP PlanarKernelDegreeBounded.mem_np

end MetaMathlibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBounded
