/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesPlanarDefs
import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesMemNP
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
import CSLibExt.Computability.Complexity.PairedCertificates

/-!
# PARTITION INTO TRIANGLES for planar graphs belongs to NP

`partitionIntoTrianglesPlanar_mem_NP` proves that the restriction of PARTITION INTO TRIANGLES to
planar graphs belongs to `Cslib.Complexity.NP`. The problem and its sources are recorded in
`CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesPlanarDefs`.

The proof combines two problems in NP: PARTITION INTO TRIANGLES, and the recognition of planar
graphs given by a list of arcs (`PlanarKernelDegreeBounded.planar_mem_np`). Both read the same
input, a number of vertices and a list of pairs. The other condition of the restriction, that the
number of vertices is a multiple of 3, holds whenever the vertices can be partitioned into
triangles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoTrianglesPlanar

open BitstringEncoding (bitDecode)
open PartitionIntoTriangles (PartitionIntoTrianglesInstance PartitionIntoTrianglesFeasible
  partitionIntoTrianglesDec partitionIntoTriangles_mem_NP)
open PlanarKernelDegreeBounded (planarDec planar_mem_np)

/-- If the vertices can be partitioned into triangles, then their number is a multiple of 3. -/
private theorem three_dvd {i : PartitionIntoTrianglesInstance}
    (h : PartitionIntoTrianglesFeasible i) : 3 ∣ i.1 := by
  obtain ⟨ts, hp, ht, -⟩ := h
  rw [← List.length_finRange (n := i.1), ← hp.length_eq, List.length_flatten]
  exact List.dvd_sum (List.forall_mem_map.mpr fun t h => (ht t h).1 ▸ dvd_rfl)

/-- **PARTITION INTO TRIANGLES belongs to NP for planar graphs.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoTrianglesPlanar_mem_NP :
    partitionIntoTrianglesPlanarDec ∈ Cslib.Complexity.NP := by
  have h : partitionIntoTrianglesPlanarDec =
      fun x => partitionIntoTrianglesDec x && planarDec x := by
    funext x
    cases hx : bitDecode (α := PartitionIntoTrianglesInstance) x with
    | none => simp [partitionIntoTrianglesPlanarDec, partitionIntoTrianglesDec, hx]
    | some i =>
      rw [Bool.eq_iff_iff]
      simp only [partitionIntoTrianglesPlanarDec, partitionIntoTrianglesDec, planarDec, hx,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hw, hp, -⟩, hf⟩
        exact ⟨⟨hw, hf⟩, ⟨hw.1, fun e he => (hw.2 e he).imp_right (.imp_right And.left)⟩, hp⟩
      · rintro ⟨⟨hw, hf⟩, -, hp⟩
        exact ⟨⟨hw, hp, three_dvd hf⟩, hf⟩
  rw [h]
  exact Cslib.Complexity.and_mem_NP partitionIntoTriangles_mem_NP planar_mem_np

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoTrianglesPlanar
