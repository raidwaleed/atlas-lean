/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesPlanarMemNP
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum

/-!
# Tests for PARTITION INTO TRIANGLES on planar graphs

A verifier accepts a short certificate for a triangle. It accepts none for the complete graph on six
vertices, which two triangles cover but which is not planar, and none for a bit string that encodes
no instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoTrianglesPlanarMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open PartitionIntoTriangles PartitionIntoTrianglesPlanar

private abbrev triangle : PartitionIntoTrianglesInstance := (3, [(0, 1), (1, 2), (0, 2)])

private abbrev k6 : PartitionIntoTrianglesInstance :=
  (6, (List.range 6 ×ˢ List.range 6).filter fun e => e.1 < e.2)

private theorem graph_eq_top {i : PartitionIntoTrianglesInstance}
    (h : ∀ u v : Fin i.1, u ≠ v → (u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2) : Graph i = ⊤ :=
  top_unique fun u v huv => (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv, h u v huv⟩

-- Without the planarity condition `k6` is a yes-instance.
example : partitionIntoTrianglesDec (bitEncode k6) = true := by
  simp only [partitionIntoTrianglesDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold PartitionIntoTriangles.WellFormed; decide, [[0, 1, 2], [3, 4, 5]], by decide,
    by decide, fun _ _ _ _ _ _ h => by rwa [graph_eq_top (by decide)]⟩

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length ∧
      V (bitEncode triangle, w) = true) ∧
    ∀ x ∈ [bitEncode k6, [true]], ∀ w : List Bool, w.length ≤ p.eval x.length →
      V (x, w) = false := by
  obtain ⟨p, V, hV, hL⟩ := partitionIntoTrianglesPlanar_mem_NP
  refine ⟨p, V, hV, (hL _).mp ?_, fun x hx w hw => Bool.eq_false_iff.mpr fun h => ?_⟩
  · simp only [partitionIntoTrianglesPlanarDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨⟨by unfold PartitionIntoTriangles.WellFormed; decide,
      CompleteGraphFour.triangle_isPlanar, by decide⟩, [[0, 1, 2]], by decide, by decide,
      fun _ _ _ _ _ _ h => by rwa [graph_eq_top (by decide)]⟩
  · have h := (hL x).mpr ⟨w, hw, h⟩
    obtain rfl | rfl : x = bitEncode k6 ∨ x = [true] := by simpa using hx
    · simp only [partitionIntoTrianglesPlanarDec, bitDecode_bitEncode, decide_eq_true_eq] at h
      have hk : (⊤ : SimpleGraph (Fin 6)).IsPlanar :=
        graph_eq_top (i := k6) (by decide) ▸ h.1.2.1
      simpa using (SimpleGraph.IsPlanar.degree_sum_bounds _ hk (by simp)).1
    · exact Bool.false_ne_true h

end CSLibExtTest.Complexity.NPComplete.PartitionIntoTrianglesPlanarMemNP
