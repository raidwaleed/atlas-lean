/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.VerticalDecompositionCells
public import CSLibExt.Planning.MotionPlanning.VerticalCellsConnectivity

/-!
# Whole-plane query reduction to a bounded workspace

Given finitely many pairwise-disjoint closed polygonal obstacles in
the plane whose vertices have pairwise distinct x-coordinates, and
two query points, this module encloses the configuration in a large
triangle whose vertex x-coordinates avoid every obstacle
x-coordinate (LaValle, Planning Algorithms, Sec. 6.2.2: the bounded
workspace is chosen per query pair). Path-connectedness in the
whole-plane free space matches path-connectedness in the bounded
workspace, so the trapezoidal decomposition of the bounded workspace
answers whole-plane connectivity queries, with three extra vertices
of overhead.
-/

@[expose] public section

namespace Cslib.Planning.MotionPlanning.PolygonalWorkspace

open Set

/-- DEFINITIONAL: the point `(-3 * S - 2 * δ, -2 * S)`, the bottom-left
vertex of the outer triangle when `0 < S` and `0 < δ`. -/
def triA (S δ : ℝ) : plane := !₂[-3 * S - 2 * δ, -2 * S]

/-- DEFINITIONAL: the point `(3 * S, -2 * S)`, the bottom-right vertex
of the outer triangle `[triA S δ, triC S, triD S δ]` for every offset
`0 < δ`, when `0 < S`. -/
def triC (S : ℝ) : plane := !₂[3 * S, -2 * S]

/-- DEFINITIONAL: the point `(-3 * S - δ, 4 * S)`, the apex vertex of
the outer triangle when `0 < S` and `0 < δ`. -/
def triD (S δ : ℝ) : plane := !₂[-3 * S - δ, 4 * S]

/-- DEFINITIONAL: the set of `p` with `-2 * S ≤ p 1`,
`6 * S * p 0 + (6 * S + δ) * p 1 ≤ 6 * S ^ 2 - 2 * S * δ` and
`-6 * S * p 0 + δ * p 1 ≤ 18 * S ^ 2 + 10 * S * δ`; the closed outer
triangle when `0 < S` and `0 < δ`. -/
def outerTriRegion (S δ : ℝ) : Set plane :=
  {p | -2 * S ≤ p 1 ∧
    6 * S * p 0 + (6 * S + δ) * p 1 ≤ 6 * S ^ 2 - 2 * S * δ ∧
    -6 * S * p 0 + δ * p 1 ≤ 18 * S ^ 2 + 10 * S * δ}

/-- DEFINITIONAL: the set of `p` with `-2 * S < p 1`,
`6 * S * p 0 + (6 * S + δ) * p 1 < 6 * S ^ 2 - 2 * S * δ` and
`-6 * S * p 0 + δ * p 1 < 18 * S ^ 2 + 10 * S * δ`; the open outer
triangle when `0 < S` and `0 < δ`. -/
def outerTriInterior (S δ : ℝ) : Set plane :=
  {p | -2 * S < p 1 ∧
    6 * S * p 0 + (6 * S + δ) * p 1 < 6 * S ^ 2 - 2 * S * δ ∧
    -6 * S * p 0 + δ * p 1 < 18 * S ^ 2 + 10 * S * δ}

/-- DEFINITIONAL computation: `(triA S δ) 0 = -3 * S - 2 * δ`. -/
theorem triA_x (S δ : ℝ) : (triA S δ) 0 = -3 * S - 2 * δ := by simp [triA]

/-- DEFINITIONAL computation: `(triA S δ) 1 = -2 * S`. -/
theorem triA_y (S δ : ℝ) : (triA S δ) 1 = -2 * S := by simp [triA]

/-- DEFINITIONAL computation: `(triC S) 0 = 3 * S`. -/
theorem triC_x (S : ℝ) : (triC S) 0 = 3 * S := by simp [triC]

/-- DEFINITIONAL computation: `(triC S) 1 = -2 * S`. -/
theorem triC_y (S : ℝ) : (triC S) 1 = -2 * S := by simp [triC]

/-- DEFINITIONAL computation: `(triD S δ) 0 = -3 * S - δ`. -/
theorem triD_x (S δ : ℝ) : (triD S δ) 0 = -3 * S - δ := by simp [triD]

/-- DEFINITIONAL computation: `(triD S δ) 1 = 4 * S`. -/
theorem triD_y (S δ : ℝ) : (triD S δ) 1 = 4 * S := by simp [triD]

/-- For `0 < S` and `0 < δ`, the bottom vertices differ
(x-coordinates differ). -/
theorem triA_ne_triC (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    triA S δ ≠ triC S := by
  intro h
  have hx := congrArg (fun q : plane => q 0) h
  rw [triA_x, triC_x] at hx
  linarith

/-- For `0 < δ`, the bottom-left vertex differs from the apex
(x-coordinates differ). -/
theorem triA_ne_triD (S δ : ℝ) (hδ : 0 < δ) :
    triA S δ ≠ triD S δ := by
  intro h
  have hx := congrArg (fun q : plane => q 0) h
  rw [triA_x, triD_x] at hx
  linarith

/-- For `0 < S`, the bottom-right vertex differs from the apex
(y-coordinates differ). -/
theorem triC_ne_triD (S δ : ℝ) (hS : 0 < S) :
    triC S ≠ triD S δ := by
  intro h
  have hx := congrArg (fun q : plane => q 1) h
  rw [triC_y, triD_y] at hx
  linarith

/-- The explicit outer-triangle region is closed. -/
theorem isClosed_outerTriRegion (S δ : ℝ) : IsClosed (outerTriRegion S δ) := by
  simp only [outerTriRegion, ofPred_and]
  refine (isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)) <;> fun_prop

/-- For `0 < S` and `0 < δ`, the explicit outer-triangle region is
bounded. -/
theorem isBounded_outerTriRegion (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    Bornology.IsBounded (outerTriRegion S δ) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨5 * S + 2 * δ, fun p ⟨hc1, hc2, hc3⟩ => ?_⟩
  have h0 : p 0 ^ 2 ≤ (3 * S + 2 * δ) ^ 2 := sq_le_sq' (by nlinarith) (by nlinarith)
  have h1 : p 1 ^ 2 ≤ (4 * S) ^ 2 := sq_le_sq' (by linarith) (by nlinarith)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [mul_pos hS hδ]

/-- The open outer triangle is open. -/
theorem isOpen_outerTriInterior (S δ : ℝ) : IsOpen (outerTriInterior S δ) := by
  simp only [outerTriInterior, ofPred_and]
  refine (isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)) <;> fun_prop

/-- The open outer triangle lies inside the closed region. -/
theorem outerTriInterior_subset_region (S δ : ℝ) :
    outerTriInterior S δ ⊆ outerTriRegion S δ := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩

/-- For `0 < S` and `0 < δ`, the explicit outer-triangle region has
nonempty interior. -/
theorem interiorNonempty_outerTriRegion (S δ : ℝ) (hS : 0 < S)
    (hδ : 0 < δ) : (interior (outerTriRegion S δ)).Nonempty := by
  refine ⟨!₂[-S - δ, 0], interior_maximal (outerTriInterior_subset_region S δ)
    (isOpen_outerTriInterior S δ) ?_⟩
  have hpos : 0 < 12 * S ^ 2 + 4 * S * δ := by positivity
  simp only [outerTriInterior, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- If `p + t • u` lies outside the plane set `s` for every `t > 0`, then `p` is not an interior
point of `s`. -/
private theorem notMem_interior_of_step {s : Set plane} {p : plane} (u : plane)
    (h : ∀ t : ℝ, 0 < t → p + t • u ∉ s) : p ∉ interior s := fun hp => by
  have hc : Continuous fun t : ℝ => p + t • u := by fun_prop
  obtain ⟨t, ht, hmem⟩ := ((hc.tendsto 0).eventually_mem
    (by simpa using mem_interior_iff_mem_nhds.mp hp)).exists_gt
  exact h t ht hmem

/-- For `0 < S`, the interior of the closed outer triangle is the
strict-inequality set. -/
theorem interior_outerTriRegion_eq (S δ : ℝ) (hS : 0 < S) :
    interior (outerTriRegion S δ) = outerTriInterior S δ := by
  refine Set.Subset.antisymm (fun p hp => ?_)
    (interior_maximal (outerTriInterior_subset_region S δ) (isOpen_outerTriInterior S δ))
  obtain ⟨h1, h2, h3⟩ := interior_subset hp
  refine ⟨h1.lt_of_ne fun h => ?_, h2.lt_of_ne fun h => ?_, h3.lt_of_ne fun h => ?_⟩
  · refine notMem_interior_of_step !₂[0, -1] (fun t ht hq => ?_) hp
    have := hq.1
    simp at this
    linarith
  · refine notMem_interior_of_step !₂[1, 0] (fun t ht hq => ?_) hp
    have := hq.2.1
    simp at this
    nlinarith [mul_pos hS ht]
  · refine notMem_interior_of_step !₂[-1, 0] (fun t ht hq => ?_) hp
    have := hq.2.2
    simp at this
    nlinarith [mul_pos hS ht]

/-- Barycentric coordinates of `p` for the outer triangle, when `0 < S` and `0 < δ`: the three
weights sum to `1` and combine the vertices to `p`. Up to a positive factor, the weight of a vertex
is the slack of the inequality that is tight on the opposite side. -/
private theorem outerTri_barycentric (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) (p : plane) :
    (6 * S ^ 2 - 2 * S * δ - (6 * S * p 0 + (6 * S + δ) * p 1)) / (36 * S ^ 2 + 12 * S * δ) +
        (18 * S ^ 2 + 10 * S * δ - (-6 * S * p 0 + δ * p 1)) / (36 * S ^ 2 + 12 * S * δ) +
        (p 1 + 2 * S) / (6 * S) = 1 ∧
      ((6 * S ^ 2 - 2 * S * δ - (6 * S * p 0 + (6 * S + δ) * p 1)) /
          (36 * S ^ 2 + 12 * S * δ)) • triA S δ +
        ((18 * S ^ 2 + 10 * S * δ - (-6 * S * p 0 + δ * p 1)) /
          (36 * S ^ 2 + 12 * S * δ)) • triC S +
        ((p 1 + 2 * S) / (6 * S)) • triD S δ = p := by
  have hN : 36 * S ^ 2 + 12 * S * δ ≠ 0 := by positivity
  refine ⟨by field_simp; ring, ?_⟩
  ext i
  fin_cases i <;> simp [triA, triC, triD] <;> field_simp <;> ring

/-- Bottom side: for `0 < S` and `0 < δ`, the segment from `triA` to `triC` is the part of the
closed outer triangle where the first inequality is an equality. -/
private theorem seg_mem_AC_iff (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ)
    (p : plane) :
    p ∈ segment ℝ (triA S δ) (triC S) ↔
    p 1 = -2 * S ∧
    6 * S * p 0 + (6 * S + δ) * p 1 ≤ 6 * S ^ 2 - 2 * S * δ ∧
    -6 * S * p 0 + δ * p 1 ≤ 18 * S ^ 2 + 10 * S * δ := by
  have hN : 0 < 36 * S ^ 2 + 12 * S * δ := by positivity
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, triA_x, triA_y, triC_x, triC_y]
    exact ⟨by ring, by nlinarith [mul_nonneg ha hN.le], by nlinarith [mul_nonneg hb hN.le]⟩
  · rintro ⟨h1, h2, h3⟩
    have h := outerTri_barycentric S δ hS hδ p
    rw [show (p 1 + 2 * S) / (6 * S) = 0 by rw [h1]; ring, add_zero, zero_smul, add_zero] at h
    exact ⟨_, _, div_nonneg (by linarith) hN.le, div_nonneg (by linarith) hN.le, h⟩

/-- Right side: for `0 < S` and `0 < δ`, the segment from `triC` to `triD` is the part of the
closed outer triangle where the second inequality is an equality. -/
private theorem seg_mem_CD_iff (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ)
    (p : plane) :
    p ∈ segment ℝ (triC S) (triD S δ) ↔
    -2 * S ≤ p 1 ∧
    6 * S * p 0 + (6 * S + δ) * p 1 = 6 * S ^ 2 - 2 * S * δ ∧
    -6 * S * p 0 + δ * p 1 ≤ 18 * S ^ 2 + 10 * S * δ := by
  have hN : 0 < 36 * S ^ 2 + 12 * S * δ := by positivity
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, triC_x, triC_y, triD_x, triD_y]
    exact ⟨by nlinarith [mul_nonneg hb hS.le], by ring, by nlinarith [mul_nonneg ha hN.le]⟩
  · rintro ⟨h1, h2, h3⟩
    have h := outerTri_barycentric S δ hS hδ p
    rw [h2, sub_self, zero_div, zero_add, zero_smul, zero_add] at h
    exact ⟨_, _, div_nonneg (by linarith) hN.le, div_nonneg (by linarith) (by positivity), h⟩

/-- Left side: for `0 < S` and `0 < δ`, the segment from `triD` to `triA` is the part of the
closed outer triangle where the third inequality is an equality. -/
private theorem seg_mem_DA_iff (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ)
    (p : plane) :
    p ∈ segment ℝ (triD S δ) (triA S δ) ↔
    -2 * S ≤ p 1 ∧
    6 * S * p 0 + (6 * S + δ) * p 1 ≤ 6 * S ^ 2 - 2 * S * δ ∧
    -6 * S * p 0 + δ * p 1 = 18 * S ^ 2 + 10 * S * δ := by
  have hN : 0 < 36 * S ^ 2 + 12 * S * δ := by positivity
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, triD_x, triD_y, triA_x, triA_y]
    exact ⟨by nlinarith [mul_nonneg ha hS.le], by nlinarith [mul_nonneg hb hN.le], by ring⟩
  · rintro ⟨h1, h2, h3⟩
    have h := outerTri_barycentric S δ hS hδ p
    rw [h3, sub_self, zero_div, add_zero, zero_smul, add_zero, add_comm, add_comm (_ • _)] at h
    exact ⟨_, _, div_nonneg (by linarith) (by positivity), div_nonneg (by linarith) hN.le, h⟩

/-- For `0 < S` and `0 < δ`, the outer triangle satisfies
occurrence-based simplicity. -/
theorem simple_outerTri (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    PolySimple [triA S δ, triC S, triD S δ] := by
  have hN : 0 < 6 * S := by positivity
  have hcoord {p q : plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p ∈ ({q} : Set plane) := by
    ext i
    fin_cases i <;> assumption
  have hAC : segment ℝ (triA S δ) (triC S) ∩ segment ℝ (triC S) (triD S δ) = {triC S} := by
    refine Set.Subset.antisymm (fun p ⟨h, h'⟩ => ?_) (singleton_subset_iff.mpr
      ⟨right_mem_segment .., left_mem_segment ..⟩)
    have h1 := ((seg_mem_AC_iff S δ hS hδ p).mp h).1
    have h2 := ((seg_mem_CD_iff S δ hS hδ p).mp h').2.1
    rw [h1] at h2
    exact hcoord (by rw [triC_x]; exact mul_left_cancel₀ hN.ne' (by linarith)) (by rw [h1, triC_y])
  have hCD : segment ℝ (triC S) (triD S δ) ∩ segment ℝ (triD S δ) (triA S δ) = {triD S δ} := by
    refine Set.Subset.antisymm (fun p ⟨h, h'⟩ => ?_) (singleton_subset_iff.mpr
      ⟨right_mem_segment .., left_mem_segment ..⟩)
    have h2 := ((seg_mem_CD_iff S δ hS hδ p).mp h).2.1
    have h3 := ((seg_mem_DA_iff S δ hS hδ p).mp h').2.2
    have h1 : p 1 = 4 * S :=
      mul_left_cancel₀ (show 6 * S + 2 * δ ≠ 0 by positivity) (by linarith)
    rw [h1] at h2
    exact hcoord (by rw [triD_x]; exact mul_left_cancel₀ hN.ne' (by linarith)) (by rw [h1, triD_y])
  have hDA : segment ℝ (triD S δ) (triA S δ) ∩ segment ℝ (triA S δ) (triC S) = {triA S δ} := by
    refine Set.Subset.antisymm (fun p ⟨h, h'⟩ => ?_) (singleton_subset_iff.mpr
      ⟨right_mem_segment .., left_mem_segment ..⟩)
    have h3 := ((seg_mem_DA_iff S δ hS hδ p).mp h).2.2
    have h1 := ((seg_mem_AC_iff S δ hS hδ p).mp h').1
    rw [h1] at h3
    exact hcoord (by rw [triA_x]; exact mul_left_cancel₀ hN.ne' (by linarith)) (by rw [h1, triA_y])
  refine ⟨by simp, by simp [triA_ne_triC S δ hS hδ, triA_ne_triD S δ hδ, triC_ne_triD S δ hS],
    fun e he => ?_, fun i j hi hj hne => ?_⟩
  · simp only [cyclicEdges, cyclicEdgesAux, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    exacts [triA_ne_triC S δ hS hδ, triC_ne_triD S δ hS, (triA_ne_triD S δ hδ).symm]
  · have hi3 : i < 3 := hi
    have hj3 : j < 3 := hj
    have hadj : edgeAdjacent i j (cyclicEdges [triA S δ, triC S, triD S δ]).length := by
      change (i + 1) % 3 = j ∨ (j + 1) % 3 = i
      omega
    refine ⟨fun _ => ?_, fun h => absurd hadj h⟩
    interval_cases i <;> interval_cases j
    · exact absurd rfl hne
    · exact ⟨_, ⟨Or.inr rfl, Or.inl rfl⟩, hAC⟩
    · exact ⟨_, ⟨Or.inl rfl, Or.inr rfl⟩, (Set.inter_comm _ _).trans hDA⟩
    · exact ⟨_, ⟨Or.inl rfl, Or.inr rfl⟩, (Set.inter_comm _ _).trans hAC⟩
    · exact absurd rfl hne
    · exact ⟨_, ⟨Or.inr rfl, Or.inl rfl⟩, hCD⟩
    · exact ⟨_, ⟨Or.inr rfl, Or.inl rfl⟩, hDA⟩
    · exact ⟨_, ⟨Or.inl rfl, Or.inr rfl⟩, (Set.inter_comm _ _).trans hCD⟩
    · exact absurd rfl hne

/-- For `0 < S` and `0 < δ`, the frontier of the explicit outer
triangle is its boundary chain. -/
theorem frontier_outerTriRegion (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    frontier (outerTriRegion S δ) =
      boundarySet [triA S δ, triC S, triD S δ] := by
  rw [(isClosed_outerTriRegion S δ).frontier_eq, interior_outerTriRegion_eq S δ hS]
  ext p
  simp only [boundarySet, cyclicEdges, cyclicEdgesAux, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, seg_mem_AC_iff S δ hS hδ, seg_mem_CD_iff S δ hS hδ,
    seg_mem_DA_iff S δ hS hδ, outerTriRegion, outerTriInterior, mem_ofPred_eq, mem_sdiff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h⟩
    rcases h1.eq_or_lt with h1' | h1'
    · exact Or.inl ⟨h1'.symm, h2, h3⟩
    rcases h2.eq_or_lt with h2' | h2'
    · exact Or.inr (Or.inl ⟨h1, h2', h3⟩)
    exact Or.inr (Or.inr ⟨h1, h2, h3.eq_of_not_lt fun h3' => h ⟨h1', h2', h3'⟩⟩)
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨⟨h1.ge, h2, h3⟩, fun h => h.1.ne' h1⟩
    · exact ⟨⟨h1, h2.le, h3⟩, fun h => h.2.1.ne h2⟩
    · exact ⟨⟨h1, h2, h3.le⟩, fun h => h.2.2.ne h3⟩

/-- The outer triangle as a `Poly`: vertices
`[triA S δ, triC S, triD S δ]` and region `outerTriRegion S δ`, for
`0 < S` and `0 < δ`. -/
def outerTriPoly (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) : Poly :=
  { vertices := [triA S δ, triC S, triD S δ]
    region := outerTriRegion S δ
    boundary_eq := frontier_outerTriRegion S δ hS hδ
    closed_region := isClosed_outerTriRegion S δ
    bounded := isBounded_outerTriRegion S δ hS hδ
    interior_nonempty := interiorNonempty_outerTriRegion S δ hS hδ
    simple := simple_outerTri S δ hS hδ }

/-- The outer-triangle `Poly` has vertices
`[triA S δ, triC S, triD S δ]`. -/
theorem outerTriPoly_vertices (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    (outerTriPoly S δ hS hδ).vertices = [triA S δ, triC S, triD S δ] :=
  rfl

/-- The outer-triangle `Poly` has region `outerTriRegion S δ`. -/
theorem outerTriPoly_region (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) :
    (outerTriPoly S δ hS hδ).region = outerTriRegion S δ :=
  rfl

/-- For `0 < δ < S`, every point of the closed quarter box
`|p 0| ≤ S / 4 ∧ |p 1| ≤ S / 4` lies in the interior of the
outer-triangle region. -/
theorem mem_interior_outerTriPoly_of_quarterBox (S δ : ℝ) (hS : 0 < S)
    (hδ : 0 < δ) (hδS : δ < S) {p : plane}
    (hx : |p 0| ≤ S / 4) (hy : |p 1| ≤ S / 4) :
    p ∈ interior (outerTriPoly S δ hS hδ).region := by
  rw [outerTriPoly_region, interior_outerTriRegion_eq S δ hS]
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  refine ⟨by linarith, ?_, ?_⟩ <;>
    nlinarith [mul_pos hS hS, mul_pos hS hδ]

/-- If `α ^ 2 + β ^ 2` is positive and `α * v 0 + β * v 1 < c` at every vertex `v` of a polygon,
then `α * p 0 + β * p 1 < c` at every point `p` of its region. -/
private theorem linear_lt_of_vertices {P : Poly} {α β c : ℝ} (hαβ : 0 < α ^ 2 + β ^ 2)
    (h : ∀ v ∈ P.vertices, α * v 0 + β * v 1 < c) {p : plane} (hp : p ∈ P.region) :
    α * p 0 + β * p 1 < c := by
  -- The form is largest at a frontier point `q`, since steps along `(α, β)` increase it.
  obtain ⟨q, hq, hmax⟩ := (Metric.isCompact_of_isClosed_isBounded P.closed_region
    P.bounded).exists_isMaxOn ⟨p, hp⟩ (f := fun p : plane => α * p 0 + β * p 1) (by fun_prop)
  have hqf : q ∈ frontier P.region := (mem_frontier_iff_notMem_interior hq).mpr <|
    notMem_interior_of_step !₂[α, β] fun t ht hmem => by
      have := hmax hmem
      simp at this
      nlinarith [mul_pos ht hαβ]
  rw [P.boundary_eq] at hqf
  obtain ⟨e, he, a, b, ha, hb, hab, rfl⟩ := hqf
  obtain ⟨h₁, h₂⟩ := VerticalDecomposition.mem_cyclicEdges_endpoints P.vertices e he
  refine (hmax hp).trans_lt ?_
  have := mem_Iio.mp (convex_Iio c (mem_Iio.mpr (h _ h₁)) (mem_Iio.mpr (h _ h₂)) ha hb hab)
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at this ⊢
  linarith

/-- Every obstacle region lies in the open quarter box when all its
vertices do. -/
theorem region_subset_quarterBoxInterior {S : ℝ} {P : Poly}
    (hverts : ∀ v ∈ P.vertices, |v 0| < S / 4 ∧ |v 1| < S / 4) :
    P.region ⊆ {p : plane | |p 0| < S / 4 ∧ |p 1| < S / 4} := by
  intro p hp
  simp only [abs_lt] at hverts
  have h₁ := linear_lt_of_vertices (α := 1) (β := 0) (c := S / 4) (by norm_num)
    (fun v hv => by linarith [(hverts v hv).1.2]) hp
  have h₂ := linear_lt_of_vertices (α := -1) (β := 0) (c := S / 4) (by norm_num)
    (fun v hv => by linarith [(hverts v hv).1.1]) hp
  have h₃ := linear_lt_of_vertices (α := 0) (β := 1) (c := S / 4) (by norm_num)
    (fun v hv => by linarith [(hverts v hv).2.2]) hp
  have h₄ := linear_lt_of_vertices (α := 0) (β := -1) (c := S / 4) (by norm_num)
    (fun v hv => by linarith [(hverts v hv).2.1]) hp
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- For `0 < δ < S`, a polygon closure lies strictly inside the outer
triangle when all its vertices lie in the closed quarter box
`|v 0| ≤ S / 4 ∧ |v 1| ≤ S / 4`. -/
theorem closure_subset_interior_outerTriPoly {S δ : ℝ} (hS : 0 < S)
    (hδ : 0 < δ) (hδS : δ < S) {P : Poly}
    (hverts : ∀ v ∈ P.vertices, |v 0| ≤ S / 4 ∧ |v 1| ≤ S / 4) :
    closure P.region ⊆ interior (outerTriPoly S δ hS hδ).region := by
  rw [P.closed_region.closure_eq, outerTriPoly_region, interior_outerTriRegion_eq S δ hS]
  have hv : ∀ v ∈ P.vertices, v ∈ outerTriInterior S δ := fun v hv => by
    rw [← interior_outerTriRegion_eq S δ hS]
    exact mem_interior_outerTriPoly_of_quarterBox S δ hS hδ hδS (hverts v hv).1 (hverts v hv).2
  intro p hp
  have h := linear_lt_of_vertices (α := 0) (β := -1) (c := 2 * S) (by norm_num)
    (fun v hv' => by linarith [(hv v hv').1]) hp
  exact ⟨by linarith, linear_lt_of_vertices (by positivity) (fun v hv' => (hv v hv').2.1) hp,
    linear_lt_of_vertices (by positivity) (fun v hv' => (hv v hv').2.2) hp⟩

/-- DEFINITIONAL: obstacle x-coordinates are pairwise distinct. -/
def ObstaclesGP (obs : List Poly) : Prop :=
  generalPositionOf (obs.map Poly.vertices).flatten

/-- DEFINITIONAL: obstacle closures are pairwise disjoint. -/
def ObstaclesDisjoint (obs : List Poly) : Prop :=
  obs.Pairwise (fun h₁ h₂ : Poly =>
    Disjoint (closure h₁.region) (closure h₂.region))

/-- DEFINITIONAL: the whole-plane free space outside all obstacles. -/
def planeFree (obs : List Poly) : Set plane := (holeUnion obs)ᶜ

/-- Some real number exceeds the absolute values of both coordinates of every point in the list. -/
private theorem exists_forall_abs_lt (l : List plane) :
    ∃ R : ℝ, ∀ v ∈ l, |v 0| < R ∧ |v 1| < R := by
  obtain ⟨R, hR⟩ := (List.finite_toSet l).isBounded.subset_ball 0
  have h (v : plane) (hv : v ∈ l) (i : Fin 2) : |v i| < R :=
    (PiLp.norm_apply_le v i).trans_lt (mem_ball_zero_iff.mp (hR hv))
  exact ⟨R, fun v hv => ⟨h v hv 0, h v hv 1⟩⟩

/-- The bounded workspace whose holes are the obstacles with
pairwise-disjoint closures (`hdis`), inside the outer triangle at
scale `4 * R + 4` with x-offset `δ`, where `0 < δ < 4 * R + 4` and
every obstacle vertex coordinate has absolute value at most `R + 1`.
Query enclosure is established separately by
`exists_boundedWorkspace`. -/
def boundedWorkspace {obs : List Poly} (hdis : ObstaclesDisjoint obs)
    {R δ : ℝ} (hS : 0 < 4 * R + 4) (hδ : 0 < δ) (hδS : δ < 4 * R + 4)
    (hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| ≤ R + 1 ∧ |v 1| ≤ R + 1) : Workspace :=
  { outer := outerTriPoly (4 * R + 4) δ hS hδ
    holes := obs
    hole_inside := by
      intro P hPmem
      have h4 : (4 * R + 4) / 4 = R + 1 := by ring
      have hv := hverts P hPmem
      refine closure_subset_interior_outerTriPoly hS hδ hδS ?_
      intro v hvmem
      obtain ⟨h0, h1⟩ := hv v hvmem
      rw [h4]
      exact ⟨h0, h1⟩
    holes_disjoint := hdis }

theorem boundedWorkspace_outer {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) {R δ : ℝ} (hS : 0 < 4 * R + 4)
    (hδ : 0 < δ) (hδS : δ < 4 * R + 4)
    (hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| ≤ R + 1 ∧ |v 1| ≤ R + 1) :
    (boundedWorkspace hdis hS hδ hδS hverts).outer =
      outerTriPoly (4 * R + 4) δ hS hδ :=
  rfl

theorem boundedWorkspace_holes {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) {R δ : ℝ} (hS : 0 < 4 * R + 4)
    (hδ : 0 < δ) (hδS : δ < 4 * R + 4)
    (hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| ≤ R + 1 ∧ |v 1| ≤ R + 1) :
    (boundedWorkspace hdis hS hδ hδS hverts).holes = obs :=
  rfl

theorem boundedWorkspace_vertexCount {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) {R δ : ℝ} (hS : 0 < 4 * R + 4)
    (hδ : 0 < δ) (hδS : δ < 4 * R + 4)
    (hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| ≤ R + 1 ∧ |v 1| ≤ R + 1) :
    (boundedWorkspace hdis hS hδ hδS hverts).vertexCount =
      3 + ((obs.map Poly.vertices).map List.length).sum := by
  simp [Workspace.vertexCount_eq, boundedWorkspace_outer,
    boundedWorkspace_holes, outerTriPoly_vertices]

/-- For nonnegative `c`, clamp a real into `[-c, c]`.
For negative `c` the value is the constant `-c`. -/
private def clamp01 (c x : ℝ) : ℝ := max (-c) (min c x)

private theorem continuous_clamp01 (c : ℝ) : Continuous (clamp01 c) := by
  unfold clamp01
  fun_prop

private theorem clamp01_of_abs_le {c x : ℝ} (h : |x| ≤ c) :
    clamp01 c x = x := by
  rw [clamp01, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

private theorem abs_clamp01_le {c x : ℝ} (hc : 0 ≤ c) :
    |clamp01 c x| ≤ c := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- For nonnegative `c`, clamp a point into the square `[-c, c]²`.
For negative `c` both coordinates become `-c`. -/
private def clampPlane (c : ℝ) (p : plane) : plane :=
  !₂[clamp01 c (p 0), clamp01 c (p 1)]

private theorem continuous_clampPlane (c : ℝ) :
    Continuous (clampPlane c) := by
  have h := continuous_clamp01 c
  unfold clampPlane
  fun_prop

private theorem clampPlane_coord (c : ℝ) (p : plane) (i : Fin 2) :
    clampPlane c p i = clamp01 c (p i) := by
  unfold clampPlane
  fin_cases i <;> simp

private theorem clampPlane_eq_self {c : ℝ} {p : plane}
    (h0 : |p 0| ≤ c) (h1 : |p 1| ≤ c) : clampPlane c p = p := by
  ext i
  fin_cases i <;> exact (clampPlane_coord ..).trans (clamp01_of_abs_le ‹_›)

/-- Clamping into a square strictly containing the obstacles sends
whole-plane free paths to bounded free paths. -/
private theorem clamp_mem_planeFree {obs : List Poly} {R : ℝ}
    (hverts : ∀ P ∈ obs, ∀ v ∈ P.vertices,
      |v 0| < R + 1 ∧ |v 1| < R + 1)
    {p : plane} (hp : p ∈ planeFree obs) :
    clampPlane (R + 1) p ∈ planeFree obs := by
  have hreal {c x : ℝ} (h : |clamp01 c x| < c) : |x| ≤ c := by
    simp only [clamp01, abs_lt, lt_max_iff, lt_min_iff, max_lt_iff, min_lt_iff,
      lt_self_iff_false, false_or] at h
    exact abs_le.mpr ⟨h.1.2.le, h.2.2.le⟩
  induction obs with
  | nil => simp [planeFree, holeUnion_nil]
  | cons P obs ih =>
    rw [List.forall_mem_cons] at hverts
    simp only [planeFree, mem_compl_iff, holeUnion_cons, mem_union, not_or] at hp ⊢
    refine ⟨fun h => hp.1 ?_, ih hverts.2 hp.2⟩
    have h4 : (4 * R + 4) / 4 = R + 1 := by ring
    have hsub := region_subset_quarterBoxInterior (S := 4 * R + 4) (P := P)
      (fun v hv => by rw [h4]; exact hverts.1 v hv)
    obtain ⟨hx, hy⟩ := hsub h
    rw [h4, clampPlane_coord] at hx hy
    rwa [clampPlane_eq_self (hreal hx) (hreal hy)] at h

/-- Common enclosing-workspace construction for a query pair: some
radius and bounded workspace with the obstacles as holes, in general
position with three extra vertices, such that clamping at the radius
fixes both queries, sends whole-plane free points into the workspace
free space, and the workspace free space lies in the whole-plane free
space. -/
private theorem exists_enclosing_workspace {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) (hGP : ObstaclesGP obs)
    {qI qG : plane} :
    ∃ (R₀ : ℝ) (W : Workspace), W.holes = obs ∧ W.GeneralPosition ∧
      W.vertexCount = 3 + ((obs.map Poly.vertices).map List.length).sum ∧
      clampPlane (R₀ + 1) qI = qI ∧ clampPlane (R₀ + 1) qG = qG ∧
      (∀ p ∈ planeFree obs, clampPlane (R₀ + 1) p ∈ W.freeSpace) ∧
      W.freeSpace ⊆ planeFree obs := by
  obtain ⟨R₀, hR₀⟩ := exists_forall_abs_lt (qI :: qG :: (obs.map Poly.vertices).flatten)
  rw [List.forall_mem_cons, List.forall_mem_cons] at hR₀
  obtain ⟨hqI, hqG, hobs⟩ := hR₀
  have hlt : ∀ P ∈ obs, ∀ v ∈ P.vertices, |v 0| < R₀ + 1 ∧ |v 1| < R₀ + 1 := fun P hP v hv =>
    (hobs v (List.mem_flatten_of_mem (List.mem_map_of_mem hP) hv)).imp
      (·.trans (lt_add_one R₀)) (·.trans (lt_add_one R₀))
  have hle : ∀ P ∈ obs, ∀ v ∈ P.vertices, |v 0| ≤ R₀ + 1 ∧ |v 1| ≤ R₀ + 1 := fun P hP v hv =>
    (hlt P hP v hv).imp le_of_lt le_of_lt
  have hR : 0 < R₀ := (abs_nonneg _).trans_lt hqI.1
  have hS : 0 < 4 * R₀ + 4 := by linarith
  have hδS : 1 < 4 * R₀ + 4 := by linarith
  refine ⟨R₀, boundedWorkspace hdis hS one_pos hδS hle, rfl, ?_,
    boundedWorkspace_vertexCount hdis hS one_pos hδS hle,
    clampPlane_eq_self (by linarith) (by linarith), clampPlane_eq_self (by linarith) (by linarith),
    fun p hp => ⟨?_, clamp_mem_planeFree hlt hp⟩, fun _ hx => hx.2⟩
  · -- The triangle's x-coordinates differ from each other and lie outside `(-R₀, R₀)`.
    change (List.map _ ([triA (4 * R₀ + 4) 1, triC (4 * R₀ + 4), triD (4 * R₀ + 4) 1] ++
      (obs.map Poly.vertices).flatten)).Pairwise _
    rw [List.map_append, List.pairwise_append]
    refine ⟨?_, hGP, ?_⟩
    · simp only [List.map_cons, List.map_nil, triA_x, triC_x, triD_x, List.pairwise_cons,
        List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil,
        and_true]
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · simp only [List.map_cons, List.map_nil, triA_x, triC_x, triD_x, List.forall_mem_cons,
        List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_map]
      refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩ <;>
        have := abs_lt.mp (hobs w hw).1 <;> linarith
  · refine mem_interior_outerTriPoly_of_quarterBox _ _ hS one_pos hδS ?_ ?_ <;>
      rw [clampPlane_coord, show (4 * R₀ + 4) / 4 = R₀ + 1 by ring] <;>
      exact abs_clamp01_le (by linarith)

/-- For pairwise-disjoint obstacle closures whose vertex
x-coordinates are all distinct, and any two whole-plane free query
points, there is an enclosing bounded workspace in general position
whose holes are the obstacles, with three extra vertices of overhead,
and both queries lie in its free space. -/
theorem exists_boundedWorkspace {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) (hGP : ObstaclesGP obs)
    {qI qG : plane} (hqI : qI ∈ planeFree obs)
    (hqG : qG ∈ planeFree obs) :
    ∃ W : Workspace, W.holes = obs ∧ W.GeneralPosition ∧
      W.vertexCount = 3 + ((obs.map Poly.vertices).map List.length).sum ∧
      qI ∈ W.freeSpace ∧ qG ∈ W.freeSpace := by
  obtain ⟨R₀, W, hWh, hGPW, hcount, hqIfix, hqGfix, hclamp, -⟩ :=
    exists_enclosing_workspace hdis hGP (qI := qI) (qG := qG)
  exact ⟨W, hWh, hGPW, hcount, hqIfix ▸ hclamp qI hqI, hqGfix ▸ hclamp qG hqG⟩

/-- For pairwise-disjoint obstacle closures whose vertex
x-coordinates are all distinct, whole-plane connectivity reduces to
bounded-workspace connectivity: for every pair of query points, free
or not, some enclosing workspace in general position whose holes are
the obstacles, with three extra vertices, has the same
path-connectedness answer. -/
theorem exists_boundedWorkspace_joinedIn {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) (hGP : ObstaclesGP obs)
    {qI qG : plane} :
    ∃ W : Workspace, W.holes = obs ∧ W.GeneralPosition ∧
      W.vertexCount = 3 + ((obs.map Poly.vertices).map List.length).sum ∧
      (JoinedIn (planeFree obs) qI qG ↔ JoinedIn W.freeSpace qI qG) := by
  obtain ⟨R₀, W, hWh, hGPW, hcount, hqIfix, hqGfix, hclamp, hsub⟩ :=
    exists_enclosing_workspace hdis hGP (qI := qI) (qG := qG)
  refine ⟨W, hWh, hGPW, hcount, fun ⟨γ, hγ⟩ => ?_, fun hJ => hJ.mono hsub⟩
  rw [← hqIfix, ← hqGfix]
  exact ⟨γ.map (continuous_clampPlane _), fun t => hclamp _ (hγ t)⟩

/-- For pairwise-disjoint obstacle closures whose vertex
x-coordinates are all distinct, and any two query points, whole-plane
connectivity is decided by reachability between cells of the vertical
decomposition of an enclosing bounded workspace whose holes are the
obstacles, with cell and wall count at most
`8 * (3 + total obstacle vertex count)`. -/
theorem exists_workspace_reachable_iff {obs : List Poly}
    (hdis : ObstaclesDisjoint obs) (hGP : ObstaclesGP obs)
    {qI qG : plane} :
    ∃ (W : Workspace) (hGPW : W.GeneralPosition),
      W.holes = obs ∧
      (VerticalDecomposition.verticalTrapDecomp W hGPW).m +
        (VerticalDecomposition.verticalTrapDecomp W hGPW).k ≤
        8 * (3 + ((obs.map Poly.vertices).map List.length).sum) ∧
      (JoinedIn (planeFree obs) qI qG ↔
        ∃ cI cG : (VerticalDecomposition.verticalTrapDecomp W hGPW).Cell,
          qI ∈ (VerticalDecomposition.verticalTrapDecomp W hGPW).carrier
            cI ∧
          qG ∈ (VerticalDecomposition.verticalTrapDecomp W hGPW).carrier
            cG ∧
          (VerticalDecomposition.verticalTrapDecomp
            W hGPW).incidenceGraph.Reachable cI cG) := by
  obtain ⟨W, hWh, hGPW, hcount, hiff⟩ := exists_boundedWorkspace_joinedIn hdis hGP
  refine ⟨W, hGPW, hWh, hcount ▸ VerticalDecomposition.verticalTrapDecomp_card_le hGPW,
    fun hJ => ?_, ?_⟩
  · have hJW := hiff.mp hJ
    obtain ⟨cI, hcI, -⟩ := (VerticalDecomposition.verticalTrapDecomp W hGPW).existsUnique_cell qI
      hJW.source_mem
    obtain ⟨cG, hcG, -⟩ := (VerticalDecomposition.verticalTrapDecomp W hGPW).existsUnique_cell qG
      hJW.target_mem
    exact ⟨cI, cG, hcI, hcG, ((VerticalDecomposition.verticalTrapDecomp W
      hGPW).reachable_iff_joinedIn W.isOpen_freeSpace hcI hcG).mpr hJW⟩
  · rintro ⟨cI, cG, hcI, hcG, hreach⟩
    exact hiff.mpr (((VerticalDecomposition.verticalTrapDecomp W hGPW).reachable_iff_joinedIn
      W.isOpen_freeSpace hcI hcG).mp hreach)
end Cslib.Planning.MotionPlanning.PolygonalWorkspace
