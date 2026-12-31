/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.Pseudotriangulation
import CSLibExt.Algorithms.Lean.Geometry.TriangleEdgeFunctions
import CSLibExt.Algorithms.Lean.Geometry.MinimumWeightTriangulation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable section

open Cslib.Algorithms.Lean.Geometry Cslib.Algorithms.Lean.Geometry.Pseudotriangulation
open MathlibExt.Geometry.SegmentVisibilityShared MathlibExt.Geometry.MonotonePolygons
open Set
open scoped Real

namespace CSLibExtTest.Geometry.Pseudotriangulation

local notation "Pt" => ℝ × ℝ

/-- The positively oriented unit triangle. -/
private def tri : Fin 3 → Pt := ![(0, 0), (1, 0), (0, 1)]

/-- A triangle as a pseudotriangle. The test lemma `isSimplePolygon_rightTriangle` is
private, so the shared-endpoint equalities use Mathlib's public
`segment_inter_eq_endpoint_of_linearIndependent_sub` directly. -/
private def triangle : Face where
  n := 3
  v := tri
  simple := by
    refine ⟨le_rfl, fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> norm_num [tri, finRotate_apply]
    · fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;>
        norm_num [tri, finRotate_apply, edge]
      all_goals
        first | rw [segment_symm ℝ _ _, segment_inter_eq_endpoint_of_linearIndependent_sub]
              | rw [Set.inter_comm, segment_symm ℝ _ _,
                  segment_inter_eq_endpoint_of_linearIndependent_sub]
        norm_num [linearIndependent_fin2, Prod.ext_iff]
  ccw := by norm_num [signedArea2, Fin.sum_univ_three, tri, finRotate_apply, cross_apply]
  nonflat i := by
    fin_cases i <;> norm_num [turn, tri, finRotate_apply, finRotate_symm_apply, cross_apply]
  corners := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    norm_num [Finset.filter_insert, Finset.filter_singleton, turn, tri, finRotate_apply,
      finRotate_symm_apply, cross_apply]

/-- The three sites of the unit triangle. -/
private def sites : Finset Pt := {(0, 0), (1, 0), (0, 1)}

private theorem triangle_cell : triangle.cell = convexHull ℝ (sites : Set Pt) := by
  have hk := sites.finite_toSet.isCompact_convexHull ℝ
  apply triangle.cell_eq_of_frontier (convex_convexHull ℝ _) hk
  ext ⟨x, y⟩
  have hs := triangle_mem_iff_edge_signs (0, 0) (1, 0) (0, 1) (x, y) (by norm_num [cross])
  rw [hk.isClosed.frontier_eq, Set.mem_sdiff]
  change (x, y) ∈ (⋃ i, edge tri i) ↔ _
  simp only [sites, Finset.coe_insert, Finset.coe_singleton, hs.1, hs.2, Set.mem_iUnion]
  norm_num [cross_apply]
  constructor
  · rintro ⟨i, hi⟩
    rw [edge, segment_eq_image] at hi
    obtain ⟨t, ⟨ht, ht'⟩, he⟩ := hi
    fin_cases i <;> norm_num [tri, finRotate_apply, Prod.ext_iff] at he <;> grind
  · intro h
    by_cases hy : y = 0
    · refine ⟨0, ?_⟩
      rw [edge, segment_eq_image]
      exact ⟨x, ⟨by linarith, by linarith⟩, by norm_num [tri, finRotate_apply, hy]⟩
    by_cases hx : x = 0
    · refine ⟨2, ?_⟩
      rw [edge, segment_symm, segment_eq_image]
      exact ⟨y, ⟨by linarith, by linarith⟩, by norm_num [tri, finRotate_apply, hx]⟩
    refine ⟨1, ?_⟩
    rw [edge, segment_eq_image]
    refine ⟨y, ⟨by linarith, by linarith⟩, ?_⟩
    norm_num [tri, finRotate_apply, Prod.ext_iff]
    grind

private theorem sites_general :
    (sites : Set Pt).Triplewise fun x y z => ¬Collinear ℝ {x, y, z} := by
  intro x hx y hy z hz hxy hyz hxz
  have he : ({x, y, z} : Set Pt) = (sites : Set Pt) := by
    ext p
    simp only [sites, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz ⊢
    grind
  rw [he]
  exact MinimumWeightTriangulation.not_collinear (t := ((0, 0), (1, 0), (0, 1)))
    (by norm_num [planarTurn, Matrix.det_fin_two_of])

/-- The one-face pseudotriangulation of the three sites. -/
private def single : Subdivision sites where
  size := by norm_num [sites]
  general := sites_general
  faces := {triangle}
  vertices := by
    intro f hf
    obtain rfl := Finset.mem_singleton.mp hf
    rintro _ ⟨i, rfl⟩
    change tri i ∈ sites
    fin_cases i <;> simp only [sites, Finset.mem_insert, Finset.mem_singleton] <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  disjoint := by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
  cover := by simp [triangle_cell]
  incidence := by
    intro f hf x hx
    obtain rfl := Finset.mem_singleton.mp hf
    have hm := hx.1
    simp only [sites, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(1 : Fin 3), rfl⟩
    · exact ⟨(2 : Fin 3), rfl⟩

example : single.IsTriangulation := by
  intro f hf
  obtain rfl := Finset.mem_singleton.mp (show f ∈ ({triangle} : Finset Face) from hf)
  rfl

example : HasReflexGap (0, 0) (single.neighbours (0, 0)) := by
  classical
  apply (single.pointedAt_iff (by simp [sites])).mp
  apply single.pointedAt_hullVertex
  rw [planarHullVertices, Finset.mem_filter]
  refine ⟨by simp [sites], ?_⟩
  simp only [sites, Finset.erase_insert (by norm_num : ((0, 0) : Pt) ∉
    ({(1, 0), (0, 1)} : Finset Pt)), Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
    segment_eq_image, Set.mem_image]
  rintro ⟨t, _, he⟩
  norm_num [Prod.ext_iff] at he
  linarith

-- Each site of the triangle has a reflex gap on the exterior side.
example : single.Pointed := by
  have hp (x : Pt) (hx : x ∈ sites) : ∃ d : Pt, ∀ y ∈ sites, x ≠ y → 0 < cross d (y - x) := by
    simp only [sites, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨(1, -1), by norm_num [sites, cross]⟩
    · exact ⟨(0, 1), by norm_num [sites, cross]⟩
    · exact ⟨(-1, 0), by norm_num [sites, cross]⟩
  intro x hx
  obtain ⟨d, hd⟩ := hp x hx
  exact ⟨d, fun y hy => hd y (single.endpoints hy).2.1 (single.endpoints hy).2.2⟩

/-- A concave quadrilateral below the triangle. Its first edge is the reverse of
the triangle's first edge. -/
private def dart : Fin 4 → Pt := ![(1, 0), (0, 0), (1, -1), (3, -4)]

private theorem dart_simple : IsSimplePolygon dart := by
  refine ⟨by decide, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> norm_num [dart, finRotate_apply]
  · fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;>
      norm_num [dart, finRotate_apply, edge, Set.eq_singleton_iff_unique_mem,
        left_mem_segment, right_mem_segment, Set.disjoint_left]
    all_goals
      simp only [segment_eq_image, Set.mem_image, Set.mem_Icc]
      rintro x y ⟨a, ⟨ha₀, ha₁⟩, ha⟩ ⟨b, ⟨hb₀, hb₁⟩, hb⟩
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at ha hb
      first | constructor <;> linarith | linarith

/-- A four-sided pseudotriangle with a reflex turn at the third site. -/
private def concave : Face where
  n := 4
  v := dart
  simple := dart_simple
  ccw := by norm_num [signedArea2, Fin.sum_univ_four, dart, finRotate_apply, cross_apply]
  nonflat i := by
    fin_cases i <;> norm_num [turn, dart, finRotate_apply, finRotate_symm_apply, cross_apply]
  corners := by
    rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    norm_num [Finset.filter_insert, Finset.filter_singleton, turn, dart, finRotate_apply,
      finRotate_symm_apply, cross_apply]

example : (2 : Fin 4) ∉ concave.cornerIndices := by
  apply mt (concave.angles (2 : Fin 4)).2.2.mp
  change ¬0 < turn dart 2
  norm_num [turn, dart, finRotate_apply, finRotate_symm_apply, cross_apply]

example : triangle.side (0 : Fin 3) = concave.side (0 : Fin 4) :=
  Sym2.eq_swap (a := ((0, 0) : Pt)) (b := (1, 0))

example : (concave.reindex (finRotate concave.n) (fun _ => rfl)).cell = concave.cell :=
  (concave.reindex_geometry _ (fun _ => rfl)).2.2.2

-- Reversing the concave face changes the orientation as well as the reflex turn.
example : signedArea2 (dart ∘ Fin.revPerm) = -signedArea2 dart ∧
    turn (dart ∘ Fin.revPerm) 1 = -turn dart 2 := by
  obtain ⟨ha, ht⟩ := reverse_orientation dart Fin.revPerm (by decide)
  exact ⟨ha, ht 1⟩

-- Exactly a half-turn on either side of the vertex is not enough.
example : ¬HasReflexGap (0, 0) {(1, 0), (-1, 0)} := by
  rw [← inOpenHalfPlane_iff_reflexGap (by simp) (by
    exact ⟨(1, 0), by simp, (-1, 0), by simp, by norm_num⟩) (by norm_num)]
  rintro ⟨d, hd⟩
  have h₁ := hd (1, 0) (by simp)
  have h₂ := hd (-1, 0) (by simp)
  norm_num [cross] at h₁ h₂
  linarith

end CSLibExtTest.Geometry.Pseudotriangulation
