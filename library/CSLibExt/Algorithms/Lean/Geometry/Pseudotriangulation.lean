/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.MonotonePolygonDefinitions
public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import MathlibExt.Topology.Inside
public import MathlibExt.Data.Set.Triplewise
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pseudotriangulations of a planar point set

A pseudotriangle is represented by its counterclockwise vertex cycle. Its filled region
includes the bounded components of the complement of the boundary. A subdivision records
coverage of the hull, disjoint interiors and incidence with the sample points.

Pointedness uses one strict half-plane through the vertex. The equivalent circular gap
criterion includes the sector outside the hull. No maximality or graph count is required.

The definitions are given here. For comparison: G. Rote, F. Santos and I. Streinu,
*Pseudo-triangulations: a survey*, Contemporary Mathematics 453 (2008), §2.1
(not read; unverified).
-/

@[expose] public noncomputable section

namespace Cslib.Algorithms.Lean.Geometry.Pseudotriangulation

open Set MathlibExt.Geometry.SegmentVisibilityShared MathlibExt.Geometry.MonotonePolygons
open scoped Real ComplexConjugate

local notation "Pt" => ℝ × ℝ

/-! ## Incident directions -/

/-- All directions from `x` to points of `N` lie strictly on the left of one oriented
line through `x`. -/
def InOpenHalfPlane (x : Pt) (N : Set Pt) : Prop :=
  ∃ d : Pt, ∀ y ∈ N, 0 < cross d (y - x)

/-- Argument of the ray from `x` to `y`, after multiplying by `u` to choose a cut in the
circular order. Only nonzero multipliers and `y ≠ x` are used. -/
def bearing (u : ℂ) (x y : Pt) : ℝ :=
  (u * Complex.equivRealProdCLM.symm (y - x)).arg

/-- Two distinct incident edges bound an empty counterclockwise arc longer than `π`.
With the branch cut in that arc, its start `b` has the largest argument and its end `a`
has the smallest. The angle wraps past the cut, so it is `2π` minus their difference. -/
def HasReflexGap (x : Pt) (N : Set Pt) : Prop :=
  ∃ u : ℂ, u ≠ 0 ∧ ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧
    (∀ y ∈ N, bearing u x a ≤ bearing u x y ∧ bearing u x y ≤ bearing u x b) ∧
    π < 2 * π - (bearing u x b - bearing u x a)

/-- **Strict half-plane criterion.** For a finite set of at least two neighbours not
including `x`, the incident directions lie in an open half-plane through `x` exactly when
some two consecutive edges in their circular order enclose an empty sector larger than `π`. -/
theorem inOpenHalfPlane_iff_reflexGap {x : Pt} {N : Set Pt} (hfin : N.Finite)
    (htwo : N.Nontrivial) (hx : x ∉ N) : InOpenHalfPlane x N ↔ HasReflexGap x N := by
  constructor
  · rintro ⟨d, hd⟩
    let u : ℂ := ⟨d.1, -d.2⟩
    have him (y : Pt) (hy : y ∈ N) : 0 < (u * Complex.equivRealProdCLM.symm (y - x)).im := by
      simp only [Complex.mul_im, Complex.equivRealProdCLM_symm_apply_im,
        Complex.equivRealProdCLM_symm_apply_re, u]
      have := hd y hy
      unfold cross at this
      linarith
    obtain ⟨a, ha, hmin⟩ := Set.exists_min_image N (bearing u x) hfin htwo.nonempty
    obtain ⟨b, hb, hmax⟩ := Set.exists_max_image N (bearing u x) hfin htwo.nonempty
    have hu : u ≠ 0 := by
      intro e
      simpa [e] using him a ha
    have pos : 0 < bearing u x a :=
      lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (him a ha).le) fun e =>
        (him a ha).ne (Complex.arg_eq_zero_iff.mp e.symm).2.symm
    have hi : bearing u x b < π := Complex.arg_lt_pi_iff.mpr (Or.inr (him b hb).ne')
    refine ⟨u, hu, a, ha, ?_⟩
    by_cases hab : a = b
    · subst b
      obtain ⟨c, hc, hca⟩ := htwo.exists_ne a
      refine ⟨c, hc, hca.symm, fun y hy => ⟨hmin y hy, (hmax y hy).trans (hmin c hc)⟩, ?_⟩
      linarith [hmax c hc]
    · exact ⟨b, hb, hab, fun y hy => ⟨hmin y hy, hmax y hy⟩, by linarith⟩
  · rintro ⟨u, hu, a, _, b, _, _, hbounds, hgap⟩
    let m := (bearing u x a + bearing u x b) / 2
    let r : ℂ := ⟨Real.sin m, Real.cos m⟩
    refine ⟨((r * u).re, -(r * u).im), ?_⟩
    intro y hy
    let z := u * Complex.equivRealProdCLM.symm (y - x)
    have hz : z ≠ 0 := mul_ne_zero hu <| (map_ne_zero_iff _
      Complex.equivRealProdCLM.symm.injective).mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hy hx))
    have hcos : 0 < Real.cos (z.arg - m) := by
      apply Real.cos_pos_of_mem_Ioo
      change bearing u x y - m ∈ Ioo _ _
      obtain ⟨h₁, h₂⟩ := hbounds y hy
      dsimp [m]
      constructor <;> linarith
    have hp := mul_pos (norm_pos_iff.mpr hz) hcos
    rw [Real.cos_sub, mul_add, ← mul_assoc, ← mul_assoc, Complex.norm_mul_cos_arg,
      Complex.norm_mul_sin_arg] at hp
    have hm : 0 < (r * z).im := by
      simp only [Complex.mul_im, r]
      linarith
    unfold z at hm
    rw [← mul_assoc, Complex.mul_im, Complex.equivRealProdCLM_symm_apply_im,
      Complex.equivRealProdCLM_symm_apply_re] at hm
    simp only [cross_apply, mul_neg, sub_neg_eq_add]
    linarith

/-! ## Counterclockwise faces -/

variable {n : ℕ}

/-- The determinant of the incoming and outgoing edge vectors at vertex `i`. -/
def turn (v : Fin n → Pt) (i : Fin n) : ℝ :=
  cross (v i - v ((finRotate n).symm i)) (v (finRotate n i) - v i)

/-- Interior angle in radians for a counterclockwise cycle: `π` minus the signed angle
from the incoming edge vector to the outgoing one. -/
def interiorAngle (v : Fin n → Pt) (i : Fin n) : ℝ :=
  π - (conj (Complex.equivRealProdCLM.symm (v i - v ((finRotate n).symm i))) *
    Complex.equivRealProdCLM.symm (v (finRotate n i) - v i)).arg

/-- A pseudotriangle represented by a simple counterclockwise cycle with no straight
angles and exactly three strictly convex turns. Its filled region is `Face.cell`. -/
structure Face where
  /-- Number of vertices. -/
  n : ℕ
  /-- Cyclic vertex sequence. -/
  v : Fin n → Pt
  /-- Nondegenerate edges meeting only at consecutive endpoints. -/
  simple : IsSimplePolygon v
  /-- Counterclockwise orientation. -/
  ccw : 0 < signedArea2 v
  /-- No vertex has a flat turn. -/
  nonflat : ∀ i, turn v i ≠ 0
  /-- Exactly three turns are strictly convex. -/
  corners : (Finset.univ.filter fun i => 0 < turn v i).card = 3

namespace Face

variable (f : Face)

/-- The union of the closed sides of the cycle. -/
def boundary : Set Pt := ⋃ i, edge f.v i

/-- The filled pseudotriangle, including its boundary. `Set.inside` takes the bounded
connected components of the complement of that boundary. -/
def cell : Set Pt := f.boundary ∪ f.boundary.inside

/-- The unoriented side starting at the given index. -/
def side (i : Fin f.n) : Sym2 Pt := s(f.v i, f.v (finRotate f.n i))

/-- The set of unordered sides of the face. -/
def sides : Set (Sym2 Pt) := range f.side

/-- The corners are the vertices whose interior angles are strictly less than `π`. -/
def cornerIndices : Finset (Fin f.n) := Finset.univ.filter fun i => interiorAngle f.v i < π

/-- In a pseudotriangle each interior angle is strictly between zero and `2π`, none is
`π`, and an index is a corner exactly when the local determinant is positive. -/
theorem angles (i : Fin f.n) :
    interiorAngle f.v i ∈ Ioo 0 (2 * π) ∧ interiorAngle f.v i ≠ π ∧
    (i ∈ f.cornerIndices ↔ 0 < turn f.v i) := by
  let z := conj (Complex.equivRealProdCLM.symm (f.v i - f.v ((finRotate f.n).symm i))) *
    Complex.equivRealProdCLM.symm (f.v (finRotate f.n i) - f.v i)
  have him : z.im = turn f.v i := by
    simp only [z, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.equivRealProdCLM_symm_apply_im, Complex.equivRealProdCLM_symm_apply_re,
      turn, cross_apply]
    ring
  have hn : z.im ≠ 0 := him.symm ▸ f.nonflat i
  have hz : z.arg ≠ 0 := fun e => hn (Complex.arg_eq_zero_iff.mp e).2
  have hu := Complex.arg_lt_pi_iff.mpr (Or.inr hn)
  have hl := Complex.neg_pi_lt_arg z
  simp only [cornerIndices, Finset.mem_filter, Finset.mem_univ, true_and, ← him]
  change π - z.arg ∈ Ioo 0 (2 * π) ∧ π - z.arg ≠ π ∧ (π - z.arg < π ↔ 0 < z.im)
  refine ⟨⟨by linarith, by linarith⟩, by exact fun e => hz (by linarith), ?_⟩
  rw [sub_lt_self_iff]
  exact ⟨fun hp => lt_of_le_of_ne (Complex.arg_nonneg_iff.mp hp.le) hn.symm,
    fun hp => lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hp.le) hz.symm⟩

/-- A pseudotriangle has exactly three interior angles strictly smaller than `π`. -/
theorem card_cornerIndices : f.cornerIndices.card = 3 := by
  have he : f.cornerIndices = Finset.univ.filter fun i => 0 < turn f.v i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (f.angles i).2.2]
  rw [he, f.corners]

/-- All noncorner vertices satisfy the signed-area reflex test `IsReflexVertex`, and
no corner does. -/
theorem reflex_iff (i : Fin f.n) : IsReflexVertex f.v i ↔ i ∉ f.cornerIndices := by
  change signedArea2 f.v * turn f.v i < 0 ↔ _
  rw [(f.angles i).2.2, not_lt]
  exact ⟨fun h => le_of_not_gt fun hp => h.not_ge (mul_pos f.ccw hp).le,
    fun h => mul_neg_of_pos_of_neg f.ccw (lt_of_le_of_ne h (f.nonflat i))⟩

/-- The two sides through a vertex have different other endpoints. -/
theorem neighbours_ne (i : Fin f.n) :
    f.v ((finRotate f.n).symm i) ≠ f.v (finRotate f.n i) := by
  intro he
  apply f.nonflat i
  rw [turn, he]
  simp only [cross_apply, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Different indices give different unordered sides. This follows directly from the
public edge-intersection conditions of `IsSimplePolygon`, without vertex injectivity. -/
theorem side_injective : Function.Injective f.side := by
  intro i j he
  by_contra hij
  have hs : edge f.v i = edge f.v j := by
    unfold edge
    rcases Sym2.eq_iff.mp he with h | h
    · rw [h.1, h.2]
    · rw [h.1, h.2, segment_symm]
  obtain ⟨h₁, h₂, hd⟩ := f.simple.2.2 i j hij
  have htwo : (edge f.v i ∩ edge f.v j).Nontrivial := by
    rw [← hs, Set.inter_self]
    exact ⟨_, left_mem_segment ℝ _ _, _, right_mem_segment ℝ _ _, f.simple.2.1 i⟩
  exact Set.not_disjoint_iff_nonempty_inter.mpr htwo.nonempty
    (hd (mt h₁ htwo.ne_singleton) (mt h₂ htwo.ne_singleton))

/-- The number of distinct unordered sides equals the number of vertices, by
`Set.ncard_range_of_injective` applied to `side_injective`. -/
theorem ncard_sides : f.sides.ncard = f.n := by
  simp [sides, Set.ncard_range_of_injective f.side_injective]

/-- Each vertex belongs to the filled pseudotriangle. -/
theorem vertex_mem (i : Fin f.n) : f.v i ∈ f.cell :=
  Or.inl (mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩)

/-- When a pseudotriangle traces the frontier of a compact convex set, filling in the
bounded components recovers that set. -/
theorem cell_eq_of_frontier {K : Set Pt} (hc : Convex ℝ K) (hk : IsCompact K)
    (hb : f.boundary = frontier K) : f.cell = K := by
  have hsub : f.boundary ⊆ K := hb ▸ frontier_subset_iff_isClosed.mpr hk.isClosed
  apply Set.Subset.antisymm
  · refine union_subset hsub ?_
    rintro x ⟨_, hbd⟩
    by_contra hx
    obtain ⟨L, r, hr, hL⟩ := geometric_hahn_banach_point_closed hc hk.isClosed hx
    have hs : {y | L y < r} ⊆ f.boundaryᶜ := fun y hy h =>
      (hL y (hsub h)).not_ge (le_of_lt hy)
    have hpc : IsPreconnected {y | L y < r} :=
      (convex_halfSpace_lt L.isLinear r).isPreconnected
    obtain ⟨R, hR⟩ := (hbd.subset (hpc.subset_connectedComponentIn hr hs)).exists_norm_le
    let i : Fin f.n := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) f.simple.1⟩
    let p := f.v i
    have hp : p ∈ K := hsub (mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩)
    have hn : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hp hx).symm)
    let t := max 0 ((R + ‖x‖ + 1) / ‖x - p‖)
    have ht : 0 ≤ t := le_max_left _ _
    have hy : L (x + t • (x - p)) < r := by
      rw [map_add, map_smul, map_sub, smul_eq_mul]
      exact lt_of_le_of_lt (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht
        (sub_nonpos.mpr (hr.trans (hL p hp)).le))) hr
    have hl := norm_sub_le (x + t • (x - p)) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht] at hl
    have hu : R + ‖x‖ + 1 ≤ t * ‖x - p‖ := (div_le_iff₀ hn).mp (le_max_right _ _)
    linarith [hR _ hy]
  · intro x hx
    by_cases h : x ∈ f.boundary
    · exact Or.inl h
    refine Or.inr ⟨h, hk.isBounded.subset ?_⟩
    have hi : x ∈ interior K := by
      by_contra hn
      exact h (hb.symm ▸ (mem_frontier_iff_notMem_interior hx).mpr hn)
    refine Set.Subset.trans (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      isOpen_interior ⟨x, mem_connectedComponentIn h, hi⟩ ?_) interior_subset
    rintro y ⟨hy, hyc⟩
    by_contra hn
    have hyK := closure_mono (interior_subset (s := K)) hy
    exact connectedComponentIn_subset f.boundaryᶜ x hyc (hb.symm ▸ ⟨hyK, hn⟩)

end Face

/-! ## Choice of cyclic representative -/

/-- A cyclic change of starting vertex preserves the signed area and transports all turns.
Here a cyclic reindexing is a permutation commuting with the successor. -/
theorem reindex_orientation (v : Fin n → Pt) (e : Equiv.Perm (Fin n))
    (he : ∀ i, e (finRotate n i) = finRotate n (e i)) :
    signedArea2 (v ∘ e) = signedArea2 v ∧ ∀ i, turn (v ∘ e) i = turn v (e i) := by
  constructor
  · simp only [signedArea2, Function.comp_apply, he]
    exact Equiv.sum_comp e (fun i => cross (v i) (v (finRotate n i)))
  · intro i
    have hp : e ((finRotate n).symm i) = (finRotate n).symm (e i) := by
      apply (finRotate n).injective
      rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [turn, Function.comp_apply, hp, he]

/-- Reversing the orientation, by any permutation taking successors to predecessors,
negates both signed area and the corresponding local turns. -/
theorem reverse_orientation (v : Fin n → Pt) (e : Equiv.Perm (Fin n))
    (he : ∀ i, e (finRotate n i) = (finRotate n).symm (e i)) :
    signedArea2 (v ∘ e) = -signedArea2 v ∧ ∀ i, turn (v ∘ e) i = -turn v (e i) := by
  constructor
  · unfold signedArea2
    rw [← Equiv.sum_comp (e.trans (finRotate n).symm) (fun i => cross (v i) (v (finRotate n i))),
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply, he, Equiv.trans_apply, Equiv.apply_symm_apply, cross_apply]
    ring
  · intro i
    have hp : e ((finRotate n).symm i) = finRotate n (e i) := by
      apply (finRotate n).symm.injective
      rw [← he, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    simp only [turn, Function.comp_apply, hp, he, cross_apply, Prod.fst_sub, Prod.snd_sub]
    ring

/-- Reindex the same pseudotriangle by a cyclic shift of its vertex sequence. -/
def Face.reindex (f : Face) (e : Equiv.Perm (Fin f.n))
    (he : ∀ i, e (finRotate f.n i) = finRotate f.n (e i)) : Face where
  n := f.n
  v := f.v ∘ e
  simple := by
    refine ⟨f.simple.1, fun i => ?_, fun i j hij => ?_⟩
    · simpa only [Function.comp_apply, he] using f.simple.2.1 (e i)
    · have h := f.simple.2.2 (e i) (e j) (e.injective.ne hij)
      simp only [edge, Function.comp_apply, he]
      simpa only [edge, ← he, ne_eq, EmbeddingLike.apply_eq_iff_eq] using h
  ccw := (reindex_orientation f.v e he).1.symm ▸ f.ccw
  nonflat i := by rw [(reindex_orientation f.v e he).2]; exact f.nonflat _
  corners := by
    refine Eq.trans ?_ f.corners
    apply Finset.card_bij (fun i _ => e i)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, (reindex_orientation f.v e he).2]
      exact fun _ h => h
    · exact fun _ _ _ _ h => e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simpa only [Finset.mem_filter, (reindex_orientation f.v e he).2, Equiv.apply_symm_apply,
        Finset.mem_univ, true_and] using hj

/-- Cyclic reindexing preserves the unordered sides, boundary, bounded-component
interior and filled region. -/
theorem Face.reindex_geometry (f : Face) (e : Equiv.Perm (Fin f.n))
    (he : ∀ i, e (finRotate f.n i) = finRotate f.n (e i)) :
    (f.reindex e he).sides = f.sides ∧ (f.reindex e he).boundary = f.boundary ∧
    (f.reindex e he).boundary.inside = f.boundary.inside ∧ (f.reindex e he).cell = f.cell := by
  have hb : (f.reindex e he).boundary = f.boundary := by
    change (⋃ i, edge (f.v ∘ e) i) = ⋃ i, edge f.v i
    simp only [edge, Function.comp_apply, he]
    exact e.surjective.iUnion_comp (edge f.v)
  refine ⟨?_, hb, congrArg Set.inside hb, by rw [cell, hb, cell]⟩
  change range (fun i => s(f.v (e i), f.v (e (finRotate f.n i)))) = range f.side
  simp only [he]
  exact e.surjective.range_comp f.side

/-! ## Subdivisions -/

/-- A pseudotriangulation of a finite planar sample `S`. The no-three-collinear condition
is the `Set.Triplewise` condition of `EuclideanGeometry.NonTrilinear`, written for the
coordinate plane. Each face includes its boundary for coverage and incidence, but not
for disjointness. -/
structure Subdivision (S : Finset Pt) where
  /-- At least three sample points. -/
  size : 3 ≤ S.card
  /-- No three distinct sample points are collinear. -/
  general : (S : Set Pt).Triplewise fun x y z => ¬ Collinear ℝ {x, y, z}
  /-- The finite set of pseudotriangles. -/
  faces : Finset Face
  /-- Every vertex belongs to the sample. -/
  vertices : ∀ f ∈ faces, range f.v ⊆ (S : Set Pt)
  /-- The bounded-component interiors are pairwise disjoint. -/
  disjoint : (faces : Set Face).PairwiseDisjoint fun f => f.boundary.inside
  /-- The filled pseudotriangles cover precisely the convex hull. -/
  cover : (⋃ f ∈ faces, f.cell) = convexHull ℝ (S : Set Pt)
  /-- Every sample point in a filled pseudotriangle occurs among its vertices. -/
  incidence : ∀ f ∈ faces, (S : Set Pt) ∩ f.cell ⊆ range f.v

namespace Subdivision

variable {S : Finset Pt} (T : Subdivision S)

/-- A point is in the convex hull of the sample precisely when some closed face contains it. -/
theorem mem_hull_iff (x : Pt) : x ∈ convexHull ℝ (S : Set Pt) ↔ ∃ f ∈ T.faces, x ∈ f.cell := by
  simp only [← T.cover, mem_iUnion, exists_prop]

/-- No point belongs to the interiors of two distinct faces. -/
theorem interiors_disjoint {f g : Face} (hf : f ∈ T.faces) (hg : g ∈ T.faces) (hne : f ≠ g) :
    Disjoint f.boundary.inside g.boundary.inside :=
  T.disjoint hf hg hne

/-- For a face of a pseudotriangulation, the sample points in its closed cell are
exactly its vertices. -/
theorem sample_inter_cell {f : Face} (hf : f ∈ T.faces) :
    (S : Set Pt) ∩ f.cell = range f.v := by
  refine Set.Subset.antisymm (T.incidence f hf) ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨T.vertices f hf ⟨i, rfl⟩, f.vertex_mem i⟩

/-- Every point of the sample is a vertex of at least one face. -/
theorem exists_face_vertex {x : Pt} (hx : x ∈ S) : ∃ f ∈ T.faces, ∃ i, f.v i = x := by
  obtain ⟨f, hf, hxf⟩ := (T.mem_hull_iff x).mp (subset_convexHull ℝ (S : Set Pt) hx)
  exact ⟨f, hf, T.incidence f hf ⟨hx, hxf⟩⟩

/-- The distinct edges of the pseudotriangulation, including hull edges. A side shared
by two faces is a single unordered pair. -/
def edges : Set (Sym2 Pt) := ⋃ f ∈ T.faces, f.sides

/-- An edge is exactly an unordered pair of successive vertices of some face.
This is `Set.mem_iUnion` applied twice, as in `Set.mem_iUnion₂`. -/
theorem mem_edges_iff (e : Sym2 Pt) :
    e ∈ T.edges ↔ ∃ f ∈ T.faces, ∃ i, s(f.v i, f.v (finRotate f.n i)) = e := by
  simp only [edges, mem_iUnion, exists_prop]
  rfl

/-- Any pseudotriangulation has a finite set of edges. -/
theorem edges_finite : T.edges.Finite :=
  T.faces.finite_toSet.biUnion fun f _ => finite_range f.side

/-- Both endpoints of every edge are distinct sample points. -/
theorem endpoints {x y : Pt} (h : s(x, y) ∈ T.edges) : x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  obtain ⟨f, hf, i, he⟩ := (T.mem_edges_iff _).mp h
  have ha := T.vertices f hf (mem_range_self i)
  have hb := T.vertices f hf (mem_range_self (finRotate f.n i))
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hb, f.simple.2.1 i⟩
  · exact ⟨hb, ha, (f.simple.2.1 i).symm⟩

/-- The other endpoints of edges incident with `x`. -/
def neighbours (x : Pt) : Set Pt := {y | s(x, y) ∈ T.edges}

/-- Each sample point has at least two distinct neighbours: a preceding and a following
vertex of a face through that point. -/
theorem neighbours_nontrivial {x : Pt} (hx : x ∈ S) : (T.neighbours x).Nontrivial := by
  obtain ⟨f, hf, i, rfl⟩ := T.exists_face_vertex hx
  refine ⟨_, ?_, _, ?_, f.neighbours_ne i⟩
  · apply (T.mem_edges_iff _).mpr
    exact ⟨f, hf, (finRotate f.n).symm i, by rw [Equiv.apply_symm_apply, Sym2.eq_swap]⟩
  · exact (T.mem_edges_iff _).mpr ⟨f, hf, i, rfl⟩

/-- The incident rays at `x` all lie in one strict open half-plane through `x`. -/
def PointedAt (x : Pt) : Prop := InOpenHalfPlane x (T.neighbours x)

/-- A pseudotriangulation is pointed if it is pointed at every sample point. -/
def Pointed : Prop := ∀ x ∈ S, T.PointedAt x

/-- **Pointed vertex.** At a sample point the half-plane condition is equivalent to two
consecutive incident edges enclosing a sector of angle greater than `π`. The angular order
runs around the whole vertex, so the exterior of the hull is included. -/
theorem pointedAt_iff {x : Pt} (hx : x ∈ S) : T.PointedAt x ↔ HasReflexGap x (T.neighbours x) :=
  inOpenHalfPlane_iff_reflexGap (S.finite_toSet.subset fun _ h => (T.endpoints h).2.1)
    (T.neighbours_nontrivial hx) (fun h => (T.endpoints h).2.2 rfl)

/-- A pseudotriangulation is pointed exactly when there is a reflex gap in the circular
order of incident edges at every sample point. -/
theorem pointed_iff : T.Pointed ↔ ∀ x ∈ S, HasReflexGap x (T.neighbours x) :=
  forall_congr' fun _ => forall_congr' fun hx => T.pointedAt_iff hx

/-- An ordinary triangulation is a pseudotriangulation all of whose faces are triangles.
No empty circumcircle condition is imposed. -/
def IsTriangulation : Prop := ∀ f ∈ T.faces, f.n = 3

/-- The all-triangle condition is equivalent to having exactly three distinct vertices
in each face of the pseudotriangulation. The polygonalization lemma
`isSimplePolygon_injective` is private. Here `Function.injective_iff_pairwise_ne` and
`Set.disjoint_left` apply directly to the public `IsSimplePolygon` conditions. -/
theorem isTriangulation_iff : T.IsTriangulation ↔ ∀ f ∈ T.faces, (range f.v).ncard = 3 := by
  unfold IsTriangulation
  refine forall_congr' fun f => forall_congr' fun _ => ?_
  have hv : Function.Injective f.v :=
    Function.injective_iff_pairwise_ne.mpr fun i j hij he =>
      Set.disjoint_left.mp ((f.simple.2.2 i j hij).2.2
        (fun e => f.simple.2.1 i (he.trans (congrArg f.v e)))
        (fun e => f.simple.2.1 j (he.symm.trans (congrArg f.v e))))
        (left_mem_segment ℝ _ _) (he.symm ▸ (show f.v j ∈ edge f.v j from left_mem_segment ℝ _ _))
  simp [Set.ncard_range_of_injective hv]

/-- **Hull vertices are pointed.** Every vertex of the convex hull of a finite sample
is pointed in any pseudotriangulation of that sample. -/
theorem pointedAt_hullVertex {x : Pt} (hx : x ∈ planarHullVertices S) : T.PointedAt x := by
  classical
  rw [planarHullVertices, Finset.mem_filter] at hx
  obtain ⟨L, r, hxL, hL⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((S.erase x).finite_toSet.isCompact_convexHull ℝ).isClosed hx.2
  refine ⟨(L (0, 1), -L (1, 0)), ?_⟩
  intro y hy
  obtain ⟨-, hyS, hxy⟩ := T.endpoints hy
  have hly := hL y (subset_convexHull ℝ _ (show y ∈ (S.erase x : Finset Pt) from
    Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩))
  have hpos : 0 < L (y - x) := by rw [map_sub]; exact sub_pos.mpr (hxL.trans hly)
  have hcoord : y - x = (y - x).1 • ((1, 0) : Pt) + (y - x).2 • ((0, 1) : Pt) := by
    ext <;> simp
  rw [hcoord, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hpos
  simp only [cross_apply, mul_neg, sub_neg_eq_add]
  linarith

end Subdivision

end Cslib.Algorithms.Lean.Geometry.Pseudotriangulation
