/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.StraightedgeAndCompassClosure
public import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Straightedge-and-compass closure of arbitrary sets

The marking rules use four points at a time. They preserve coordinates in any real
subfield closed under nonnegative square roots.
-/

open Set

namespace MathlibExt.Geometry.Euclidean.StraightedgeAndCompass

local notation "Point" => EuclideanSpace ℝ (Fin 2)

section Coordinates

variable {a b c d p : Point} {K : Subfield ℝ}

private lemma coord_ne (hab : a ≠ b) : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
  by_contra! h
  exact hab (PiLp.ext (Fin.forall_fin_two.mpr
    ⟨(sub_eq_zero.mp h.1).symm, (sub_eq_zero.mp h.2).symm⟩))

private lemma line_equation (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ (a 1 - b 1) * p 0 + (b 0 - a 0) * p 1 =
      (a 1 - b 1) * a 0 + (b 0 - a 0) * a 1 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply_module']
    ring
  intro h
  rcases coord_ne hab with hx | hy
  · refine ⟨(p 0 - a 0) / (b 0 - a 0), PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    all_goals simp [AffineMap.lineMap_apply_module']; field_simp; linarith
  · refine ⟨(p 1 - a 1) / (b 1 - a 1), PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    all_goals simp [AffineMap.lineMap_apply_module']; field_simp; linarith

private lemma det_ne (hab : a ≠ b) (hcd : c ≠ d)
    (hf : ((line[ℝ, a, b] : Set Point) ∩ (line[ℝ, c, d] : Set Point)).Finite)
    (hp : p ∈ (line[ℝ, a, b] : Set Point) ∩ (line[ℝ, c, d] : Set Point)) :
    (a 1 - b 1) * (d 0 - c 0) - (b 0 - a 0) * (c 1 - d 1) ≠ 0 := by
  intro he
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp.1
  have h := (line_equation hcd).mp hp.2
  rw [← hr] at h
  apply (infinite_range_of_injective (AffineMap.lineMap_injective ℝ hab)).not_finite
  apply hf.subset
  rintro _ ⟨t, rfl⟩
  refine ⟨AffineMap.lineMap_mem_affineSpan_pair t a b, (line_equation hcd).mpr ?_⟩
  simp [AffineMap.lineMap_apply_module'] at h ⊢
  linear_combination h + (r - t) * he

private lemma distinct_centers (hab : a ≠ b)
    (hf : (Metric.sphere a (dist a b) ∩ Metric.sphere c (dist c d)).Finite)
    (hp : p ∈ Metric.sphere a (dist a b) ∩ Metric.sphere c (dist c d)) : a ≠ c := by
  rintro rfl
  have he := (Metric.mem_sphere.mp hp.1).symm.trans (Metric.mem_sphere.mp hp.2)
  rw [← he, inter_self] at hf
  have hr : 1 < Module.rank ℝ Point :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; decide)
  apply (isPreconnected_sphere hr a (dist a b)).infinite_of_nontrivial _ hf
  refine ⟨AffineIsometryEquiv.pointReflection ℝ a b, ?_, b,
    Metric.mem_sphere.mpr (dist_comm _ _), ?_⟩
  · rw [Metric.mem_sphere, AffineIsometryEquiv.dist_pointReflection_fixed, dist_comm]
  · exact fun h => hab (AffineIsometryEquiv.pointReflection_fixed_iff.mp h).symm

-- Solve two linear equations whose rows and right-hand sides lie in K.
private lemma of_projections {u v s t x y : ℝ}
    (hu : u ∈ K) (hv : v ∈ K) (hs : s ∈ K) (ht : t ∈ K)
    (hne : u * t - v * s ≠ 0) (h : u * x + v * y ∈ K) (h' : s * x + t * y ∈ K) :
    x ∈ K ∧ y ∈ K := by
  have hd := K.sub_mem (K.mul_mem hu ht) (K.mul_mem hv hs)
  constructor
  · have hx : x = ((u * x + v * y) * t - (s * x + t * y) * v) / (u * t - v * s) :=
      (eq_div_iff hne).mpr (by ring)
    rw [hx]
    exact K.div_mem (K.sub_mem (K.mul_mem h ht) (K.mul_mem h' hv)) hd
  · have hy : y = (u * (s * x + t * y) - s * (u * x + v * y)) / (u * t - v * s) :=
      (eq_div_iff hne).mpr (by ring)
    rw [hy]
    exact K.div_mem (K.sub_mem (K.mul_mem hu h') (K.mul_mem hs h)) hd

private lemma dist_sq (a b : Point) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma dist_sq_mem (ha : ∀ i, a i ∈ K) (hb : ∀ i, b i ∈ K) : dist a b ^ 2 ∈ K := by
  rw [dist_sq]
  exact K.add_mem (K.pow_mem (K.sub_mem (ha 0) (hb 0)) 2) (K.pow_mem (K.sub_mem (ha 1) (hb 1)) 2)

private lemma of_sq_mem (hK : ∀ r ∈ K, 0 ≤ r → Real.sqrt r ∈ K) {x : ℝ}
    (hx : x ^ 2 ∈ K) : x ∈ K := by
  have h := hK _ hx (sq_nonneg x)
  rw [Real.sqrt_sq_eq_abs] at h
  rcases le_or_gt 0 x with h0 | h0
  · rwa [abs_of_nonneg h0] at h
  · simpa only [abs_of_neg h0, neg_neg] using K.neg_mem h

-- The radius and one projection determine the square of the perpendicular projection.
private lemma on_circle (hK : ∀ r ∈ K, 0 ≤ r → Real.sqrt r ∈ K)
    (ha : ∀ i, a i ∈ K) (hb : ∀ i, b i ∈ K) (hp : p ∈ Metric.sphere a (dist a b))
    {u v : ℝ} (hu : u ∈ K) (hv : v ∈ K) (hne : u ≠ 0 ∨ v ≠ 0)
    (hd : u * (p 0 - a 0) + v * (p 1 - a 1) ∈ K) : ∀ i, p i ∈ K := by
  let x := p 0 - a 0
  let y := p 1 - a 1
  have hr : x ^ 2 + y ^ 2 ∈ K := by
    rw [show x ^ 2 + y ^ 2 = dist p a ^ 2 from (dist_sq p a).symm, Metric.mem_sphere.mp hp]
    exact dist_sq_mem ha hb
  have ht : -v * x + u * y ∈ K := by
    apply of_sq_mem hK
    rw [show (-v * x + u * y) ^ 2 =
        (u ^ 2 + v ^ 2) * (x ^ 2 + y ^ 2) - (u * x + v * y) ^ 2 by ring]
    exact K.sub_mem (K.mul_mem (K.add_mem (K.pow_mem hu 2) (K.pow_mem hv 2)) hr) (K.pow_mem hd 2)
  have hdet : u * u - v * -v ≠ 0 := by
    rcases hne with h | h <;> nlinarith [sq_nonneg u, sq_nonneg v, sq_pos_of_ne_zero h]
  obtain ⟨hx, hy⟩ := of_projections hu hv (K.neg_mem hv) hu hdet hd ht
  exact Fin.forall_fin_two.mpr ⟨by simpa using K.add_mem hx (ha 0),
    by simpa using K.add_mem hy (ha 1)⟩

/-- **Intersection points over a square-root-closed real field.** Suppose a subfield $K$ of
$\mathbb R$ contains the nonnegative square root of every nonnegative element of $K$.
For lines and circles determined by pairs of distinct points in $K^2$ (the first point
is the center of a circle), all line–circle intersections and all finite line–line and
circle–circle intersections lie in $K^2$. This result is derived here. -/
public theorem isClosed_subfield_points (K : Subfield ℝ)
    (hK : ∀ r ∈ K, 0 ≤ r → Real.sqrt r ∈ K) :
    IsStraightedgeAndCompassClosed {p : Point | ∀ i, p i ∈ K} := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d p ha hb hc hd hab hcd hf hp
    refine Fin.forall_fin_two.mpr (of_projections (K.sub_mem (ha 1) (hb 1))
      (K.sub_mem (hb 0) (ha 0)) (K.sub_mem (hc 1) (hd 1)) (K.sub_mem (hd 0) (hc 0))
      (det_ne hab hcd hf hp) ?_ ?_)
    · rw [(line_equation hab).mp hp.1]
      exact K.add_mem (K.mul_mem (K.sub_mem (ha 1) (hb 1)) (ha 0))
        (K.mul_mem (K.sub_mem (hb 0) (ha 0)) (ha 1))
    · rw [(line_equation hcd).mp hp.2]
      exact K.add_mem (K.mul_mem (K.sub_mem (hc 1) (hd 1)) (hc 0))
        (K.mul_mem (K.sub_mem (hd 0) (hc 0)) (hc 1))
  · intro a b c d p ha hb hc hd hab _ hp
    have hu := K.sub_mem (ha 1) (hb 1)
    have hv := K.sub_mem (hb 0) (ha 0)
    refine on_circle hK hc hd hp.2 hu hv ?_ ?_
    · rcases coord_ne hab with h | h
      · exact Or.inr h
      · exact Or.inl (sub_ne_zero.mpr (sub_ne_zero.mp h).symm)
    · rw [show (a 1 - b 1) * (p 0 - c 0) + (b 0 - a 0) * (p 1 - c 1) =
          (a 1 - b 1) * (a 0 - c 0) + (b 0 - a 0) * (a 1 - c 1) by
        linear_combination (line_equation hab).mp hp.1]
      exact K.add_mem (K.mul_mem hu (K.sub_mem (ha 0) (hc 0)))
        (K.mul_mem hv (K.sub_mem (ha 1) (hc 1)))
  · intro a b c d p ha hb hc hd hab _ hf hp
    refine on_circle hK ha hb hp.1 (K.sub_mem (hc 0) (ha 0)) (K.sub_mem (hc 1) (ha 1))
      (coord_ne (distinct_centers hab hf hp)) ?_
    rw [show (c 0 - a 0) * (p 0 - a 0) + (c 1 - a 1) * (p 1 - a 1) =
        (dist a b ^ 2 - dist c d ^ 2 + dist a c ^ 2) / 2 by
      rw [← Metric.mem_sphere.mp hp.1, ← Metric.mem_sphere.mp hp.2, dist_sq, dist_sq, dist_sq]
      ring]
    exact K.div_mem (K.add_mem (K.sub_mem (dist_sq_mem ha hb) (dist_sq_mem hc hd))
      (dist_sq_mem ha hc)) (by simp)

end Coordinates

/-- **Straightedge-and-compass closure.** For any set $S$ of real plane points, possibly
infinite, intersect all supersets closed under the three marking rules. A line uses two
distinct points and a circle uses its center and a different point on it. The line–line
and circle–circle rules require finite intersection, but the line–circle rule does not.

Source: [J. Lipman, *Notes and Exercises on Constructibility* (p. 1, Corollary to Theorem 1,
and p. 2, opening definition)][lipman2009constructibility] (not read; unverified), for the
least collection containing arbitrary seeds. The marking rules here come from
`IsStraightedgeAndCompassClosed`, not from this citation. -/
@[expose] public def compassHull (S : Set Point) : Set Point :=
  ⋂₀ {T | S ⊆ T ∧ IsStraightedgeAndCompassClosed T}

-- A single transfer argument handles all three rules, each with four premises.
private lemma closed_of_four {U : Set Point}
    (h : ∀ a b c d p : Point, a ∈ U → b ∈ U → c ∈ U → d ∈ U →
      (∀ T, IsStraightedgeAndCompassClosed T → a ∈ T → b ∈ T → c ∈ T → d ∈ T → p ∈ T) → p ∈ U) :
    IsStraightedgeAndCompassClosed U := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d p ha hb hc hd hab hcd hf hp
    exact h a b c d p ha hb hc hd fun _ hT a' b' c' d' =>
      hT.1 a b c d p a' b' c' d' hab hcd hf hp
  · intro a b c d p ha hb hc hd hab hcd hp
    exact h a b c d p ha hb hc hd fun _ hT a' b' c' d' =>
      hT.2.1 a b c d p a' b' c' d' hab hcd hp
  · intro a b c d p ha hb hc hd hab hcd hf hp
    exact h a b c d p ha hb hc hd fun _ hT a' b' c' d' =>
      hT.2.2 a b c d p a' b' c' d' hab hcd hf hp

/-- For any set $S$ of plane points, the whole plane contains $S$ and is closed under the
marking rules. The straightedge-and-compass hull is the least such superset and equals $S$
if $S$ has at most one point. -/
public theorem compassHull_spec (S : Set Point) :
    let F := {T : Set Point | S ⊆ T ∧ IsStraightedgeAndCompassClosed T}
    univ ∈ F ∧ IsLeast F (compassHull S) ∧ (S.Subsingleton → compassHull S = S) := by
  have hs : S ⊆ compassHull S := subset_sInter fun _ hT => hT.1
  have hc : IsStraightedgeAndCompassClosed (compassHull S) := by
    refine closed_of_four fun a b c d p ha hb hc hd h => mem_sInter.mpr fun T hT => ?_
    have ht : compassHull S ⊆ T := sInter_subset_of_mem hT
    exact h T hT.2 (ht ha) (ht hb) (ht hc) (ht hd)
  refine ⟨⟨subset_univ _, by simp [IsStraightedgeAndCompassClosed]⟩,
    ⟨⟨hs, hc⟩, fun _ ht => sInter_subset_of_mem ht⟩, fun h => Subset.antisymm ?_ hs⟩
  refine sInter_subset_of_mem ⟨Subset.rfl, ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> intro a b c d p ha hb _ _ hab <;> exact (hab (h ha hb)).elim

private lemma hull_mono {S T : Set Point} (h : S ⊆ T) : compassHull S ⊆ compassHull T := by
  have ht := (compassHull_spec T).2.1.1
  exact (compassHull_spec S).2.1.2 ⟨h.trans ht.1, ht.2⟩

/-- For a finite seed of at least two points the closure consists exactly of the points
obtainable in finitely many steps, by `mem_constructiblePoints_iff_and_induction` and
the three marking lemmas for `constructiblePoints`. -/
public theorem compassHull_eq_constructiblePoints (F : Finset Point) (hF : 2 ≤ F.card) :
    compassHull (F : Set Point) = constructiblePoints F hF := by
  have hl := (compassHull_spec (F : Set Point)).2.1
  refine Subset.antisymm (hl.2 ⟨fun _ hp => mem_constructiblePoints_of_mem hp, ?_⟩)
    ((mem_constructiblePoints_iff_and_induction (hS := hF)).2 _ hl.1.1 hl.1.2)
  exact ⟨fun _ _ _ _ _ => mem_constructiblePoints_of_line_inter_line,
    fun _ _ _ _ _ => mem_constructiblePoints_of_line_inter_circle,
    fun _ _ _ _ _ => mem_constructiblePoints_of_circle_inter_circle⟩

/-- **Finite support for straightedge-and-compass closure.** If $S$ contains two distinct
points, its closure is the union of the closures of its finite subsets containing at least
two points. Equivalently, each point in the closure, and only such a point, is obtainable
in finitely many steps from some such finite subset. This result is derived here.

Source: [J. Lipman, *Notes and Exercises on Constructibility* (p. 2, opening
definition)][lipman2009constructibility] (not read; unverified), for arbitrary initial sets,
not for the marking rules or the finite support assertion. -/
public theorem compassHull_finite_support {S : Set Point} (hS : S.Nontrivial) :
    compassHull S = ⋃₀ (compassHull '' {T | T ⊆ S ∧ T.Finite ∧ T.Nontrivial}) ∧
    ∀ p, p ∈ compassHull S ↔ ∃ F : Finset Point, (F : Set Point) ⊆ S ∧
      ∃ hF : 2 ≤ F.card, p ∈ constructiblePoints F hF := by
  let C := compassHull '' {T | T ⊆ S ∧ T.Finite ∧ T.Nontrivial}
  obtain ⟨a, ha, b, hb, hab⟩ := hS
  have hpair : ({a, b} : Set Point) ⊆ S := pair_subset_iff.mpr ⟨ha, hb⟩
  have hn : C.Nonempty :=
    ⟨_, ⟨{a, b}, ⟨hpair, by simp, nontrivial_pair hab⟩, rfl⟩⟩
  have hd : DirectedOn (· ⊆ ·) C := by
    rintro _ ⟨T, ⟨hT, ht, hnt⟩, rfl⟩ _ ⟨U, ⟨hU, hu, _⟩, rfl⟩
    exact ⟨compassHull (T ∪ U), ⟨T ∪ U, ⟨union_subset hT hU, ht.union hu,
      hnt.mono subset_union_left⟩, rfl⟩, hull_mono subset_union_left, hull_mono subset_union_right⟩
  have hs : S ⊆ ⋃₀ C := by
    intro x hx
    have hm : compassHull (insert x {a, b}) ∈ C :=
      ⟨_, ⟨insert_subset hx hpair, by simp, (nontrivial_pair hab).mono (subset_insert _ _)⟩, rfl⟩
    exact subset_sUnion_of_mem hm ((compassHull_spec _).2.1.1.1 (mem_insert _ _))
  have hc : IsStraightedgeAndCompassClosed (⋃₀ C) := by
    refine closed_of_four fun u v w z p hu hv hw hz h => ?_
    have hsub : ({u, v, w, z} : Set Point) ⊆ ⋃₀ C :=
      insert_subset hu (insert_subset hv (pair_subset_iff.mpr ⟨hw, hz⟩))
    obtain ⟨T, hT, ht⟩ := hd.exists_mem_subset_of_finite_of_subset_sUnion hn (by simp) hsub
    have hclosed : IsStraightedgeAndCompassClosed T := by
      obtain ⟨F, _, rfl⟩ := hT
      exact (compassHull_spec F).2.1.1.2
    exact subset_sUnion_of_mem hT (h T hclosed (ht (by simp)) (ht (by simp))
      (ht (by simp)) (ht (by simp)))
  have he : compassHull S = ⋃₀ C := by
    refine Subset.antisymm ((compassHull_spec S).2.1.2 ⟨hs, hc⟩) (sUnion_subset ?_)
    rintro _ ⟨T, hT, rfl⟩
    exact hull_mono hT.1
  refine ⟨he, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · rw [he] at hp
    obtain ⟨_, ⟨T, ⟨hT, ht, hnt⟩, rfl⟩, hpt⟩ := mem_sUnion.mp hp
    have hcard := (ht.toFinset_nontrivial.mpr hnt).two_le_card
    refine ⟨ht.toFinset, by rwa [ht.coe_toFinset], hcard, ?_⟩
    rwa [← compassHull_eq_constructiblePoints _ hcard, ht.coe_toFinset]
  · rintro ⟨F, hF, hn, hp⟩
    rw [← compassHull_eq_constructiblePoints _ hn] at hp
    exact hull_mono hF hp

end MathlibExt.Geometry.Euclidean.StraightedgeAndCompass
