/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# The Fermat–Torricelli point of a triangle

The Fermat–Torricelli problem asks for the point minimizing the sum of the distances to the
three vertices of a triangle. A compact ball contains a minimizer, and the midpoint inequality
for the sum is strict when the three vertices are not collinear.

## References

* R. A. Johnson, *Modern Geometry* (1929), §§352 and 355.
* B. S. Mordukhovich and N. M. Nam, *The Fermat–Torricelli problem and Weiszfeld's algorithm in
  the light of convex analysis* (2019), Propositions 2.3 and 2.6.
-/

public section

open EuclideanGeometry
open scoped Affine BigOperators EuclideanGeometry RealInnerProductSpace

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The sum of the distances from `p` to the three vertices of the real Euclidean triangle `s`. -/
@[expose] noncomputable def vertexDistanceSum (s : Triangle ℝ P) (p : P) : ℝ :=
  dist p (s.points 0) + dist p (s.points 1) + dist p (s.points 2)

/-- Two points `p` and `q` that both minimize the sum of the distances to the vertices of a
nondegenerate triangle over the whole space are equal. -/
private theorem vertexDistanceSum_le_iff_minimizer_unique (s : Triangle ℝ P) {p q : P}
    (hp : ∀ x, s.vertexDistanceSum p ≤ s.vertexDistanceSum x)
    (hq : ∀ x, s.vertexDistanceSum q ≤ s.vertexDistanceSum x) : p = q := by
  by_contra hne
  have hmid (i : Fin 3) : 2 * dist (midpoint ℝ p q) (s.points i) =
      ‖(p -ᵥ s.points i : V) + (q -ᵥ s.points i : V)‖ := by
    rw [dist_eq_norm_vsub V, midpoint_vsub, ← smul_add, norm_smul]
    norm_num
    ring
  have hle (i : Fin 3) : 2 * dist (midpoint ℝ p q) (s.points i) ≤
      dist p (s.points i) + dist q (s.points i) := by
    rw [hmid, dist_eq_norm_vsub V, dist_eq_norm_vsub V]
    exact norm_add_le _ _
  have hmem (i : Fin 3) : s.points i ∈ line[ℝ, p, q] := by
    have hge : dist p (s.points i) + dist q (s.points i) ≤
        2 * dist (midpoint ℝ p q) (s.points i) := by
      have hp' := hp (midpoint ℝ p q)
      have hq' := hq (midpoint ℝ p q)
      unfold vertexDistanceSum at hp' hq'
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith [hle 0, hle 1, hle 2]
    rw [hmid, dist_eq_norm_vsub V, dist_eq_norm_vsub V] at hge
    have hray := sameRay_iff_norm_smul_eq.mpr
      (norm_add_eq_iff_real.mp ((norm_add_le _ _).antisymm hge)).symm
    rcases wbtw_total_of_sameRay_vsub_left hray with h | h <;>
      exact h.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  exact (affineIndependent_iff_not_collinear_of_ne (k := ℝ) (p := s.points)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2)).mp s.independent
      (collinear_triple_of_mem_affineSpan_pair (hmem 0) (hmem 1) (hmem 2))

/-- A nondegenerate triangle in a finite-dimensional real Euclidean affine space has a unique
point minimizing the sum of its distances to the vertices over the entire space. -/
theorem existsUnique_vertexDistanceSum_minimizer [FiniteDimensional ℝ V] (s : Triangle ℝ P) :
    ∃! p, ∀ q, s.vertexDistanceSum p ≤ s.vertexDistanceSum q := by
  let a := s.points 0
  let r := s.vertexDistanceSum a
  let e := (AffineIsometryEquiv.vaddConst ℝ a).toIsometryEquiv
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  have he : e (0 : V) = a := by simp [e]
  have hc : IsCompact (Metric.closedBall a r) := by
    rw [← he, ← e.image_closedBall]
    exact (isCompact_closedBall (0 : V) r).image e.continuous
  have hn : 0 ≤ r := by dsimp [r, vertexDistanceSum]; positivity
  have ha : a ∈ Metric.closedBall a r := by simpa using hn
  have hf : Continuous (s.vertexDistanceSum) := by
    unfold vertexDistanceSum
    fun_prop
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn ⟨a, ha⟩ hf.continuousOn
  have hpmin : ∀ q, s.vertexDistanceSum p ≤ s.vertexDistanceSum q := by
    intro q
    by_cases hq : q ∈ Metric.closedBall a r
    · exact hmin hq
    · have hdist : r < dist q a := lt_of_not_ge hq
      have hq' : dist q a ≤ s.vertexDistanceSum q := by
        change _ ≤ dist q a + dist q (s.points 1) + dist q (s.points 2)
        linarith [dist_nonneg (x := q) (y := s.points 1), dist_nonneg (x := q) (y := s.points 2)]
      exact (hmin ha).trans (hdist.le.trans hq')
  exact ⟨p, hpmin, fun q hq ↦ vertexDistanceSum_le_iff_minimizer_unique s hq hpmin⟩

/-- For `p ≠ a`, the distance to `a` along the line `t ↦ t • w +ᵥ p` has derivative at `0` the
inner product of `w` with the unit vector from `a` to `p`. -/
private theorem hasDerivAt_dist_smul_vadd {p a : P} (h : p ≠ a) (w : V) :
    HasDerivAt (fun t : ℝ ↦ dist (t • w +ᵥ p) a) ⟪NormedSpace.normalize (p -ᵥ a : V), w⟫ 0 := by
  have hu : ‖(p -ᵥ a : V)‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr h)
  have hg : HasDerivAt (fun t : ℝ ↦ t • w + (p -ᵥ a : V)) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).add_const (p -ᵥ a : V)
  convert hg.norm_sq.sqrt (by simpa using hu) using 1
  · funext t
    rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm_vsub V, vadd_vsub_assoc]
  · rw [zero_smul, zero_add, Real.sqrt_sq (norm_nonneg _), NormedSpace.normalize,
      real_inner_smul_left]
    field_simp

/-- For `a ≠ b` and any `p`, the distance from `p` to `b` is at least the distance from `a` to `b`
plus the inner product of `p -ᵥ a` with the unit vector from `b` to `a`. -/
private theorem dist_add_inner_normalize_le {a b : P} (h : a ≠ b) (p : P) :
    dist a b + ⟪NormedSpace.normalize (a -ᵥ b : V), p -ᵥ a⟫ ≤ dist p b := by
  have hu : (a -ᵥ b : V) ≠ 0 := vsub_ne_zero.mpr h
  have hs := real_inner_le_norm (NormedSpace.normalize (a -ᵥ b : V)) (p -ᵥ b)
  have he : ⟪NormedSpace.normalize (a -ᵥ b : V), a -ᵥ b⟫ = ‖(a -ᵥ b : V)‖ := by
    rw [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hu]
  rw [← vsub_add_vsub_cancel p a b, inner_add_right, he, vsub_add_vsub_cancel,
    NormedSpace.norm_normalize hu, one_mul] at hs
  rwa [dist_eq_norm_vsub V, dist_eq_norm_vsub V, add_comm]

private theorem normalize_vsub_balance (s : Triangle ℝ P) (p : P)
    (h0 : p ≠ s.points 0) (h1 : p ≠ s.points 1) (h2 : p ≠ s.points 2)
    (hmin : ∀ q, s.vertexDistanceSum p ≤ s.vertexDistanceSum q) :
    NormedSpace.normalize (p -ᵥ s.points 0 : V) + NormedSpace.normalize (p -ᵥ s.points 1 : V) +
      NormedSpace.normalize (p -ᵥ s.points 2 : V) = 0 := by
  set z := NormedSpace.normalize (p -ᵥ s.points 0 : V) +
    NormedSpace.normalize (p -ᵥ s.points 1 : V) + NormedSpace.normalize (p -ᵥ s.points 2 : V)
  have hf : IsLocalMin (fun t : ℝ ↦ s.vertexDistanceSum (t • z +ᵥ p)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hmin (t • z +ᵥ p)
  have hd : HasDerivAt (fun t : ℝ ↦ s.vertexDistanceSum (t • z +ᵥ p)) ⟪z, z⟫ 0 := by
    conv in ⟪z, z⟫ => rw [inner_add_left, inner_add_left]
    exact ((hasDerivAt_dist_smul_vadd h0 z).fun_add (hasDerivAt_dist_smul_vadd h1 z)).fun_add
      (hasDerivAt_dist_smul_vadd h2 z)
  exact inner_self_eq_zero.mp (hf.hasDerivAt_eq_zero hd)

private theorem cos_two_pi_over_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

/-- For `p ≠ a` and `p ≠ b`, the sum of the unit vectors from `a` and from `b` to `p` has squared
norm `2 + 2 cos θ`, where `θ` is the angle at `p` between `a` and `b`. -/
private theorem norm_normalize_vsub_add_sq {p a b : P} (ha : p ≠ a) (hb : p ≠ b) :
    ‖NormedSpace.normalize (p -ᵥ a : V) + NormedSpace.normalize (p -ᵥ b : V)‖ ^ 2 =
      2 + 2 * Real.cos (∠ a p b) := by
  have hx := NormedSpace.norm_normalize (vsub_ne_zero.mpr ha : (p -ᵥ a : V) ≠ 0)
  have hy := NormedSpace.norm_normalize (vsub_ne_zero.mpr hb : (p -ᵥ b : V) ≠ 0)
  rw [norm_add_sq_real, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hx hy, hx, hy,
    InnerProductGeometry.angle_normalize_left, InnerProductGeometry.angle_normalize_right,
    ← InnerProductGeometry.angle_neg_neg, neg_vsub_eq_vsub_rev, neg_vsub_eq_vsub_rev,
    EuclideanGeometry.angle]
  ring

/-- If `p` differs from `a`, `b` and `c` and the unit vectors from these three points to `p` sum
to zero, then the angle at `p` between `a` and `b` is `2π/3`. -/
private theorem angle_eq_two_pi_over_three_of_balance {p a b c : P}
    (ha : p ≠ a) (hb : p ≠ b) (hc : p ≠ c)
    (h : NormedSpace.normalize (p -ᵥ a : V) + NormedSpace.normalize (p -ᵥ b : V) +
      NormedSpace.normalize (p -ᵥ c : V) = 0) : ∠ a p b = 2 * Real.pi / 3 := by
  have hn := norm_normalize_vsub_add_sq (V := V) ha hb
  rw [eq_neg_of_add_eq_zero_left h, norm_neg,
    NormedSpace.norm_normalize (vsub_ne_zero.mpr hc)] at hn
  apply Real.strictAntiOn_cos.injOn ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
  · constructor <;> linarith [Real.pi_pos]
  · linarith [cos_two_pi_over_three]

/-- For `a ≠ b` and `a ≠ c`, the point `a` minimizes the sum of the distances to `a`, `b` and `c`
exactly when the angle at `a` between `b` and `c` is at least `2π/3`. -/
private theorem vertex_minimum_angle_criterion (a b c : P) (hb : a ≠ b) (hc : a ≠ c) :
    (∀ p : P, dist a a + dist a b + dist a c ≤ dist p a + dist p b + dist p c) ↔
      2 * Real.pi / 3 ≤ ∠ b a c := by
  have hn := norm_normalize_vsub_add_sq (V := V) hb hc
  set z := NormedSpace.normalize (a -ᵥ b : V) + NormedSpace.normalize (a -ᵥ c : V) with hz
  have ht : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  rw [← Real.strictAntiOn_cos.le_iff_ge ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ht,
    cos_two_pi_over_three]
  trans ‖z‖ ≤ 1
  · constructor
    · intro hmin
      let f : ℝ → ℝ := fun t ↦ ‖z‖ * t + dist (t • -z +ᵥ a) b + dist (t • -z +ᵥ a) c
      have hm : IsMinOn f (Set.Ici 0) 0 := by
        intro t ht
        have h := hmin (t • -z +ᵥ a)
        rw [dist_vadd_left, norm_smul, norm_neg, Real.norm_of_nonneg ht, mul_comm] at h
        simpa [f] using h
      have hd : HasDerivAt f (‖z‖ + ⟪z, -z⟫) 0 := by
        conv in ⟪z, -z⟫ => rw [hz, inner_add_left, ← hz]
        rw [← add_assoc]
        exact ((hasDerivAt_const_mul _).fun_add (hasDerivAt_dist_smul_vadd hb _)).fun_add
          (hasDerivAt_dist_smul_vadd hc _)
      have hcone : (1 : ℝ) ∈ posTangentConeAt (Set.Ici 0) (0 : ℝ) :=
        one_mem_posTangentConeAt_iff_mem_closure.mpr (by simp)
      have h := hm.isLocalMinOn.hasFDerivWithinAt_nonneg
        hd.hasDerivWithinAt.hasFDerivWithinAt hcone
      have h' : 0 ≤ ‖z‖ - ‖z‖ ^ 2 := by
        simpa [sub_eq_add_neg, inner_neg_right, real_inner_self_eq_norm_sq] using h
      by_contra! hn
      nlinarith
    · intro hz' p
      have hd := real_inner_le_norm (-z) (p -ᵥ a)
      rw [inner_neg_left, norm_neg, hz, inner_add_left, ← hz] at hd
      rw [dist_self, dist_eq_norm_vsub V p a]
      linarith [dist_add_inner_normalize_le (V := V) hb p,
        dist_add_inner_normalize_le (V := V) hc p,
        mul_le_mul_of_nonneg_right hz' (norm_nonneg (p -ᵥ a : V))]
  · rw [← sq_le_one_iff₀ (norm_nonneg z), hn]
    constructor <;> intro h <;> linarith

private theorem mem_interior_of_normalize_balance (s : Triangle ℝ P) (p : P)
    (hn : ∀ i, p ≠ s.points i)
    (hb : NormedSpace.normalize (p -ᵥ s.points 0 : V) +
      NormedSpace.normalize (p -ᵥ s.points 1 : V) +
      NormedSpace.normalize (p -ᵥ s.points 2 : V) = 0) : p ∈ s.interior := by
  let r (i : Fin 3) := ‖(p -ᵥ s.points i : V)‖⁻¹
  have hr (i : Fin 3) : 0 < r i := inv_pos.mpr (norm_pos_iff.mpr (vsub_ne_zero.mpr (hn i)))
  let R := ∑ i, r i
  have hR : 0 < R := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  let w (i : Fin 3) := R⁻¹ * r i
  have hsum : ∑ i, w i = 1 := by
    unfold w
    rw [← Finset.mul_sum, inv_mul_cancel₀ hR.ne']
  have hbal : ∑ i, r i • (p -ᵥ s.points i : V) = 0 := by
    rw [Fin.sum_univ_three]
    exact hb
  have he : p = Finset.univ.affineCombination ℝ s.points w := by
    rw [← vsub_eq_zero_iff_eq,
      ← Finset.univ.sum_smul_const_vsub_eq_vsub_affineCombination w s.points p hsum]
    simp only [w, mul_smul, ← Finset.smul_sum, hbal, smul_zero]
  rw [he, s.affineCombination_mem_interior_iff hsum]
  intro i
  refine ⟨mul_pos (inv_pos.mpr hR) (hr i), (inv_mul_lt_one₀ hR).mpr ?_⟩
  obtain ⟨j, hji⟩ := exists_ne i
  exact Finset.single_lt_sum hji (Finset.mem_univ _) (Finset.mem_univ _) (hr j)
    fun k _ _ ↦ (hr k).le

/-- In a real Euclidean affine space, vertex `0` of a nondegenerate
triangle minimizes the sum of distances to the vertices exactly when its angle is at least
`2π/3`. At or above that threshold, every other point has strictly greater sum. -/
theorem vertexDistanceSum_first_lt_iff_angle_ge_two_pi_over_three (s : Triangle ℝ P) :
    (∀ p : P, p ≠ s.points 0 → s.vertexDistanceSum (s.points 0) < s.vertexDistanceSum p) ↔
      2 * Real.pi / 3 ≤ ∠ (s.points 1) (s.points 0) (s.points 2) := by
  have h01 := s.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := s.independent.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  rw [← vertex_minimum_angle_criterion (s.points 0) (s.points 1) (s.points 2) h01 h02]
  change (∀ p, p ≠ s.points 0 → s.vertexDistanceSum (s.points 0) < s.vertexDistanceSum p) ↔
    (∀ p, s.vertexDistanceSum (s.points 0) ≤ s.vertexDistanceSum p)
  constructor
  · intro h p
    by_cases hp : p = s.points 0
    · rw [hp]
    · exact (h p hp).le
  · intro ha p hp
    refine lt_of_le_of_ne (ha p) fun he ↦ hp ?_
    have hpmin : ∀ q, s.vertexDistanceSum p ≤ s.vertexDistanceSum q := fun q ↦ he ▸ ha q
    exact vertexDistanceSum_le_iff_minimizer_unique s hpmin ha

/-- If vertex `i` of a nondegenerate triangle minimizes the sum of distances to the vertices,
then for the other two vertices `j` and `k` (with `i`, `j`, `k` pairwise distinct) the angle
at vertex `i` is at least `2π/3`. -/
private theorem two_pi_over_three_le_angle_of_vertex_minimizer (s : Triangle ℝ P)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hmin : ∀ q, s.vertexDistanceSum (s.points i) ≤ s.vertexDistanceSum q) :
    2 * Real.pi / 3 ≤ ∠ (s.points j) (s.points i) (s.points k) := by
  have hsum (q : P) : s.vertexDistanceSum q =
      dist q (s.points i) + dist q (s.points j) + dist q (s.points k) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [vertexDistanceSum] <;> ring
  refine (vertex_minimum_angle_criterion _ _ _ (s.independent.injective.ne hij)
    (s.independent.injective.ne hik)).mp fun q ↦ ?_
  simpa only [hsum] using hmin q

/-- If every angle of a nondegenerate triangle in a two-dimensional real Euclidean affine
space is less than `2π/3`, the sum of distances to the vertices has a unique global minimizer.
The minimizer lies in the interior and the three angles at it between the vertex rays are
all `2π/3`. -/
theorem existsUnique_fermatTorricelli_of_angles_lt [Fact (Module.finrank ℝ V = 2)]
    (s : Triangle ℝ P)
    (h0 : ∠ (s.points 1) (s.points 0) (s.points 2) < 2 * Real.pi / 3)
    (h1 : ∠ (s.points 2) (s.points 1) (s.points 0) < 2 * Real.pi / 3)
    (h2 : ∠ (s.points 0) (s.points 2) (s.points 1) < 2 * Real.pi / 3) :
    ∃! p : P, (∀ q, s.vertexDistanceSum p ≤ s.vertexDistanceSum q) ∧ p ∈ s.interior ∧
      ∠ (s.points 0) p (s.points 1) = 2 * Real.pi / 3 ∧
      ∠ (s.points 1) p (s.points 2) = 2 * Real.pi / 3 ∧
      ∠ (s.points 2) p (s.points 0) = 2 * Real.pi / 3 := by
  let _ : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ
    (Fact.out : Module.finrank ℝ V = 2)
  obtain ⟨p, hp, hu⟩ := s.existsUnique_vertexDistanceSum_minimizer
  have hn0 : p ≠ s.points 0 := fun he ↦ not_le.mpr h0
    (two_pi_over_three_le_angle_of_vertex_minimizer s (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (he ▸ hp))
  have hn1 : p ≠ s.points 1 := fun he ↦ not_le.mpr h1
    (two_pi_over_three_le_angle_of_vertex_minimizer s (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide) (he ▸ hp))
  have hn2 : p ≠ s.points 2 := fun he ↦ not_le.mpr h2
    (two_pi_over_three_le_angle_of_vertex_minimizer s (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide) (he ▸ hp))
  have hn : ∀ i, p ≠ s.points i := by intro i; fin_cases i <;> assumption
  have hb := normalize_vsub_balance s p hn0 hn1 hn2 hp
  refine ⟨p, ⟨hp, mem_interior_of_normalize_balance s p hn hb,
    angle_eq_two_pi_over_three_of_balance hn0 hn1 hn2 hb,
    angle_eq_two_pi_over_three_of_balance hn1 hn2 hn0 ?_,
    angle_eq_two_pi_over_three_of_balance hn2 hn0 hn1 ?_⟩, fun q hq ↦ hu q hq.1⟩ <;>
  · rw [← hb]
    abel

end Affine.Simplex
