/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LebesgueUniversalCoveringConstant
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.MetricSpace.Closeds
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea
import MathlibExt.Geometry.LebesgueUniversalCoveringHansen

/-!
# Existence of a minimal universal convex cover

This module defines the statement `elekes1994MinimalCoverExists`, that some universal convex
cover has area equal to Lebesgue's universal covering constant, and proves it as
`elekes1994MinimalCoverExists_holds`.

## Proof

The constant is finite by Hansen's upper bound, so there are universal convex covers $\Omega_n$
of area less than the constant plus $1/(n+1)$. Each contains a closed disk of radius $1/2$;
translate it so that this disk is centred at the origin. A point $p$ of such a cover spans,
with two antipodal points of the disk, a triangle of area $\lvert p_1 \rvert / 2$ or
$\lvert p_2 \rvert / 2$, so all the covers lie in one closed ball. Their closures are compact
universal convex covers of no larger area, since the frontier of a convex set is Lebesgue-null.

The nonempty compact subsets of a closed ball form a compact space for the Hausdorff distance
(the Blaschke selection theorem, in the form used here), so a subsequence converges to a
nonempty compact set $L$. A Hausdorff limit of convex sets is convex. For a nonempty convex set
$K$ of diameter $1$, the isometries placing $K$ in the covers send each point of the plane into a
bounded set, so they converge pointwise along a nonprincipal ultrafilter, to an isometry placing
$K$ in $L$. Finally, a compact convex set containing the closed disk of radius $1/2$ about the
origin contains its closed $\delta$-neighbourhood after scaling by $1 + 2 \delta$, so the area
of $L$ is at most $(1 + 2 \delta_n)^2$ times the area of the $n$-th cover, where $\delta_n \to 0$
is the Hausdorff distance. Hence the area of $L$ is at most the constant, and it is at least the
constant because $L$ is a universal convex cover.

## References

* György Elekes, Generalized breadths, circular Cantor sets, and the least area UCC, Discrete
  Comput. Geom. 12 (1994), 439–449, DOI 10.1007/BF02574391.
-/

open MeasureTheory Metric Set Filter Topology TopologicalSpace Pointwise

namespace MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

/-! ## Homotheties -/

/-- A compact convex set containing the closed disk of radius `1 / 2` about the origin contains
its closed `δ`-neighbourhood, for `δ ≥ 0`, after scaling by `1 + 2 * δ`. -/
private theorem cthickening_subset_smul {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hball : closedBall (0 : Plane) (1 / 2) ⊆ K) {δ : ℝ} (hδ : 0 ≤ δ) :
    cthickening δ K ⊆ (1 + 2 * δ) • K := by
  rw [← hK.add_closedBall_zero hδ, hconv.add_smul zero_le_one (by positivity), one_smul,
    show closedBall (0 : Plane) δ = (2 * δ) • closedBall 0 (1 / 2) by
      rw [smul_closedBall _ _ (by norm_num), smul_zero, Real.norm_of_nonneg (by positivity)]
      ring_nf]
  gcongr

/-- Scaling a planar set by `t` multiplies its area by `t ^ 2`. -/
private theorem planarArea_smul (t : ℝ) (S : Set Plane) :
    planarArea (t • S) = ENNReal.ofReal (|t| ^ 2) * planarArea S := by
  rw [planarArea, planarArea, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_pow]

/-! ## Bounded normalization -/

/-- The closed disk of radius `1 / 2` about the origin is a nonempty convex set of diameter `1`. -/
private theorem isUnitDiameterConvexSet_closedBall_half :
    IsUnitDiameterConvexSet (closedBall (0 : Plane) (1 / 2)) := by
  refine ⟨nonempty_closedBall.2 (by norm_num), convex_closedBall _ _, ?_⟩
  rw [diam_closedBall_eq _ (by norm_num)]
  norm_num

/-- The triangle spanned by a point of a convex set and two points of a closed disk of radius
`1 / 2` inside it has area at most any bound on the area of the set. -/
private theorem triangle_bound {Ω : Set Plane} (hΩ : Convex ℝ Ω)
    (hball : closedBall (0 : Plane) (1 / 2) ⊆ Ω) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : planarArea Ω ≤ ENNReal.ofReal M) {a b p : Plane} (ha : ‖a‖ ≤ 1 / 2) (hb : ‖b‖ ≤ 1 / 2)
    (hp : p ∈ Ω) :
    |(b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0| / 2 ≤ M := by
  rw [← toReal_volume_convexHull_triangle]
  apply ENNReal.toReal_le_of_le_ofReal hM0
  refine le_trans (measure_mono (convexHull_min ?_ hΩ)) hM
  simp only [insert_subset_iff, singleton_subset_iff]
  exact ⟨hball (mem_closedBall_zero_iff.2 ha), hball (mem_closedBall_zero_iff.2 hb), hp⟩

/-- A point with coordinates `x, y` and `x ^ 2 + y ^ 2 ≤ 1 / 4` has norm at most `1 / 2`. -/
private theorem norm_pt_le {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1 / 4) : ‖!₂[x, y]‖ ≤ 1 / 2 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  simpa [Fin.sum_univ_two] using h.trans_eq (by norm_num)

/-- A convex set of area at most `M` containing the closed disk of radius `1 / 2` about the
origin lies in the closed ball of radius `3 * M` about the origin. -/
private theorem norm_le_of_mem {Ω : Set Plane} (hΩ : Convex ℝ Ω)
    (hball : closedBall (0 : Plane) (1 / 2) ⊆ Ω) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : planarArea Ω ≤ ENNReal.ofReal M) {p : Plane} (hp : p ∈ Ω) : ‖p‖ ≤ 3 * M := by
  have h1 := triangle_bound hΩ hball hM0 hM (a := !₂[1 / 2, 0]) (b := !₂[-1 / 2, 0])
    (norm_pt_le (by norm_num)) (norm_pt_le (by norm_num)) hp
  have h0 := triangle_bound hΩ hball hM0 hM (a := !₂[0, 1 / 2]) (b := !₂[0, -1 / 2])
    (norm_pt_le (by norm_num)) (norm_pt_le (by norm_num)) hp
  norm_num at h0 h1
  have hsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have e0 := abs_le.1 (show |p 0| ≤ 2 * M by linarith)
  have e1 := abs_le.1 (show |p 1| ≤ 2 * M by linarith)
  nlinarith [norm_nonneg p]

/-- A universal convex cover of area at most `M` has a translate whose closure is a compact
universal convex cover containing the closed disk of radius `1 / 2` about the origin, contained
in the closed ball of radius `3 * M` about the origin, and of no larger area. -/
private theorem exists_compact_cover {Ω : Set Plane} (hΩ : IsUniversalConvexCover Ω) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : planarArea Ω ≤ ENNReal.ofReal M) :
    ∃ K : Set Plane, IsUniversalConvexCover K ∧ IsCompact K ∧ Convex ℝ K ∧
      closedBall (0 : Plane) (1 / 2) ⊆ K ∧ K ⊆ closedBall 0 (3 * M) ∧
      planarArea K ≤ planarArea Ω := by
  obtain ⟨e, he⟩ := hΩ.2.2 _ isUnitDiameterConvexSet_closedBall_half
  rw [IsometryEquiv.image_closedBall] at he
  set x := e 0
  set Ω' := (fun y => x + y) ⁻¹' Ω
  have hconv : Convex ℝ Ω' := hΩ.2.1.translate_preimage_right x
  have hball : closedBall (0 : Plane) (1 / 2) ⊆ Ω' := fun y hy =>
    he (by simpa [dist_eq_norm] using hy)
  have harea : planarArea Ω' = planarArea Ω := measure_preimage_add volume x Ω
  have hbdd : Ω' ⊆ closedBall 0 (3 * M) := fun p hp =>
    mem_closedBall_zero_iff.2 (norm_le_of_mem hconv hball hM0 (harea ▸ hM) hp)
  refine ⟨closure Ω', ⟨(nonempty_closedBall.2 (by norm_num)).mono (hball.trans subset_closure),
    hconv.closure, fun S hS => ?_⟩, isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_closedBall.subset (closure_minimal hbdd isClosed_closedBall)), hconv.closure,
    hball.trans subset_closure, closure_minimal hbdd isClosed_closedBall, ?_⟩
  · obtain ⟨f, hf⟩ := hΩ.2.2 S hS
    refine ⟨f.trans (IsometryEquiv.addLeft (-x)), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    apply subset_closure
    change x + (-x + f s) ∈ Ω
    rw [add_neg_cancel_left]
    exact hf ⟨s, hs, rfl⟩
  · exact ((measure_closure_of_null_frontier (hconv.addHaar_frontier volume)).trans harea).le

/-! ## Hausdorff limits -/

/-- **Selection of a limit cover.** A sequence of compact universal convex covers in a fixed
closed ball has a subsequence converging in the Hausdorff distance to a universal convex
cover `L`; `L` lies in the closed `δ n`-neighbourhood of the `n`-th term of the subsequence,
where `δ n` tends to `0`. -/
private theorem exists_limit_cover {R : ℝ} (K : ℕ → Set Plane)
    (hK : ∀ n, IsUniversalConvexCover (K n)) (hc : ∀ n, IsCompact (K n))
    (hsub : ∀ n, K n ⊆ closedBall 0 R) :
    ∃ L : Set Plane, IsUniversalConvexCover L ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
        ∀ n, L ⊆ cthickening (δ n) (K (φ n)) := by
  obtain ⟨L, -, φ, hφ, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall (0 : Plane) R)).tendsto_subseq
      (x := fun n => ⟨⟨K n, hc n⟩, (hK n).1⟩) hsub
  have hδ := tendsto_iff_dist_tendsto_zero.1 hlim
  set δ : ℕ → ℝ := fun n => dist _ L
  have hfin : ∀ n, hausdorffEDist (K n) L ≠ ⊤ := fun n =>
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hK n).1 L.nonempty (hc n).isBounded
      L.isCompact.isBounded
  have hLK : ∀ n, (L : Set Plane) ⊆ cthickening (δ n) (K (φ n)) := fun n z hz => by
    rw [mem_cthickening_iff]
    calc infEDist z (K (φ n)) ≤ hausdorffEDist L (K (φ n)) := infEDist_le_hausdorffEDist_of_mem hz
      _ = hausdorffEDist (K (φ n)) L := hausdorffEDist_comm
      _ = ENNReal.ofReal (δ n) := (ENNReal.ofReal_toReal (hfin _)).symm
  -- A limit of points of the sets `K (φ n)` lies in `L`.
  have hmem : ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop → ∀ (w : ℕ → Plane) (z : Plane),
      (∀ n, w n ∈ K (φ n)) → Tendsto w l (𝓝 z) → z ∈ (L : Set Plane) := fun l _ hl w z hw hz =>
    (L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).2 <| le_antisymm
      (le_of_tendsto_of_tendsto' (((continuous_infDist_pt _).tendsto z).comp hz) (hδ.mono_left hl)
        fun n => infDist_le_hausdorffDist_of_mem (hw n) (hfin _)) infDist_nonneg
  refine ⟨L, ⟨L.nonempty, fun x hx y hy a b ha hb hab => ?_, fun S hS => ?_⟩, φ, hφ, δ,
    fun n => dist_nonneg, hδ, hLK⟩
  · have h : ∀ n, ∃ w ∈ K (φ n), dist (a • x + b • y) w ≤ δ n := fun n => by
      have hz := (hK (φ n)).2.1.cthickening (δ n) (hLK n hx) (hLK n hy) ha hb hab
      rw [(hc _).cthickening_eq_biUnion_closedBall dist_nonneg] at hz
      obtain ⟨w, hw, hd⟩ := mem_iUnion₂.1 hz
      exact ⟨w, hw, hd⟩
    choose w hw hd using h
    exact hmem atTop le_rfl w _ hw (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_comm _ (w n) ▸ hd n) hδ))
  · obtain ⟨s₀, hs₀⟩ := hS.1
    choose e he using fun n => (hK (φ n)).2.2 S hS
    -- The isometries converge pointwise along a nonprincipal ultrafilter, to an isometry.
    have hlim' : ∀ x, ∃ y, Tendsto (fun n => e n x) (hyperfilter ℕ) (𝓝 y) := fun x => by
      obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : Plane) (dist x s₀ + R)).ultrafilter_le_nhds'
        ((hyperfilter ℕ).map fun n => e n x) (Ultrafilter.mem_map.2 <| univ_mem' fun n => by
          have h := mem_closedBall.1 (hsub _ (he n ⟨s₀, hs₀, rfl⟩))
          exact (dist_triangle _ (e n s₀) _).trans (by rw [(e n).dist_eq]; gcongr))
      exact ⟨y, hy⟩
    choose f hf using hlim'
    have hfi : Isometry f := Isometry.of_dist_eq fun x y =>
      tendsto_nhds_unique ((hf x).dist (hf y)) (by simp [(e _).dist_eq])
    refine ⟨(hfi.affineIsometryOfStrictConvexSpace.toAffineIsometryEquiv rfl).toIsometryEquiv, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hmem _ Nat.hyperfilter_le_atTop _ _ (fun n => he n ⟨s, hs, rfl⟩) (hf s)

@[expose] public noncomputable section

/-- **Statement of the existence of a minimal universal convex cover.** This proposition states
that some nonempty convex set $\Omega$ in the Euclidean plane $\mathbb{R}^2$ is a universal convex
cover, that is, for every nonempty convex set $K \subseteq \mathbb{R}^2$ of diameter $1$ some
isometry $e$ of the plane onto itself satisfies $e(K) \subseteq \Omega$, and that the area (planar
Lebesgue measure) of $\Omega$ equals the Lebesgue universal covering constant, the infimum of the
areas of all universal convex covers.

The existence of such a cover follows from the Blaschke selection theorem. -/
def elekes1994MinimalCoverExists : Prop :=
  ∃ Ω : Set Plane,
    IsUniversalConvexCover Ω ∧
      planarArea Ω = lebesgueUniversalCoveringConstant

/-- **Existence of a minimal universal cover.** There is a universal convex cover $\Omega$ (a
nonempty convex planar set containing a congruent copy of every nonempty convex planar set of
diameter $1$) whose Lebesgue area equals the Lebesgue universal covering constant, the infimum of
the areas of all universal convex covers.

Source: Elekes, Generalized breadths, circular Cantor sets, and the least area UCC (1994). -/
public theorem elekes1994MinimalCoverExists_holds : elekes1994MinimalCoverExists := by
  set c := lebesgueUniversalCoveringConstant
  have hc : c ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hansen1992CorrectedBBG2015UpperBound_holds
  have hseq : ∀ n : ℕ, ∃ Ω, IsUniversalConvexCover Ω ∧
      planarArea Ω < c + ENNReal.ofReal (1 / (n + 1)) := fun n => by
    have h : c < c + ENNReal.ofReal (1 / (n + 1)) :=
      ENNReal.lt_add_right hc (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨a, ⟨Ω, hΩ, rfl⟩, ha⟩ := sInf_lt_iff.1 h
    exact ⟨Ω, hΩ, ha⟩
  choose Ω hΩ hΩa using hseq
  have hM0 : 0 ≤ c.toReal + 1 := by positivity
  have hM : ∀ n, planarArea (Ω n) ≤ ENNReal.ofReal (c.toReal + 1) := fun n => by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hc]
    refine (hΩa n).le.trans ?_
    gcongr
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  choose K hKcov hKc hKconv hKball hKsub hKarea using fun n =>
    exists_compact_cover (hΩ n) hM0 (hM n)
  obtain ⟨L, hL, φ, hφ, δ, hδ0, hδ, hLsub⟩ := exists_limit_cover K hKcov hKc hKsub
  refine ⟨L, hL, le_antisymm ?_ (sInf_le ⟨L, hL, rfl⟩)⟩
  have hbound : ∀ n : ℕ, planarArea L ≤
      ENNReal.ofReal ((1 + 2 * δ n) ^ 2 * (c.toReal + 1 / (n + 1))) := fun n => by
    have hn : (1 : ℝ) / (φ n + 1) ≤ 1 / (n + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (hφ.id_le n) 1)
    calc planarArea L ≤ planarArea ((1 + 2 * δ n) • K (φ n)) :=
          measure_mono ((hLsub n).trans
            (cthickening_subset_smul (hKc _) (hKconv _) (hKball _) (hδ0 n)))
      _ = ENNReal.ofReal ((1 + 2 * δ n) ^ 2) * planarArea (K (φ n)) := by
          rw [planarArea_smul, abs_of_pos (by linarith [hδ0 n])]
      _ ≤ ENNReal.ofReal ((1 + 2 * δ n) ^ 2) * (c + ENNReal.ofReal (1 / (n + 1))) := by
          gcongr
          refine (hKarea _).trans ((hΩa _).le.trans ?_)
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg
            (by positivity), ENNReal.ofReal_toReal hc]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 + 2 * δ n) ^ 2 * (c.toReal + 1 / (n + 1))))
      atTop (𝓝 c) := by
    conv => enter [3, 1]; rw [← ENNReal.ofReal_toReal hc]
    apply ENNReal.tendsto_ofReal
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hc' : Tendsto (fun _ : ℕ => c.toReal) atTop (𝓝 c.toReal) := tendsto_const_nhds
    simpa using ((h1.add (hδ.const_mul 2)).pow 2).mul
      (hc'.add tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ge_of_tendsto' hlim hbound

end

end MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted
