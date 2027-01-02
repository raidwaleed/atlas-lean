/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.FiberBundle.Basic
/-!
# The two sides of a locally flat hypersurface

A closed subset `K` of a simply connected, locally path connected space that is locally flat of
codimension one, meaning that near each of its points the pair is homeomorphic to `ℝⁿ` with a
coordinate hyperplane, is two-sided: there is a locally constant sign on the complement of `K` that
changes across `K` at every point.
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Topology.Annulus.Internal

-- On a simply connected, locally path connected space every locally constant `ℤˣ`-valued
-- `1`-cocycle is a coboundary.
private theorem exists_eq_mul_of_cocycle {B ι : Type*} [TopologicalSpace B] [SimplyConnectedSpace B]
    [LocallyPathConnectedSpace B] {U : ι → Set B} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i)
    {c : ι → ι → B → ℤˣ} (hc : ∀ i j, ContinuousOn (c i j) (U i ∩ U j))
    (hself : ∀ i, ∀ x ∈ U i, c i i x = 1)
    (hcomp : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, c j k x * c i j x = c i k x) :
    ∃ g : ι → B → ℤˣ, (∀ i, ContinuousOn (g i) (U i)) ∧
      ∀ i j, ∀ x ∈ U i ∩ U j, g j x = c i j x * g i x := by
  choose idx hidx using hcov
  let Z : FiberBundleCore ι B ℤˣ :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := idx
      mem_baseSet_at := hidx
      coordChange := fun i j x v => c i j x * v
      coordChange_self := fun i x hx v => by rw [hself i x hx, one_mul]
      continuousOn_coordChange := fun i j => by
        refine ContinuousOn.mul ((hc i j).comp continuousOn_fst fun p hp => hp.1) continuousOn_snd
      coordChange_comp := fun i j k x hx v => by rw [← mul_assoc, hcomp i j k x hx] }
  have hcovering : IsCoveringMap (Bundle.TotalSpace.proj : Z.TotalSpace → B) :=
    FiberBundle.isCoveringMap (F := ℤˣ) (E := Z.Fiber)
  obtain ⟨x₀⟩ : Nonempty B := inferInstance
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcovering.existsUnique_continuousMap_lifts (ContinuousMap.id B) x₀
    (⟨x₀, (1 : ℤˣ)⟩ : Z.TotalSpace) rfl
  have hF' : ∀ x, (F x).proj = x := fun x => congrFun hF x
  refine ⟨fun i x => ((Z.localTriv i) (F x)).2, fun i => ?_, fun i j x hx => ?_⟩
  · refine continuousOn_snd.comp (t := univ) (((Z.localTriv i).continuousOn.comp
      F.continuous.continuousOn fun x hx => ?_)) (mapsTo_univ _ _)
    rw [(Z.localTriv i).mem_source, ← FiberBundleCore.baseSet_at]
    change (F x).proj ∈ U i
    rwa [hF']
  · simp only [FiberBundleCore.localTriv_apply]
    have h1 := Z.coordChange_comp (Z.indexAt (F x).proj) i j (F x).proj
      ⟨⟨Z.mem_baseSet_at _, by rw [hF']; exact hx.1⟩, by rw [hF']; exact hx.2⟩ (F x).snd
    rw [← h1]
    change c i j (F x).proj * _ = c i j x * _
    rw [hF']

variable {B : Type*} [TopologicalSpace B] {n : ℕ} [NeZero n]

-- A flat chart of a set `K`: an open partial homeomorphism to `ℝⁿ` that maps the part of `K` in its
-- source onto the part of the coordinate hyperplane `x₀ = 0` in its target.
@[nolint docBlame]
def IsFlatChart (K : Set B) (h : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ h.source, x ∈ K ↔ h x 0 = 0

-- A flat chart maps the set to the hyperplane where the first coordinate vanishes.
theorem isFlatChart_iff {K : Set B} {h : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin n))} :
    IsFlatChart K h ↔ h '' (h.source ∩ K) = h.target ∩ {x | x 0 = 0} := by
  constructor
  · intro hK
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxK⟩, rfl⟩
      exact ⟨h.map_source hx, (hK x hx).1 hxK⟩
    · rintro ⟨hy, hy0⟩
      refine ⟨h.symm y, ⟨h.map_target hy, (hK _ (h.map_target hy)).2 ?_⟩, h.right_inv hy⟩
      rwa [h.right_inv hy]
  · intro hK x hx
    constructor
    · intro hxK
      exact ((hK.subset ⟨x, ⟨hx, hxK⟩, rfl⟩).2 : h x 0 = 0)
    · intro hx0
      obtain ⟨y, ⟨hy, hyK⟩, hxy⟩ := hK.superset ⟨h.map_source hx, hx0⟩
      rwa [← h.injOn hy hx hxy]

-- Near a point of `K` in the source of a flat chart, every map to a discrete space that is
-- continuous off `K` is constant on each of the two sides given by the chart.
private theorem IsFlatChart.eventually_eq_const {K : Set B}
    {h : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin n))} (hK : IsFlatChart K h) {x : B}
    (hx : x ∈ h.source) {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    {U : Set B} (hU : U ∈ 𝓝 x) {s : B → Y} (hs : ContinuousOn s (U \ K)) :
    ∃ a b : Y, ∀ᶠ y in 𝓝 x, (0 < h y 0 → s y = a) ∧ (h y 0 < 0 → s y = b) := by
  have h1 : h.target ∩ h.symm ⁻¹' U ∈ 𝓝 (h x) := by
    refine inter_mem (h.open_target.mem_nhds (h.map_source hx)) ?_
    refine (h.continuousAt_symm (h.map_source hx)).preimage_mem_nhds ?_
    rwa [h.left_inv hx]
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.1 h1
  -- each half of the ball has a connected preimage off `K`
  have key : ∀ T : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ T → (∀ z ∈ T, z 0 ≠ 0) →
      ∃ a : Y, ∀ y ∈ h.source, h y ∈ Metric.ball (h x) r → h y ∈ T → s y = a := by
    intro T hT hT0
    have h2 : IsPreconnected (h.symm '' (Metric.ball (h x) r ∩ T)) :=
      ((convex_ball _ _).inter hT).isPreconnected.image _
        (h.continuousOn_symm.mono fun z hz => (hr hz.1).1)
    have h3 : h.symm '' (Metric.ball (h x) r ∩ T) ⊆ U \ K := by
      rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
      refine ⟨(hr hz1).2, fun hzK => hT0 z hz2 ?_⟩
      have h4 := (hK _ (h.map_target (hr hz1).1)).1 hzK
      rwa [h.right_inv (hr hz1).1] at h4
    rcases (Metric.ball (h x) r ∩ T).eq_empty_or_nonempty with h4 | ⟨z, hz⟩
    · exact ⟨s x, fun y _ hy1 hy2 => (notMem_empty _ (h4.subset ⟨hy1, hy2⟩)).elim⟩
    · refine ⟨s (h.symm z), fun y hy hy1 hy2 => ?_⟩
      refine h2.constant (hs.mono h3) ⟨h y, ⟨hy1, hy2⟩, h.left_inv hy⟩ (mem_image_of_mem _ hz)
  obtain ⟨a, ha⟩ := key {z | 0 < z 0}
    (convex_halfSpace_gt (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl) 0) fun z hz =>
      (ne_of_gt hz : z 0 ≠ 0)
  obtain ⟨b, hb⟩ := key {z | z 0 < 0}
    (convex_halfSpace_lt (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl) 0) fun z hz =>
      (ne_of_lt hz : z 0 ≠ 0)
  refine ⟨a, b, ?_⟩
  filter_upwards [h.open_source.mem_nhds hx,
    (h.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds _ hr0)] with y hy1 hy2
  exact ⟨ha y hy1 hy2, hb y hy1 hy2⟩

-- In the source of a flat chart both sides of `K` are met in every neighbourhood of every point
-- of `K`.
private theorem IsFlatChart.exists_mem_side {K : Set B}
    {h : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin n))} (hK : IsFlatChart K h) {x : B}
    (hx : x ∈ h.source) (hxK : x ∈ K) {N : Set B} (hN : N ∈ 𝓝 x) :
    (∃ y ∈ N ∩ h.source, 0 < h y 0) ∧ ∃ y ∈ N ∩ h.source, h y 0 < 0 := by
  have h1 : h.target ∩ h.symm ⁻¹' N ∈ 𝓝 (h x) := by
    refine inter_mem (h.open_target.mem_nhds (h.map_source hx)) ?_
    refine (h.continuousAt_symm (h.map_source hx)).preimage_mem_nhds ?_
    rwa [h.left_inv hx]
  have h0 : h x 0 = 0 := (hK x hx).1 hxK
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, h x + t • EuclideanSpace.single 0 1 ∈ h.target ∩ h.symm ⁻¹' N := by
    have h3 : Continuous fun t : ℝ => h x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
      fun_prop
    have h4 := h3.tendsto 0
    rw [zero_smul, add_zero] at h4
    exact h4.eventually h1
  obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.1 h2
  have h5 : ∀ t : ℝ, |t| < ε → ∃ y ∈ N ∩ h.source, h y 0 = t := by
    intro t ht
    obtain ⟨h6, h7⟩ := hε (y := t) (by simpa using ht)
    refine ⟨h.symm (h x + t • EuclideanSpace.single 0 1), ⟨h7, h.map_target h6⟩, ?_⟩
    rw [h.right_inv h6]
    simp [h0]
  constructor
  · obtain ⟨y, hy, hy0⟩ := h5 (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    exact ⟨y, hy, by rw [hy0]; positivity⟩
  · obtain ⟨y, hy, hy0⟩ := h5 (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    exact ⟨y, hy, by rw [hy0]; linarith⟩

-- Two-sidedness. Let `K` be a closed subset of a simply connected, locally path connected space
-- such that every point of `K` lies in the source of a flat chart of `K`. Then there is a sign
-- on the complement of `K` that is locally constant and changes across `K`: near every point of
-- `K` in the source of a flat chart it takes one value where the first coordinate of the chart
-- is positive and the other value where it is negative.
theorem exists_side_function [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] {K : Set B}
    (hKc : IsClosed K) (hK : ∀ x ∈ K, ∃ h : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin n)),
      x ∈ h.source ∧ IsFlatChart K h) :
    ∃ s : B → ℤˣ, ContinuousOn s Kᶜ ∧
      ∀ h : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin n)), IsFlatChart K h →
        ∀ x ∈ h.source, x ∈ K → ∃ ε : ℤˣ, ∀ᶠ y in 𝓝 x,
          (0 < h y 0 → s y = ε) ∧ (h y 0 < 0 → s y = -ε) := by
  classical
  -- local signs that take both values near each point of `K`
  let P : Set B × (B → ℤˣ) → Prop := fun q => IsOpen q.1 ∧ ContinuousOn q.2 (q.1 \ K) ∧
    ∀ x ∈ q.1, x ∈ K → ∀ N ∈ 𝓝 x, ∀ ε : ℤˣ, ∃ y ∈ N \ K, q.2 y = ε
  let sgn : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin n)) → B → ℤˣ :=
    fun h y => if 0 < h y 0 then 1 else -1
  have hsgn : ∀ h, IsFlatChart K h → P (h.source, sgn h) := by
    intro h hh
    refine ⟨h.open_source, ?_, ?_⟩
    · rintro x ⟨hx, hxK⟩
      refine ContinuousAt.continuousWithinAt ?_
      have h0 : h x 0 ≠ 0 := fun h0 => hxK ((hh x hx).2 h0)
      have hcont : ContinuousAt (fun y => h y 0) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous.continuousAt.comp (h.continuousAt hx)
      rcases lt_or_gt_of_ne h0 with h1 | h1
      · refine (continuousAt_const (y := (-1 : ℤˣ))).congr ?_
        filter_upwards [hcont.eventually (gt_mem_nhds h1)] with y hy
        exact (ite_eq_right (not_lt.2 hy.le)).symm
      · refine (continuousAt_const (y := (1 : ℤˣ))).congr ?_
        filter_upwards [hcont.eventually (lt_mem_nhds h1)] with y hy
        exact (ite_eq_left hy).symm
    · intro x hx hxK N hN ε
      obtain ⟨⟨y, hy, hy0⟩, z, hz, hz0⟩ := hh.exists_mem_side hx hxK hN
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨y, ⟨hy.1, fun hyK => hy0.ne' ((hh y hy.2).1 hyK)⟩, ite_eq_left hy0⟩
      · exact ⟨z, ⟨hz.1, fun hzK => hz0.ne ((hh z hz.2).1 hzK)⟩, ite_eq_right (not_lt.2 hz0.le)⟩
  -- a point off `K`
  have hone : P (Kᶜ, fun _ => 1) :=
    ⟨hKc.isOpen_compl, continuousOn_const, fun x hx hxK => absurd hxK hx⟩
  have hcov : ∀ x, ∃ i : Subtype P, x ∈ i.1.1 := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨h, hxh, hh⟩ := hK x hx
      exact ⟨⟨_, hsgn h hh⟩, hxh⟩
    · exact ⟨⟨_, hone⟩, hx⟩
  have hdense : ∀ x : B, (𝓝[Kᶜ] x).NeBot := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨h, hxh, hh⟩ := hK x hx
      rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
      intro N hN
      obtain ⟨⟨y, hy, hy0⟩, -⟩ := hh.exists_mem_side hxh hx hN
      exact ⟨y, hy.1, fun hyK => hy0.ne' ((hh y hy.2).1 hyK)⟩
    · rw [hKc.isOpen_compl.nhdsWithin_eq hx]
      infer_instance
  -- the transition signs
  have hc : ∀ (i j : Subtype P) (x : B), x ∈ i.1.1 ∩ j.1.1 → ∃ ε : ℤˣ,
      ∀ᶠ y in 𝓝[Kᶜ] x, i.1.2 y * j.1.2 y = ε := by
    rintro ⟨⟨Ui, si⟩, hUi, hsi, hi⟩ ⟨⟨Uj, sj⟩, hUj, hsj, hj⟩ x ⟨hxi, hxj⟩
    simp only at hxi hxj hi hj hsi hsj ⊢
    by_cases hx : x ∈ K
    · obtain ⟨h, hxh, hh⟩ := hK x hx
      obtain ⟨a, b, hab⟩ := hh.eventually_eq_const hxh (hUi.mem_nhds hxi) hsi
      obtain ⟨a', b', hab'⟩ := hh.eventually_eq_const hxh (hUj.mem_nhds hxj) hsj
      have hne : ∀ (s : B → ℤˣ) (a b : ℤˣ), (∀ᶠ y in 𝓝 x, (0 < h y 0 → s y = a) ∧
          (h y 0 < 0 → s y = b)) → (∀ N ∈ 𝓝 x, ∀ ε : ℤˣ, ∃ y ∈ N \ K, s y = ε) → b = -a := by
        intro s a b hs hs'
        obtain ⟨y, ⟨⟨hy1, hy1'⟩, hyK⟩, hy2⟩ := hs' _ (inter_mem hs (h.open_source.mem_nhds hxh))
          (-a)
        have hy0 : h y 0 ≠ 0 := fun h0 => hyK ((hh y hy1').2 h0)
        rcases lt_or_gt_of_ne hy0 with h1 | h1
        · rw [← hy1.2 h1, hy2]
        · exact absurd ((hy1.1 h1).symm.trans hy2) ((by decide : ∀ a : ℤˣ, a ≠ -a) a)
      have hb := hne si a b hab (hi x hxi hx)
      have hb' := hne sj a' b' hab' (hj x hxj hx)
      refine ⟨a * a', ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hab, mem_nhdsWithin_of_mem_nhds hab',
        mem_nhdsWithin_of_mem_nhds (h.open_source.mem_nhds hxh), self_mem_nhdsWithin]
        with y hy hy' hyh hyK
      have hy0 : h y 0 ≠ 0 := fun h0 => hyK ((hh y hyh).2 h0)
      rcases lt_or_gt_of_ne hy0 with h1 | h1
      · rw [hy.2 h1, hy'.2 h1, hb, hb', neg_mul_neg]
      · rw [hy.1 h1, hy'.1 h1]
    · have h1 : ContinuousAt (fun y => si y * sj y) x :=
        ((hsi x ⟨hxi, hx⟩).continuousAt ((hUi.sdiff hKc).mem_nhds ⟨hxi, hx⟩)).mul
          ((hsj x ⟨hxj, hx⟩).continuousAt ((hUj.sdiff hKc).mem_nhds ⟨hxj, hx⟩))
      refine ⟨si x * sj x, mem_nhdsWithin_of_mem_nhds ?_⟩
      exact h1.preimage_mem_nhds ((isOpen_discrete {si x * sj x}).mem_nhds rfl)
  choose! c hc using hc
  have huniq : ∀ (x : B) (f : B → ℤˣ) (ε ε' : ℤˣ), (∀ᶠ y in 𝓝[Kᶜ] x, f y = ε) →
      (∀ᶠ y in 𝓝[Kᶜ] x, f y = ε') → ε = ε' := by
    intro x f ε ε' h1 h2
    have := hdense x
    obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
    exact hy1.symm.trans hy2
  -- continuity of the transition signs
  have hccont : ∀ i j : Subtype P, ContinuousOn (c i j) (i.1.1 ∩ j.1.1) := by
    intro i j x hx
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := c i j x)).congr ?_
    have h2 : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝[Kᶜ] y, i.1.2 z * j.1.2 z = c i j x := by
      have h3 := hc i j x hx
      rw [eventually_nhdsWithin_iff] at h3
      filter_upwards [eventually_eventually_nhds.2 h3] with y hy
      rwa [eventually_nhdsWithin_iff]
    filter_upwards [h2, (i.2.1.inter j.2.1).mem_nhds hx] with y hy hy'
    exact huniq y _ _ _ hy (hc i j y hy')
  have hcself : ∀ i : Subtype P, ∀ x ∈ i.1.1, c i i x = 1 := by
    intro i x hx
    refine huniq x _ _ _ (hc i i x ⟨hx, hx⟩) ?_
    exact Eventually.of_forall fun y => Int.units_mul_self _
  have hccomp : ∀ i j k : Subtype P, ∀ x ∈ i.1.1 ∩ j.1.1 ∩ k.1.1,
      c j k x * c i j x = c i k x := by
    intro i j k x hx
    refine huniq x (fun y => i.1.2 y * k.1.2 y) _ _ ?_ (hc i k x ⟨hx.1.1, hx.2⟩)
    filter_upwards [hc i j x hx.1, hc j k x ⟨hx.1.2, hx.2⟩] with y h1 h2
    rw [← h1, ← h2]
    have h3 : j.1.2 y * j.1.2 y = 1 := Int.units_mul_self _
    calc i.1.2 y * k.1.2 y = (j.1.2 y * j.1.2 y) * (i.1.2 y * k.1.2 y) := by rw [h3, one_mul]
      _ = _ := by ac_rfl
  obtain ⟨g, hg, hgc⟩ := exists_eq_mul_of_cocycle (U := fun i : Subtype P => i.1.1)
    (fun i => i.2.1) hcov hccont hcself hccomp
  · -- the global sign
    choose idx hidx using hcov
    have hs : ∀ (i : Subtype P), ∀ x ∈ i.1.1, x ∉ K →
        g (idx x) x * (idx x).1.2 x = g i x * i.1.2 x := by
      intro i x hx hxK
      rw [hgc i (idx x) x ⟨hx, hidx x⟩]
      have h1 : c i (idx x) x = i.1.2 x * (idx x).1.2 x := by
        have h2 := hc i (idx x) x ⟨hx, hidx x⟩
        exact (h2.self_of_nhdsWithin hxK).symm
      rw [h1]
      have h3 : ((idx x).1.2 x) * ((idx x).1.2 x) = 1 := Int.units_mul_self _
      calc i.1.2 x * (idx x).1.2 x * g i x * (idx x).1.2 x
          = g i x * i.1.2 x * ((idx x).1.2 x * (idx x).1.2 x) := by ac_rfl
        _ = _ := by rw [h3, mul_one]
    refine ⟨fun x => g (idx x) x * (idx x).1.2 x, ?_, ?_⟩
    · intro x hxK
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun y => g (idx x) y * (idx x).1.2 y) x :=
        ((hg (idx x) x (hidx x)).continuousAt ((idx x).2.1.mem_nhds (hidx x))).mul
          (((idx x).2.2.1 x ⟨hidx x, hxK⟩).continuousAt
            (((idx x).2.1.sdiff hKc).mem_nhds ⟨hidx x, hxK⟩))
      refine h1.congr ?_
      filter_upwards [((idx x).2.1.sdiff hKc).mem_nhds ⟨hidx x, hxK⟩] with y hy
      exact (hs (idx x) y hy.1 hy.2).symm
    · intro h hh x hx hxK
      set i : Subtype P := ⟨_, hsgn h hh⟩
      have h1 : ∀ᶠ y in 𝓝 x, g i y = g i x :=
        ((hg i x hx).continuousAt (h.open_source.mem_nhds hx)).preimage_mem_nhds
          ((isOpen_discrete {g i x}).mem_nhds rfl)
      refine ⟨g i x, ?_⟩
      filter_upwards [h1, h.open_source.mem_nhds hx] with y hy1 hy2
      constructor
      · intro hy0
        have hyK : y ∉ K := fun hyK => hy0.ne' ((hh y hy2).1 hyK)
        rw [hs i y hy2 hyK, hy1]
        change g i x * (if 0 < h y 0 then 1 else -1) = _
        rw [ite_eq_left hy0, mul_one]
      · intro hy0
        have hyK : y ∉ K := fun hyK => hy0.ne ((hh y hy2).1 hyK)
        rw [hs i y hy2 hyK, hy1]
        change g i x * (if 0 < h y 0 then 1 else -1) = _
        rw [ite_eq_right (not_lt.2 hy0.le), mul_neg, mul_one]

end MathlibExt.Topology.Annulus.Internal
