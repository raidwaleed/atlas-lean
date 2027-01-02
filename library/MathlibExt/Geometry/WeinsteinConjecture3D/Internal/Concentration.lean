/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sequences

/-!
# Periodic orbits from concentrating sets of bounded mass

Let `φ` be a continuous flow on a Hausdorff space. A point whose orbit segments of a fixed length
`τ` all carry at least a fixed amount of mass, for a sequence of measures of bounded total mass,
is a periodic point: disjoint orbit segments have disjoint neighbourhoods, so there are only
finitely many of them.

On a compact metrizable space it is enough to find nonempty closed sets `Z n` that the flow almost
preserves, and near which every orbit segment of length `τ` carries mass bounded below.
-/

@[expose] public section

open Filter Set Function MeasureTheory
open scoped Topology ENNReal

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

/- Finitely many pairwise disjoint compact subsets of a Hausdorff space have pairwise disjoint
open neighbourhoods. -/
private theorem exists_pairwise_disjoint_isOpen
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    (S : ι → Set X) (hS : ∀ i, IsCompact (S i)) (hd : Pairwise (Disjoint on S)) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, S i ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  classical
  have h : ∀ i j, ∃ P Q : Set X, IsOpen P ∧ IsOpen Q ∧ S i ⊆ P ∧ S j ⊆ Q ∧
      (i ≠ j → Disjoint P Q) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h ↦ absurd hij h⟩
    · obtain ⟨P, Q, hP, hQ, hSP, hSQ, hPQ⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hS i) (hS j) (hd hij)
      exact ⟨P, Q, hP, hQ, hSP, hSQ, fun _ ↦ hPQ⟩
  choose P Q hP hQ hSP hSQ hPQ using h
  refine ⟨fun i ↦ ⋂ j, (P i j ∩ Q j i), fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · exact isOpen_iInter_of_finite fun j ↦ (hP i j).inter (hQ j i)
  · exact subset_iInter fun j ↦ subset_inter (hSP i j) (hSQ j i)
  · refine (hPQ i j hij).mono ?_ ?_
    · exact (iInter_subset _ j).trans inter_subset_left
    · exact (iInter_subset _ i).trans inter_subset_right

/- **Finite mass forces periodicity.** Suppose every segment `φ_{[s, s+τ]}(x)`, `s ≥ 0`, of the
forward orbit of `x` has the property that all its open neighbourhoods have mass at least `c > 0`
for all but finitely many of the measures `μ n`, whose total masses are bounded. Then `x` is a
periodic point. -/
private theorem exists_periodic_of_mass_le {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (φ : Flow ℝ X) {τ : ℝ} (hτ : 0 < τ)
    {c C : ℝ≥0∞} (hc : c ≠ 0) (hC : C ≠ ∞) (μ : ℕ → Measure X) (hμ : ∀ n, μ n univ ≤ C) {x : X}
    (hconc : ∀ s : ℝ, 0 ≤ s → ∀ U : Set X, IsOpen U → (∀ t ∈ Icc 0 τ, φ (s + t) x ∈ U) →
      ∀ᶠ n in atTop, c ≤ μ n U) :
    ∃ T : ℝ, 0 < T ∧ φ T x = x := by
  by_contra! hcon
  have hinj : ∀ a b : ℝ, a < b → φ a x ≠ φ b x := by
    intro a b hab h
    refine hcon (b - a) (by linarith) ?_
    have h1 : φ (-a) (φ b x) = φ (-a) (φ a x) := by rw [h]
    rw [← Flow.map_add, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at h1
    rw [← h1]
    congr 1
    ring
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hc hC
  let S : Fin N → Set X := fun i ↦ (fun t ↦ φ t x) '' Icc (2 * i * τ) (2 * i * τ + τ)
  have hcont : Continuous fun t : ℝ ↦ φ t x := φ.cont'.comp (continuous_id.prodMk continuous_const)
  have hS : ∀ i, IsCompact (S i) := fun i ↦ isCompact_Icc.image hcont
  have hlt : ∀ i j : Fin N, i < j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro y ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    refine hinj a b ?_ hab.symm
    have h1 := ha.2
    have h2 := hb.1
    nlinarith
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  obtain ⟨U, hUo, hSU, hUd⟩ := exists_pairwise_disjoint_isOpen S hS hd
  have hev : ∀ᶠ n in atTop, ∀ i, c ≤ μ n (U i) := by
    refine eventually_all.2 fun i ↦ ?_
    refine hconc (2 * i * τ) (by positivity) (U i) (hUo i) fun t ht ↦ hSU i ⟨2 * i * τ + t, ?_, rfl⟩
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨n, hn⟩ := hev.exists
  have h1 : (N : ℝ≥0∞) * c ≤ C := by
    calc (N : ℝ≥0∞) * c = ∑ _i : Fin N, c := by simp
      _ ≤ ∑ i, μ n (U i) := Finset.sum_le_sum fun i _ ↦ hn i
      _ = μ n (⋃ i, U i) := by
          rw [measure_iUnion hUd fun i ↦ (hUo i).measurableSet, tsum_fintype]
      _ ≤ μ n univ := measure_mono (subset_univ _)
      _ ≤ C := hμ n
  exact absurd h1 (not_le.2 hN)

/- **Concentration forces a periodic orbit.** Let `φ` be a continuous flow on a compact
metrizable space, `μ n` measures of bounded total mass and `Z n ⊆ Z' n` sets, `Z n` closed and
nonempty, such that
* for `0 ≤ t ≤ τ` the flow maps `Z n` into `Z' n`, for all large `n`;
* near `Z' n` there are points of `Z n`: for every point `x` and neighbourhood `O` of `x` there is
  a neighbourhood `O'` of `x` such that, for all large `n`, if `Z' n` meets `O'` then `Z n`
  meets `O`;
* mass is bounded below along orbit segments: if `U` is an open neighbourhood of
  `φ_{[0, τ]}(x)`, then for some neighbourhood `V` of `x` and all large `n`, if `Z n` meets `V`
  then `μ n U ≥ c`.
Then the flow has a periodic orbit. -/
theorem exists_periodic_of_concentration {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (φ : Flow ℝ X) {τ : ℝ} (hτ : 0 < τ)
    {c C : ℝ≥0∞} (hc : c ≠ 0) (hC : C ≠ ∞) (μ : ℕ → Measure X) (hμ : ∀ n, μ n univ ≤ C)
    (Z Z' : ℕ → Set X) (hZc : ∀ n, IsClosed (Z n)) (hZ : ∀ n, (Z n).Nonempty)
    (hflow : ∀ᶠ n in atTop, ∀ z ∈ Z n, ∀ t ∈ Icc 0 τ, φ t z ∈ Z' n)
    (hprop : ∀ (x : X), ∀ O ∈ 𝓝 x, ∃ O' ∈ 𝓝 x, ∀ᶠ n in atTop,
      (Z' n ∩ O').Nonempty → (Z n ∩ O).Nonempty)
    (hconc : ∀ (x : X) (U : Set X), IsOpen U → (∀ t ∈ Icc 0 τ, φ t x ∈ U) →
      ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, (Z n ∩ V).Nonempty → c ≤ μ n U) :
    ∃ x : X, ∃ T : ℝ, 0 < T ∧ φ T x = x := by
  classical
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let K : ℕ → TopologicalSpace.NonemptyCompacts X := fun n ↦
    ⟨⟨Z n, (hZc n).isCompact⟩, hZ n⟩
  obtain ⟨L, k, hk, hL⟩ := CompactSpace.tendsto_subseq K
  -- points of the limit are limits of points of the sets
  have hdist : ∀ ε > 0, ∀ᶠ n in atTop, Metric.hausdorffDist (Z (k n)) (L : Set X) < ε := by
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 hL) ε hε] with n hn
    exact hn
  have hfin : ∀ n, Metric.hausdorffEDist (Z (k n)) (L : Set X) ≠ ⊤ := fun n ↦
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hZ _) L.nonempty
      (hZc _).isCompact.isBounded L.isCompact.isBounded
  have hnear : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, (Z (k n) ∩ V).Nonempty := by
    intro x hx V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [hdist ε hε] with n hn
    obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hx hn (hfin n)
    exact ⟨y, hy, hεV hxy⟩
  have hclose : ∀ x : X, (∀ O ∈ 𝓝 x, ∃ᶠ n in atTop, (Z (k n) ∩ O).Nonempty) → x ∈ L := by
    intro x hx
    have hLc : IsClosed (L : Set X) := L.isCompact.isClosed
    change x ∈ (L : Set X)
    rw [← hLc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, ⟨y, hy, hxy⟩, hn⟩ := ((hx _ (Metric.ball_mem_nhds x (half_pos hε))).and_eventually
      (hdist (ε / 2) (by linarith))).exists
    obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hn (hfin n)
    refine ⟨z, hz, (dist_triangle x y z).trans_lt ?_⟩
    have : dist y x < ε / 2 := hxy
    rw [dist_comm] at this
    linarith
  have hstep : ∀ x ∈ L, ∀ t ∈ Icc 0 τ, φ t x ∈ L := by
    intro x hx t ht
    refine hclose _ fun O hO ↦ ?_
    obtain ⟨O', hO', hev⟩ := hprop (φ t x) O hO
    have hcont : Continuous (φ t) := φ.cont'.comp (continuous_const.prodMk continuous_id)
    have hball : (φ t) ⁻¹' O' ∈ 𝓝 x := hcont.continuousAt.preimage_mem_nhds hO'
    refine Eventually.frequently ?_
    filter_upwards [hnear x hx _ hball, hk.tendsto_atTop.eventually hev,
      hk.tendsto_atTop.eventually hflow] with n h1 h2 h3
    obtain ⟨z, hz, hzb⟩ := h1
    exact h2 ⟨φ t z, h3 z hz t ht, hzb⟩
  have hinv : ∀ x ∈ L, ∀ s : ℝ, 0 ≤ s → φ s x ∈ L := by
    intro x hx
    have key : ∀ m : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ m * τ → φ s x ∈ L := by
      intro m
      induction m with
      | zero =>
        intro s h0 h1
        have : s = 0 := by
          rw [Nat.cast_zero, zero_mul] at h1
          linarith
        rw [this, Flow.map_zero_apply]
        exact hx
      | succ m ih =>
        intro s h0 h1
        push_cast at h1
        rcases le_total s τ with h | h
        · exact hstep x hx s ⟨h0, h⟩
        · have h2 := ih (s - τ) (by linarith) (by linarith)
          have h3 := hstep _ h2 τ ⟨hτ.le, le_rfl⟩
          rw [← Flow.map_add] at h3
          convert h3 using 2
          ring
    intro s hs
    obtain ⟨m, hm⟩ := exists_nat_ge (s / τ)
    exact key m s hs ((div_le_iff₀ hτ).1 hm)
  obtain ⟨x, hx⟩ := L.nonempty
  refine ⟨x, exists_periodic_of_mass_le φ hτ hc hC (fun n ↦ μ (k n)) (fun n ↦ hμ (k n)) ?_⟩
  intro s hs U hU hsU
  obtain ⟨V, hV, hev⟩ := hconc (φ s x) U hU fun t ht ↦ by
    rw [← Flow.map_add, add_comm]
    exact hsU t ht
  filter_upwards [hk.tendsto_atTop.eventually hev, hnear _ (hinv x hx s hs) V hV] with n h1 h2
  exact h1 h2

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
