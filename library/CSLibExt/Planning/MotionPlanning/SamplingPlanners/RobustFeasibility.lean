/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.Completeness
public import CSLibExt.Planning.MotionPlanning.SamplingPlanners.Probability
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Robust feasibility and graph success for sampling-based planners

Interface definitions for the robust feasibility and probabilistic completeness
notions of Karaman and Frazzoli, *Sampling-based Algorithms for Optimal Motion
Planning*, IJRR 2011 (cited as KF, by page of the 2011 author manuscript), and for
the point-goal robustness of Solovey, Janson, Schmerling, Frazzoli and Pavone,
*Revisiting the Asymptotic Optimality of RRT\**, ICRA 2020 (arXiv:1909.09688v2).

* Clearance: the closed `δ`-interior `deltaInterior`, strong clearance
  `StrongClearance` (KF pp. 16-17), and its relation to the open thickenings used by
  `PathProblem.RobustlyFeasible`. Fixed-radius open and closed conditions differ;
  only the positive-radius existential versions agree.
* Length and admissibility: `pathLength` is the extended total variation of a path
  on `[0, 1]`, infinite exactly on nonrectifiable paths, and `IsBVPath` is KF's
  finite-variation admissibility (KF Definition 1). Mathlib's `Path` is kept.
* Point goals: `PathProblem.IsRobustPath` and `PathProblem.robustOptimum` give
  Solovey et al.'s robust paths and robust optimum, compatible with the existing
  `PathProblem.RobustlyFeasible`.
* Region goals: `RegionProblem` carries KF's free set, initial configuration and
  goal region. Feasibility ends in the closure of the goal, while graph success
  (`GoalReached`) needs an actual goal vertex. The source domain uses goal openness
  relative to the free set (`RegionProblem.IsGoalRelOpen`); ambient openness is a
  sufficient special case.
* Oracles: filter faithfulness and geometric link soundness and completeness are
  separate facts; `OraclesFaithful` is the exact bundle of KF's straight-line model.
  None of them says anything about nearest-vertex selection, steering or costs. Every
  edge of a native output was accepted by the local planner, so with a sound local
  planner every edge segment lies in the free set.
* Success events: KF Definition 14's event for each native planner at raw sample
  size `N`; their measurability under measurable oracles, a measurable goal, and a
  standard Borel configuration space (in that Borel reading, a closed goal
  meets the goal hypothesis through `IsClosed.measurableSet`, a goal
  closure through `isClosed_closure.measurableSet`); the liminf form of
  the limit clause; and the free-set sampling law of the box domain.

No planner completeness or optimality theorem is proved here, and no path-returning
planner answer is decoded from the native graphs.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Cslib.Planning.MotionPlanning

/-! ## Clearance -/

/-- The closed `δ`-interior of a set `F` (KF p. 16): the points of `F` whose closed
`δ`-ball lies in `F`. Source use has `δ > 0`. For a fixed radius this closed-ball notion
differs from the open-thickening notion of `PathProblem.RobustlyFeasible`. -/
def deltaInterior {C : Type*} [PseudoMetricSpace C] (F : Set C) (δ : ℝ) : Set C :=
  {x | x ∈ F ∧ Metric.closedBall x δ ⊆ F}

/-- Strong `δ`-clearance (KF pp. 16-17): every point of the path lies in the closed
`δ`-interior of `F`. This is a purely geometric predicate on a `Path`; it does not
assert finite total variation (see `IsBVPath`). -/
def StrongClearance {C : Type*} [PseudoMetricSpace C] (F : Set C) (δ : ℝ) {x y : C}
    (σ : Path x y) : Prop :=
  ∀ t, σ t ∈ deltaInterior F δ

/-- For `δ ≥ 0`, strong `δ`-clearance says that the closed `δ`-thickening of the range
lies in `F`. -/
theorem strongClearance_iff_cthickening_subset {C : Type*} [PseudoMetricSpace C]
    {F : Set C} {δ : ℝ} (hδ : 0 ≤ δ) {x y : C} (σ : Path x y) :
    StrongClearance F δ σ ↔ Metric.cthickening δ (Set.range σ) ⊆ F := by
  constructor
  · intro h z hz
    rw [(isCompact_range σ.continuous).cthickening_eq_biUnion_closedBall hδ] at hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨w, ⟨t, rfl⟩, hmem⟩ := hz
    obtain ⟨-, hsub⟩ := h t
    exact hsub hmem
  · intro h t
    refine ⟨h (Metric.self_subset_cthickening _ (Set.mem_range_self t)), ?_⟩
    exact (Metric.closedBall_subset_cthickening (Set.mem_range_self t) δ).trans h

/-- Some positive strong clearance is equivalent to some positive open thickening of the
range lying in `F`. The radii differ; only the existential statements agree. -/
theorem exists_strongClearance_iff_exists_thickening {C : Type*} [PseudoMetricSpace C]
    {F : Set C} {x y : C} (σ : Path x y) :
    (∃ δ > 0, StrongClearance F δ σ) ↔ ∃ δ > 0, Metric.thickening δ (Set.range σ) ⊆ F := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, (Metric.thickening_subset_cthickening δ _).trans ?_⟩
    exact (strongClearance_iff_cthickening_subset hδ.le σ).mp h
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ / 2, by linarith, ?_⟩
    intro t
    refine ⟨h (Metric.self_subset_thickening hδ _ (Set.mem_range_self t)), ?_⟩
    have hsub : Metric.closedBall (σ t) (δ / 2) ⊆ Metric.ball (σ t) δ :=
      Metric.closedBall_subset_ball (by linarith)
    exact hsub.trans ((Metric.ball_subset_thickening (Set.mem_range_self t) δ).trans h)

/-- Strong clearance is preserved when the radius decreases. -/
theorem StrongClearance.mono {C : Type*} [PseudoMetricSpace C] {F : Set C} {δ δ' : ℝ}
    (hδ : δ' ≤ δ) {x y : C} {σ : Path x y} (h : StrongClearance F δ σ) :
    StrongClearance F δ' σ := by
  intro t
  obtain ⟨hmem, hsub⟩ := h t
  refine ⟨hmem, ?_⟩
  exact (Metric.closedBall_subset_closedBall hδ).trans hsub

/-! ## Point-goal robust paths -/

/-- A robust point-goal path (Solovey et al., p. 2), in the open-thickening form of
`PathProblem.RobustlyFeasible`: some positive open thickening of its range lies in the
free set. -/
def PathProblem.IsRobustPath {C : Type*} [MetricSpace C] (P : PathProblem C)
    (γ : Path P.qI P.qG) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Metric.thickening δ (Set.range γ) ⊆ P.free

/-- A positive thickening inside the free set makes the path collision free. -/
theorem PathProblem.IsRobustPath.isSolution {C : Type*} [MetricSpace C]
    {P : PathProblem C} {γ : Path P.qI P.qG} (h : P.IsRobustPath γ) :
    PathProblem.IsSolution C P γ := by
  obtain ⟨δ, hδ, hsub⟩ := h
  intro t
  exact hsub (Metric.self_subset_thickening hδ _ (Set.mem_range_self t))

/-- The existing robust feasibility is the existence of a robust path. -/
theorem PathProblem.robustlyFeasible_iff_exists_isRobustPath {C : Type*} [MetricSpace C]
    (P : PathProblem C) : P.RobustlyFeasible ↔ ∃ γ : Path P.qI P.qG, P.IsRobustPath γ := by
  constructor
  · rintro ⟨γ, δ, hδ, -, hsub⟩
    exact ⟨γ, δ, hδ, hsub⟩
  · rintro ⟨γ, h⟩
    have hsol := PathProblem.IsRobustPath.isSolution h
    obtain ⟨δ, hδ, hsub⟩ := h
    exact ⟨γ, δ, hδ, hsol, hsub⟩

/-! ## Path length and admissibility -/

/-- The length of a path: the extended total variation of `Path.extend` on `[0, 1]`.
It is `⊤` exactly on nonrectifiable paths. -/
noncomputable def pathLength {C : Type*} [PseudoEMetricSpace C] {x y : C}
    (γ : Path x y) : ℝ≥0∞ :=
  eVariationOn γ.extend (Set.Icc 0 1)

/-- For a path `γ` in a pseudo-emetric space and a monotone `τ : Fin (m + 1) → [0, 1]`, the sum
of the distances between consecutive points `γ (τ i)` is the variation of `γ.extend` on the set
of values of `τ`. -/
private theorem partition_sum_eq_eVariationOn {C : Type*} [PseudoEMetricSpace C] {x y : C}
    (γ : Path x y) {m : ℕ} {τ : Fin (m + 1) → unitInterval} (hτ : Monotone τ) :
    ∑ i : Fin m, edist (γ (τ i.succ)) (γ (τ i.castSucc)) =
      eVariationOn γ.extend (Set.range fun j => (τ j : ℝ)) := by
  let w : ℕ → ℝ := fun k => τ ⟨min k m, by omega⟩
  have hw : Monotone w := fun a b h => hτ (Fin.mk_le_mk.mpr (min_le_min_right m h))
  have hval (j : Fin (m + 1)) : w j = τ j := by simp [w, min_eq_left j.is_le]
  have himg : w '' Set.Iic m = Set.range fun j => (τ j : ℝ) := by
    ext t
    constructor
    · rintro ⟨k, -, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, j.is_le, hval j⟩
  rw [← himg, eVariationOn.image_range_of_monotone _ hw,
    ← Fin.sum_univ_eq_sum_range (fun i => edist (γ.extend (w i)) (γ.extend (w (i + 1)))) m]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ := hval i.castSucc
  have h₂ := hval i.succ
  rw [Fin.val_castSucc] at h₁
  rw [Fin.val_succ] at h₂
  rw [h₁, h₂, Path.extend_apply, Path.extend_apply, edist_comm]

/-- The length is KF's total variation: the supremum, over partitions
`0 = τ₀ < τ₁ < ⋯ < τₙ = 1`, of the sums of consecutive distances. -/
theorem pathLength_eq_iSup_partition {C : Type*} [PseudoEMetricSpace C] {x y : C}
    (γ : Path x y) :
    pathLength γ = ⨆ (n : ℕ) (τ : Fin (n + 1) → unitInterval) (_ : StrictMono τ) (_ : τ 0 = 0)
      (_ : τ (Fin.last n) = 1), ∑ i : Fin n, edist (γ (τ i.succ)) (γ (τ i.castSucc)) := by
  apply le_antisymm
  · refine iSup_le fun ⟨n, w, hw, hws⟩ => ?_
    let S : Finset unitInterval :=
      insert 0 (insert 1 ((Finset.range (n + 1)).image fun i => ⟨w i, hws i⟩))
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
      Nat.exists_eq_add_one.mpr (Finset.card_pos.mpr ⟨0, by simp [S]⟩)
    let τ := S.orderEmbOfFin hm
    have hmem (t : unitInterval) (ht : t ∈ S) : ∃ j, τ j = t := by
      rwa [← Set.mem_range, Finset.range_orderEmbOfFin]
    have hτ0 : τ 0 = 0 := by
      obtain ⟨j, hj⟩ := hmem 0 (by simp [S])
      exact le_antisymm (hj ▸ τ.monotone (Fin.zero_le j)) unitInterval.nonneg'
    have hτ1 : τ (Fin.last m) = 1 := by
      obtain ⟨j, hj⟩ := hmem 1 (by simp [S])
      exact le_antisymm unitInterval.le_one' (hj ▸ τ.monotone (Fin.le_last j))
    refine le_trans ?_ (le_iSup_of_le m (le_iSup_of_le τ (le_iSup_of_le τ.strictMono
      (le_iSup_of_le hτ0 (le_iSup_of_le hτ1 le_rfl)))))
    rw [partition_sum_eq_eVariationOn γ τ.monotone]
    refine eVariationOn.sum_le_of_monotoneOn_Iic (hw.monotoneOn _) fun i hi => ?_
    obtain ⟨j, hj⟩ := hmem ⟨w i, hws i⟩ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.mpr hi))))
    exact ⟨j, congrArg Subtype.val hj⟩
  · simp only [iSup_le_iff]
    intro n τ hτ _ _
    rw [partition_sum_eq_eVariationOn γ hτ.monotone]
    exact eVariationOn.mono _ (Set.range_subset_iff.mpr fun j => (τ j).2)

/-- KF path admissibility (Definition 1): finite total variation on `[0, 1]`. -/
def IsBVPath {C : Type*} [PseudoEMetricSpace C] {x y : C} (γ : Path x y) : Prop :=
  BoundedVariationOn γ.extend (Set.Icc 0 1)

/-- A path is admissible exactly when its length is finite. -/
theorem isBVPath_iff_pathLength_lt_top {C : Type*} [PseudoEMetricSpace C] {x y : C}
    (γ : Path x y) : IsBVPath γ ↔ pathLength γ < ⊤ := by
  exact lt_top_iff_ne_top.symm

/-- The constant path has length zero. -/
theorem pathLength_refl {C : Type*} [PseudoEMetricSpace C] (x : C) :
    pathLength (Path.refl x) = 0 := by
  change eVariationOn ⇑(Path.refl x).extend (Set.Icc 0 1) = 0
  rw [eVariationOn.eq_zero_iff]
  intro a _ b _
  simp only [Path.refl_extend, ContinuousMap.const_apply, edist_self]

/-- For `f : ℝ → C` with values in a pseudo-emetric space and `0 < c`, the variation of
`t ↦ f (c * t + d)` on `[a, b]` is the variation of `f` on the affine image
`[c * a + d, c * b + d]`. -/
private theorem eVariationOn_comp_affine_Icc {C : Type*} [PseudoEMetricSpace C] (f : ℝ → C)
    {c : ℝ} (hc : 0 < c) (d a b : ℝ) :
    eVariationOn (fun t => f (c * t + d)) (Set.Icc a b)
      = eVariationOn f (Set.Icc (c * a + d) (c * b + d)) := by
  have hmono : MonotoneOn (fun t : ℝ => c * t + d) (Set.Icc a b) := by
    intro s _ t _ hst
    change c * s + d ≤ c * t + d
    nlinarith
  rw [← Set.image_affine_Icc' hc d a b]
  exact eVariationOn.comp_eq_of_monotoneOn f _ hmono

/-- Length is additive under concatenation with `Path.trans`. -/
theorem pathLength_trans {C : Type*} [PseudoEMetricSpace C] {x y z : C} (γ₁ : Path x y)
    (γ₂ : Path y z) : pathLength (γ₁.trans γ₂) = pathLength γ₁ + pathLength γ₂ := by
  have h1 : eVariationOn (γ₁.trans γ₂).extend (Set.Icc 0 (1 / 2)) = pathLength γ₁ := by
    rw [eVariationOn.eq_of_eqOn (f' := fun t : ℝ => γ₁.extend (2 * t + 0)) fun t ht => by
      simpa using Path.extend_trans_of_le_half γ₁ γ₂ ht.2, eVariationOn_comp_affine_Icc _ two_pos]
    norm_num [pathLength]
  have h2 : eVariationOn (γ₁.trans γ₂).extend (Set.Icc (1 / 2) 1) = pathLength γ₂ := by
    rw [eVariationOn.eq_of_eqOn (f' := fun t : ℝ => γ₂.extend (2 * t + -1)) fun t ht => by
      simpa [sub_eq_add_neg] using Path.extend_trans_of_half_le γ₁ γ₂ ht.1,
      eVariationOn_comp_affine_Icc _ two_pos]
    norm_num [pathLength]
  have hadd := eVariationOn.Icc_add_Icc (γ₁.trans γ₂).extend (s := Set.univ) (a := 0) (b := 1 / 2)
    (c := 1) (by norm_num) (by norm_num) (Set.mem_univ _)
  simp only [Set.univ_inter, h1, h2] at hadd
  exact hadd.symm

/-- The concatenation of two finite-variation paths has finite variation. -/
theorem IsBVPath.trans {C : Type*} [PseudoEMetricSpace C] {x y z : C} {γ₁ : Path x y}
    {γ₂ : Path y z} (h₁ : IsBVPath γ₁) (h₂ : IsBVPath γ₂) : IsBVPath (γ₁.trans γ₂) := by
  rw [isBVPath_iff_pathLength_lt_top] at h₁ h₂ ⊢
  rw [pathLength_trans]
  exact ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩

/-- A straight segment has length the distance between its endpoints. -/
theorem pathLength_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
    pathLength (Path.segment u v) = edist u v := by
  rw [pathLength, eVariationOn.eq_of_eqOn (Path.eqOn_extend_segment u v)]
  apply le_antisymm
  · have h := (lipschitzWith_lineMap (𝕜 := ℝ) u v).lipschitzOnWith.comp_eVariationOn_le
      (Set.mapsTo_id (Set.Icc (0 : ℝ) 1))
    simpa only [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
      edist_nndist] using h
  · simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
      eVariationOn.edist_le (AffineMap.lineMap (k := ℝ) u v)
        (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)

/-- A straight segment has finite variation. -/
theorem isBVPath_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
    IsBVPath (Path.segment u v) := by
  rw [isBVPath_iff_pathLength_lt_top, pathLength_segment]
  exact edist_lt_top u v

/-- The robust optimum of a point-goal problem (Solovey et al., p. 2): the extended
infimum of the lengths of robust paths. An empty class gives `⊤`; no minimizer is
asserted. -/
noncomputable def PathProblem.robustOptimum {C : Type*} [MetricSpace C]
    (P : PathProblem C) : ℝ≥0∞ :=
  ⨅ (γ : Path P.qI P.qG) (_ : P.IsRobustPath γ), pathLength γ

/-! ## Region-goal problems -/

/-- A region-goal path problem (KF Section 2): a free set, an initial configuration in
it, and a goal region inside it. This general carrier is not by itself a
source-admissible problem; see `SamplingPlanners.SourceBox.IsKFProblem`. -/
structure RegionProblem (C : Type*) [TopologicalSpace C] where
  /-- The free set. -/
  free : Set C
  /-- The initial configuration. -/
  init : C
  /-- The goal region. -/
  goal : Set C
  /-- The initial configuration is free. -/
  init_mem : init ∈ free
  /-- The goal region lies in the free set. -/
  goal_subset : goal ⊆ free

/-- The goal is open relative to the free set, KF's "open subset of `X_free`". This is
the openness condition of the source domain. -/
def RegionProblem.IsGoalRelOpen {C : Type*} [TopologicalSpace C] (P : RegionProblem C) :
    Prop :=
  ∃ U : Set C, IsOpen U ∧ U ∩ P.free = P.goal

/-- An ambient-open goal is open relative to the free set. -/
theorem RegionProblem.isGoalRelOpen_of_isOpen {C : Type*} [TopologicalSpace C]
    {P : RegionProblem C} (h : IsOpen P.goal) : P.IsGoalRelOpen := by
  exact ⟨P.goal, h, Set.inter_eq_self_of_subset_left P.goal_subset⟩

/-- A KF feasible path (Definition 1 and Section 2): starts at `P.init`,
finite total variation, collision free, and ending in the closure of
the goal. -/
def RegionProblem.IsFeasiblePath {C : Type*} [PseudoMetricSpace C] (P : RegionProblem C)
    {y : C} (σ : Path P.init y) : Prop :=
  IsBVPath σ ∧ (∀ t, σ t ∈ P.free) ∧ y ∈ closure P.goal

/-- KF robust feasibility (p. 17): a feasible path with some positive strong clearance.
Feasibility ends in the closure of the goal, while graph success needs the goal itself;
no positivity of a sampling law is asserted. -/
def RegionProblem.RobustlyFeasible {C : Type*} [PseudoMetricSpace C]
    (P : RegionProblem C) : Prop :=
  ∃ (y : C) (σ : Path P.init y), P.IsFeasiblePath σ ∧ ∃ δ > 0, StrongClearance P.free δ σ

/-- The point-goal problem of a goal point. -/
def RegionProblem.pointProblem {C : Type*} [TopologicalSpace C] (P : RegionProblem C)
    {g : C} (hg : g ∈ P.goal) : PathProblem C :=
  ⟨P.free, P.init, g, P.init_mem, P.goal_subset hg⟩

/-- The region problem of a point-goal problem: the goal region is the goal point. -/
def PathProblem.toRegion {C : Type*} [TopologicalSpace C] (P : PathProblem C) :
    RegionProblem C :=
  ⟨P.free, P.qI, {P.qG}, P.qI_mem, Set.singleton_subset_iff.mpr P.qG_mem⟩

/-- A robust point-goal path with finite variation makes the region problem robustly
feasible. -/
theorem PathProblem.toRegion_robustlyFeasible_of_isBVPath {C : Type*} [MetricSpace C]
    {P : PathProblem C} (γ : Path P.qI P.qG) (hbv : IsBVPath γ) (hγ : P.IsRobustPath γ) :
    P.toRegion.RobustlyFeasible := by
  have hsol : PathProblem.IsSolution C P γ := PathProblem.IsRobustPath.isSolution hγ
  obtain ⟨δ, hδ, hsub⟩ := hγ
  obtain ⟨δ', hδ', hclear⟩ :=
    (exists_strongClearance_iff_exists_thickening γ).mpr ⟨δ, hδ, hsub⟩
  exact ⟨P.qG, γ, ⟨hbv, hsol, subset_closure rfl⟩, δ', hδ', hclear⟩

/-- In a real normed space, for `r > 0` the open `r`-thickening of the range of a path contains
the range of a finite-variation path with the same endpoints. Points of the path at nearby
times are joined by segments inside a ball, and such joins compose. -/
private theorem exists_isBVPath_range_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (γ : Path x y) {r : ℝ} (hr : 0 < r) :
    ∃ σ : Path x y, IsBVPath σ ∧ Set.range σ ⊆ Metric.thickening r (Set.range γ) := by
  obtain ⟨σ, h⟩ : ∃ σ : Path (γ 0) (γ 1),
      IsBVPath σ ∧ Set.range σ ⊆ Metric.thickening r (Set.range γ) := by
    refine PreconnectedSpace.induction₂' (fun s t : unitInterval => ∃ σ : Path (γ s) (γ t),
      IsBVPath σ ∧ Set.range σ ⊆ Metric.thickening r (Set.range γ)) (fun s => ?_)
      ⟨fun _ _ _ ⟨σ, h, h'⟩ ⟨τ, k, k'⟩ => ⟨σ.trans τ, h.trans k, ?_⟩⟩ 0 1
    · have hseg {u v : E} (hu : u ∈ Metric.ball (γ s) r) (hv : v ∈ Metric.ball (γ s) r) :
          ∃ σ : Path u v, IsBVPath σ ∧ Set.range σ ⊆ Metric.thickening r (Set.range γ) := by
        refine ⟨Path.segment u v, isBVPath_segment u v, ?_⟩
        rw [Path.range_segment]
        exact ((convex_ball _ r).segment_subset hu hv).trans
          (Metric.ball_subset_thickening (Set.mem_range_self s) r)
      have hs := Metric.mem_ball_self (x := γ s) hr
      filter_upwards [γ.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with
        t ht using ⟨hseg hs ht, hseg ht hs⟩
    · rw [Path.trans_range]
      exact Set.union_subset h' k'
  exact ⟨σ.cast γ.source.symm γ.target.symm, h⟩

/-- In a real normed space a robustly feasible point-goal problem has a robust path of
finite variation: a polygonal interpolation of a robust path with a smaller radius. -/
theorem PathProblem.RobustlyFeasible.exists_isBVPath_isRobustPath {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : PathProblem E} (h : P.RobustlyFeasible) :
    ∃ γ : Path P.qI P.qG, IsBVPath γ ∧ P.IsRobustPath γ := by
  obtain ⟨γ, δ, hδ, -, hsub⟩ := h
  obtain ⟨σ, hbv, hrange⟩ := exists_isBVPath_range_subset γ (half_pos hδ)
  refine ⟨σ, hbv, δ / 2, half_pos hδ, ?_⟩
  refine (Metric.thickening_subset_of_subset _ hrange).trans
    ((Metric.thickening_thickening_subset _ _ _).trans ?_)
  rwa [add_halves]

/-- In a real normed space, native point-goal robust feasibility gives KF robust
feasibility of the region problem. -/
theorem PathProblem.RobustlyFeasible.toRegion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : PathProblem E} (h : P.RobustlyFeasible) :
    P.toRegion.RobustlyFeasible := by
  obtain ⟨γ, hbv, hγ⟩ := PathProblem.RobustlyFeasible.exists_isBVPath_isRobustPath h
  exact PathProblem.toRegion_robustlyFeasible_of_isBVPath γ hbv hγ

/-- In a real normed space, a robustly feasible region problem has a goal point `g` in
the goal itself (not only in its closure) whose point-goal problem is robustly feasible,
with a finite-variation path of positive strong clearance ending at `g`. -/
theorem RegionProblem.RobustlyFeasible.exists_pathProblem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : RegionProblem E} (h : P.RobustlyFeasible) :
    ∃ (g : E) (hg : g ∈ P.goal), (P.pointProblem hg).RobustlyFeasible ∧
      ∃ γ : Path P.init g, IsBVPath γ ∧ ∃ δ > 0, StrongClearance P.free δ γ := by
  obtain ⟨y, σ, ⟨hbv, -, hgoal⟩, δ, hδ, hclear⟩ := h
  have hle : δ / 2 ≤ δ := half_le_self hδ.le
  obtain ⟨g, hgmem, hdist⟩ := Metric.mem_closure_iff.mp hgoal (δ / 2) (half_pos hδ)
  have hball : Metric.closedBall y δ ⊆ P.free := by simpa using (hclear 1).2
  have hclear2 : StrongClearance P.free (δ / 2) (σ.trans (Path.segment y g)) := by
    intro t
    have hmem : (σ.trans (Path.segment y g)) t ∈ Set.range σ ∪ Set.range (Path.segment y g) :=
      Path.trans_range σ (Path.segment y g) ▸ Set.mem_range_self t
    rcases hmem with ⟨s, hs⟩ | hseg
    · rw [← hs]
      exact hclear.mono hle s
    · rw [Path.range_segment] at hseg
      have hb := (convex_closedBall y (δ / 2)).segment_subset
        (Metric.mem_closedBall_self (half_pos hδ).le) (Metric.mem_closedBall'.mpr hdist.le) hseg
      exact ⟨hball (Metric.closedBall_subset_closedBall hle hb),
        (Metric.closedBall_subset_closedBall' (by linarith [Metric.mem_closedBall.mp hb])).trans
          hball⟩
  obtain ⟨δ', hδ', hsub'⟩ :=
    (exists_strongClearance_iff_exists_thickening _).mp ⟨δ / 2, half_pos hδ, hclear2⟩
  exact ⟨g, hgmem, ⟨_, δ', hδ', fun t => (hclear2 t).1, hsub'⟩, _,
    hbv.trans (isBVPath_segment y g), δ / 2, half_pos hδ, hclear2⟩

/-- An ambient-open goal of a robustly feasible problem has positive mass
under every open-positive measure. A restricted law need not be
open-positive on the ambient space (a box law is not); see
`SamplingPlanners.SourceBox.IsKFProblem.euclidLaw_goal_pos`. -/
theorem RegionProblem.RobustlyFeasible.measure_goal_pos {C : Type*} [MetricSpace C]
    [MeasurableSpace C] {P : RegionProblem C} (h : P.RobustlyFeasible)
    (hopen : IsOpen P.goal) (μ : Measure C) [μ.IsOpenPosMeasure] : 0 < μ P.goal := by
  obtain ⟨_y, -, ⟨-, -, hyclos⟩, -⟩ := h
  exact hopen.measure_pos μ (closure_nonempty_iff.mp ⟨_, hyclos⟩)

/-- A robustly feasible problem whose goal is open relative to the free set contains an
open ball of positive radius in its goal: near a strongly clear feasible endpoint the
free set contains a closed ball. -/
theorem RegionProblem.RobustlyFeasible.exists_ball_subset_goal {C : Type*} [MetricSpace C]
    {P : RegionProblem C} (h : P.RobustlyFeasible) (hrel : P.IsGoalRelOpen) :
    ∃ (g : C) (r : ℝ), 0 < r ∧ Metric.ball g r ⊆ P.goal := by
  obtain ⟨y, σ, ⟨-, -, hy⟩, δ, hδ, hclear⟩ := h
  obtain ⟨U, hU, hUeq⟩ := hrel
  have hball : Metric.ball y δ ⊆ P.free :=
    Metric.ball_subset_closedBall.trans (by simpa using (hclear 1).2)
  obtain ⟨g, hgy, hg⟩ := mem_closure_iff_nhds.mp hy _ (Metric.ball_mem_nhds y hδ)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hU.inter Metric.isOpen_ball) g
    ⟨(hUeq.symm ▸ hg : g ∈ U ∩ P.free).1, hgy⟩
  exact ⟨g, r, hr, fun z hz => hUeq ▸ ⟨(hsub hz).1, hball (hsub hz).2⟩⟩

/-- Lebesgue measure restricted to the free set of a Euclidean problem and normalized. It is a
probability measure, the uniform law of KF's `SampleFree` samples, when `P.free` has positive
finite volume, as on source problems (`SourceBox.isProbabilityMeasure_freeLaw`); otherwise it
is the zero measure. -/
noncomputable def RegionProblem.freeLaw {d : ℕ} (P : RegionProblem (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.cond volume P.free

end Cslib.Planning.MotionPlanning

namespace Cslib.Planning.MotionPlanning.SamplingPlanners

/-! ## Oracle semantics -/

/-- Filter faithfulness: the collision test accepts exactly the points of `F`. An
always-true filter is not faithful to a proper free set. -/
def Oracles.FilterFaithful {C : Type} (O : Oracles C) (F : Set C) : Prop :=
  ∀ x, O.free x = true ↔ x ∈ F

/-- Geometric link soundness: the straight segment of an accepted link lies in `F`. -/
def Oracles.LinkSound {E : Type} [AddCommGroup E] [Module ℝ E] (O : Oracles E)
    (F : Set E) : Prop :=
  ∀ u v, O.link u v = true → segment ℝ u v ⊆ F

/-- Geometric link completeness: a link whose straight segment lies in `F` is accepted. -/
def Oracles.LinkComplete {E : Type} [AddCommGroup E] [Module ℝ E] (O : Oracles E)
    (F : Set E) : Prop :=
  ∀ u v, segment ℝ u v ⊆ F → O.link u v = true

/-- The exact free and link bundle of KF's straight-line model: a faithful filter and a
sound and complete straight-line local planner. It is one specialization, not a
requirement on every source model, and it implies nothing about nearest-vertex
selection, steering or costs. -/
structure OraclesFaithful {E : Type} [AddCommGroup E] [Module ℝ E] (O : Oracles E)
    (F : Set E) : Prop where
  /-- The collision test is faithful to `F`. -/
  filter : O.FilterFaithful F
  /-- Accepted links are straight segments in `F`. -/
  linkSound : O.LinkSound F
  /-- Straight segments in `F` are accepted. -/
  linkComplete : O.LinkComplete F

/-! ## Local-planner acceptance of native edges -/

/-- RRT auxiliary keeps the link invariant. -/
private theorem rrtAux_link_mem {C : Type} [DecidableEq C] (O : Oracles C)
    (start : C) (samples : List C) (verts : List C) (edges : List (C × C))
    (hall : ∀ e ∈ edges, O.link e.1 e.2 = true) (e : C × C)
    (hmem : e ∈ (rrtAux O start samples verts edges).2) :
    O.link e.1 e.2 = true := by
  induction samples generalizing verts edges with
  | nil => exact hall e hmem
  | cons s ss ih =>
    rw [rrtAux_cons] at hmem
    split_ifs at hmem with hc
    · exact ih _ _ (List.forall_mem_cons.mpr ⟨hc.2.2.1, hall⟩) hmem
    · exact ih verts edges hall hmem

/-- Every RRT edge was accepted by the local planner. -/
theorem rrt_edge_link {C : Type} [DecidableEq C] (O : Oracles C) (start : C)
    (samples : List C) {u v : C} (h : (u, v) ∈ (rrt O start samples).2) :
    O.link u v = true := by
  rw [rrt] at h
  exact rrtAux_link_mem O start samples [start] [] (fun _ he => absurd he List.not_mem_nil) (u, v) h

/-- Rewiring keeps the link invariant. -/
private theorem rewireAux_link_mem {S : Type} [DecidableEq S] (O : Oracles S)
    (costs : List (S × Int × Nat)) (radiusOf : ℕ → ℚ) (n : ℕ)
    (forbid : List S) (start s p : S) (ws : List S) (edges : List (S × S))
    (hall : ∀ e ∈ edges, O.link e.1 e.2 = true) (e : S × S)
    (hmem : e ∈ rewireAux O costs radiusOf n forbid start s p ws edges) :
    O.link e.1 e.2 = true := by
  induction ws generalizing costs edges with
  | nil => exact hall e hmem
  | cons w ws ih =>
    rw [rewireAux_cons] at hmem
    split_ifs at hmem with hc
    · refine ih _ _ (fun ⟨u, v⟩ he' => ?_) hmem
      obtain ⟨hmem', _⟩ | ⟨rfl, rfl, _⟩ := (mem_replaceParent edges s w u v).mp he'
      exacts [hall (u, v) hmem', hc.2.2.2.2.2.1]
    · exact ih costs edges hall hmem

/-- One star extension keeps the link invariant. -/
private theorem extendStar_link_mem {S : Type} [DecidableEq S] (O : Oracles S)
    (verts : List S) (edges : List (S × S))
    (costs : List (S × (Int × Nat))) (radiusOf : ℕ → ℚ) (start s : S)
    (hall : ∀ e ∈ edges, O.link e.1 e.2 = true) (e : S × S)
    (hmem : e ∈ (extendStar O verts edges costs radiusOf start s).2.1) :
    O.link e.1 e.2 = true := by
  simp only [extendStar] at hmem
  split_ifs at hmem with hc
  · cases hcp : chooseParent O verts costs radiusOf (nearest O verts start s)
        (O.steer (nearest O verts start s) s) with
    | none =>
      simp only [hcp] at hmem
      exact hall e hmem
    | some p =>
      simp only [hcp] at hmem
      have hlink := ((mem_candidates O verts radiusOf _ _ _).mp
        (chooseParent_mem O verts costs radiusOf _ _ p hcp)).2.1
      exact rewireAux_link_mem _ _ _ _ _ _ _ _ _ _ (List.forall_mem_cons.mpr ⟨hlink, hall⟩) _ hmem
  · exact hall e hmem

/-- Star auxiliary keeps the link invariant. -/
private theorem rrtStarAux_link_mem {S : Type} [DecidableEq S] (O : Oracles S)
    (radiusOf : ℕ → ℚ) (start : S) (verts : List S) (edges : List (S × S))
    (costs : List (S × (Int × Nat))) (samples : List S)
    (hall : ∀ e ∈ edges, O.link e.1 e.2 = true) (e : S × S)
    (hmem : e ∈ (rrtStarAux O radiusOf start verts edges costs samples).2.1) :
    O.link e.1 e.2 = true := by
  induction samples generalizing verts edges costs with
  | nil => exact hall e hmem
  | cons s ss ih =>
    rw [rrtStarAux_cons] at hmem
    exact ih _ _ _ (extendStar_link_mem O verts edges costs radiusOf start s hall) hmem

/-- Every RRT* edge was accepted by the local planner, when it was inserted or rewired. -/
theorem rrtStar_edge_link {S : Type} [DecidableEq S] (O : Oracles S) (radiusOf : ℕ → ℚ)
    (start : S) (samples : List S) {u v : S}
    (h : (u, v) ∈ (rrtStar O radiusOf start samples).2.1) : O.link u v = true :=
  rrtStarAux_link_mem O radiusOf start [start] [] _ samples
    (fun _ he => absurd he List.not_mem_nil) (u, v) h

/-- With a sound local planner, every sPRM edge segment lies in `F`. -/
theorem sprmEdges_segment_subset {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {O : Oracles E} {F : Set E} (hL : O.LinkSound F) (start : E) (samples : List E) :
    ∀ e ∈ sprmEdges O start samples, segment ℝ e.1 e.2 ⊆ F :=
  fun e he => hL e.1 e.2 (sprmEdges_mem O start samples e.1 e.2 he).2.2.2.2.2.1

/-- With a sound local planner, every PRM* edge segment lies in `F`. -/
theorem prmStarEdges_segment_subset {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {O : Oracles E} {F : Set E} (hL : O.LinkSound F) (radiusOf : ℕ → ℚ) (start : E)
    (samples : List E) :
    ∀ e ∈ prmStarEdges O radiusOf start samples, segment ℝ e.1 e.2 ⊆ F :=
  fun e he => hL e.1 e.2 (prmStarEdges_mem O radiusOf start samples e.1 e.2 he).2.2.2.2.2.1

/-- With a sound local planner, every RRT edge segment lies in `F`. -/
theorem rrt_edges_segment_subset {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {O : Oracles E} {F : Set E} (hL : O.LinkSound F) (start : E) (samples : List E) :
    ∀ e ∈ (rrt O start samples).2, segment ℝ e.1 e.2 ⊆ F :=
  fun e he => hL e.1 e.2 (rrt_edge_link O start samples he)

/-- With a sound local planner, every RRT* edge segment lies in `F`. -/
theorem rrtStar_edges_segment_subset {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {O : Oracles E} {F : Set E} (hL : O.LinkSound F) (radiusOf : ℕ → ℚ) (start : E)
    (samples : List E) :
    ∀ e ∈ (rrtStar O radiusOf start samples).2.1, segment ℝ e.1 e.2 ⊆ F :=
  fun e he => hL e.1 e.2 (rrtStar_edge_link O radiusOf start samples he)

/-! ## Graph success -/

/-- A planner graph: a vertex list and a directed edge list. -/
abbrev PlannerGraph (C : Type) : Type := List C × List (C × C)

/-- Graph success (KF Definition 14): some vertex of `V` in `goal` itself (not its
closure) is reached from `start` by a directed native path over `E`; the zero-edge path
counts when `start` is such a vertex. -/
def GoalReached {C : Type} (V : List C) (E : List (C × C)) (start : C) (goal : Set C) :
    Prop :=
  ∃ v ∈ V, v ∈ goal ∧ ∃ k, Nonempty (PPath E start v k)

/-- The vertices reachable from `start` along the directed edges `E`, by a bounded
breadth-first fold of `E.length + 1` rounds. -/
def reachableFrom {C : Type} [DecidableEq C] (E : List (C × C)) (start : C) : List C :=
  (fun R : List C => (R ++ (E.filter fun e => decide (e.1 ∈ R)).map Prod.snd).dedup)^[
    E.length + 1] [start]

/-- The bounded fold finds exactly the vertices reached by directed native paths. -/
theorem mem_reachableFrom_iff {C : Type} [DecidableEq C] (E : List (C × C)) (start v : C) :
    v ∈ reachableFrom E start ↔ ∃ k, Nonempty (PPath E start v k) := by
  let step : List C → List C :=
    fun R => (R ++ (E.filter fun e => decide (e.1 ∈ R)).map Prod.snd).dedup
  let T : ℕ → Finset C := fun n => (step^[n] [start]).toFinset
  have hT (n : ℕ) (v : C) : v ∈ T (n + 1) ↔ v ∈ T n ∨ ∃ w ∈ T n, (w, v) ∈ E := by
    simp [T, Function.iterate_succ_apply', step, and_comm]
  have hmono : Monotone T := monotone_nat_of_le_succ fun n v hv => (hT n v).mpr (Or.inl hv)
  have hcard (n : ℕ) : (T n).card ≤ E.length + 1 := by
    have hsub : T n ⊆ (start :: E.map Prod.snd).toFinset := by
      induction n with
      | zero => simp [T]
      | succ n ih =>
        intro v hv
        rcases (hT n v).mp hv with h | ⟨w, -, h⟩
        · exact ih h
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_map_of_mem h))
    simpa using (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  -- The rounds grow strictly until they stabilize, so they are stable after `E.length + 1` rounds.
  have hstab {n : ℕ} (hn : E.length + 1 ≤ n) : T n = T (E.length + 1) := by
    refine (Finset.eq_of_subset_of_card_le (hmono hn) (Nat.stabilises_of_monotone
      (fun _ _ h => Finset.card_le_card (hmono h)) hcard (fun m hm => ?_) hn).le).symm
    have h := Finset.eq_of_subset_of_card_le (hmono m.le_succ) hm.ge
    refine congrArg Finset.card (Finset.ext fun v => ?_)
    rw [hT (m + 1), ← h, ← hT, h]
  change v ∈ step^[E.length + 1] [start] ↔ _
  rw [← List.mem_toFinset]
  change v ∈ T (E.length + 1) ↔ _
  constructor
  · generalize E.length + 1 = n
    induction n generalizing v with
    | zero =>
      intro h
      obtain rfl : v = start := by simpa [T] using h
      exact ⟨0, ⟨PPath.refl v⟩⟩
    | succ n ih =>
      intro h
      rcases (hT n v).mp h with h | ⟨w, hw, h⟩
      · exact ih v h
      · obtain ⟨k, ⟨p⟩⟩ := ih w hw
        exact ⟨k + 1, ⟨PPath.step p h⟩⟩
  · rintro ⟨k, ⟨p⟩⟩
    have hk : v ∈ T k := by
      induction p with
      | refl => simp [T]
      | step _ h ih => exact (hT _ _).mpr (Or.inr ⟨_, ih, h⟩)
    exact (le_total k (E.length + 1)).elim (fun h => hmono h hk) fun h => hstab h ▸ hk

/-- sPRM success at raw sample size `N`: graph success on the exact native output. -/
def sprmSuccess {C : Type} [DecidableEq C] (O : Oracles C) (start : C) (goal : Set C)
    (N : ℕ) : Set (ℕ → C) :=
  {ω | GoalReached (sprmVertices O start (rawPrefix N ω)) (sprmEdges O start (rawPrefix N ω))
    start goal}

/-- PRM* success at raw sample size `N`: graph success on the exact native output, whose
radius uses the free-sample count with multiplicity. -/
def prmStarSuccess {C : Type} [DecidableEq C] (O : Oracles C) (radiusOf : ℕ → ℚ)
    (start : C) (goal : Set C) (N : ℕ) : Set (ℕ → C) :=
  {ω | GoalReached (prmStarVertices O start (rawPrefix N ω))
    (prmStarEdges O radiusOf start (rawPrefix N ω)) start goal}

/-- RRT success at raw sample size `N`: graph success on the exact native tree. -/
def rrtSuccess {C : Type} [DecidableEq C] (O : Oracles C) (start : C) (goal : Set C)
    (N : ℕ) : Set (ℕ → C) :=
  {ω | GoalReached (rrt O start (rawPrefix N ω)).1 (rrt O start (rawPrefix N ω)).2 start goal}

/-- RRT* success at raw sample size `N`: graph success on the exact native vertex and edge
lists. -/
def rrtStarSuccess {C : Type} [DecidableEq C] (O : Oracles C) (radiusOf : ℕ → ℚ)
    (start : C) (goal : Set C) (N : ℕ) : Set (ℕ → C) :=
  {ω | GoalReached (rrtStar O radiusOf start (rawPrefix N ω)).1
    (rrtStar O radiusOf start (rawPrefix N ω)).2.1 start goal}

/-- Every RRT vertex is reached from the root, so RRT success is the vertex event. -/
theorem rrtSuccess_eq_vertex_event {C : Type} [DecidableEq C] (O : Oracles C) (start : C)
    (goal : Set C) (N : ℕ) :
    rrtSuccess O start goal N = {ω | ∃ v ∈ (rrt O start (rawPrefix N ω)).1, v ∈ goal} := by
  ext ω
  simp only [rrtSuccess, GoalReached, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hmem, hgoal, -⟩
    exact ⟨v, hmem, hgoal⟩
  · rintro ⟨v, hmem, hgoal⟩
    exact ⟨v, hmem, hgoal, rrt_reachable O start _ v hmem⟩

/-- Every RRT* vertex is reached from the root, so RRT* success is the vertex event. -/
theorem rrtStarSuccess_eq_vertex_event {C : Type} [DecidableEq C] (O : Oracles C)
    (radiusOf : ℕ → ℚ) (start : C) (goal : Set C) (N : ℕ) :
    rrtStarSuccess O radiusOf start goal N =
      {ω | ∃ v ∈ (rrtStar O radiusOf start (rawPrefix N ω)).1, v ∈ goal} := by
  ext ω
  simp only [rrtStarSuccess, GoalReached, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hmem, hgoal, -⟩
    exact ⟨v, hmem, hgoal⟩
  · rintro ⟨v, hmem, hgoal⟩
    have hreach := (rrtStarAux_invar O radiusOf start _ _ _ _
      (rrtStar_init O radiusOf start)).reachable v hmem
    exact ⟨v, hmem, hgoal, hreach⟩

/-- Success events over measurable vertex and edge maps are measurable. -/
private theorem measurableSet_goalReached_preimage {C : Type}
    [MeasurableSpace C] [StandardBorelSpace C] {V : (ℕ → C) → List C}
    {E : (ℕ → C) → List (C × C)} (hV : Measurable V) (hE : Measurable E)
    (start : C) {goal : Set C} (hgoal : MeasurableSet goal) :
    MeasurableSet {ω | GoalReached (V ω) (E ω) start goal} := by
  classical
  have hReach : Measurable (fun E : List (C × C) => reachableFrom E start) := by
    apply measurable_list_of_ofFn
    intro n
    let T : List (C × C) → List C → List C :=
      fun E R => (R ++ ((E.filter fun e => decide (e.1 ∈ R)).map Prod.snd)).dedup
    -- Carry the edge list unchanged so that each round uses the same measurable map.
    let S : List (C × C) × List C → List (C × C) × List C :=
      fun p => (p.1, T p.1 p.2)
    have hS : Measurable S := by
      have hq : Measurable (fun r : List C × (C × C) => decide (r.2.1 ∈ r.1)) :=
        measurable_list_mem.comp
          ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
      have hfilter := (measurable_list_filter hq).comp measurable_swap
      have hsnd : Measurable (Prod.snd ∘ Prod.snd : Unit × (C × C) → C) :=
        measurable_snd.comp measurable_snd
      have htargets := (measurable_list_map hsnd).comp ((measurable_const (a := ())).prodMk hfilter)
      have happend := measurable_list_append.comp (measurable_snd.prodMk htargets)
      exact measurable_fst.prodMk (measurable_list_dedup.comp happend)
    have hbase : Measurable (fun v : Fin n → C × C => (List.ofFn v, [start])) :=
      (measurable_list_ofFn n).prodMk measurable_const
    have hiter (E : List (C × C)) : S^[n + 1] (E, [start]) = (E, (T E)^[n + 1] [start]) := by
      have h : Function.Semiconj (Prod.mk E) (T E) S := fun _ => rfl
      exact (h.iterate_right (n + 1) [start]).symm
    simpa only [Function.comp_def, hiter, reachableFrom, List.length_ofFn] using
      measurable_snd.comp ((hS.iterate (n + 1)).comp hbase)
  have hFilt : Measurable (fun ω => (V ω).filter
      (fun v => decide (v ∈ reachableFrom (E ω) start))) :=
    (measurable_list_filter (measurable_list_mem.comp measurable_swap)).comp
      ((hReach.comp hE).prodMk hV)
  simpa only [Set.preimage_ofPred_eq, List.mem_filter, decide_eq_true_eq, mem_reachableFrom_iff,
    and_assoc, and_comm, and_left_comm, GoalReached] using
    (measurableSet_list_exists_mem hgoal).preimage hFilt

/-- In a standard Borel configuration space, with measurable oracles
and a measurable goal, the sPRM success event is measurable. -/
theorem measurableSet_sprmSuccess {C : Type} [DecidableEq C] [MeasurableSpace C]
    [StandardBorelSpace C] {O : Oracles C} (hO : OraclesMeasurable O) (start : C)
    {goal : Set C} (hgoal : MeasurableSet goal) (N : ℕ) :
    MeasurableSet (sprmSuccess O start goal N) := by
  have hV : Measurable (fun ω : ℕ → C => sprmVertices O start (rawPrefix N ω)) :=
    (measurable_sprmVertices hO start).comp (measurable_rawPrefix N)
  have hE : Measurable (fun ω : ℕ → C => sprmEdges O start (rawPrefix N ω)) :=
    (measurable_sprmEdges hO start).comp (measurable_rawPrefix N)
  exact measurableSet_goalReached_preimage hV hE start hgoal

/-- In a standard Borel configuration space, with measurable oracles
and a measurable goal, the PRM* success event is measurable, with its
count-dependent radius. -/
theorem measurableSet_prmStarSuccess {C : Type} [DecidableEq C] [MeasurableSpace C]
    [StandardBorelSpace C] {O : Oracles C} (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ)
    (start : C) {goal : Set C} (hgoal : MeasurableSet goal) (N : ℕ) :
    MeasurableSet (prmStarSuccess O radiusOf start goal N) := by
  have hV : Measurable (fun ω : ℕ → C => prmStarVertices O start (rawPrefix N ω)) :=
    (measurable_prmStarVertices hO start).comp (measurable_rawPrefix N)
  have hE : Measurable
      (fun ω : ℕ → C => prmStarEdges O radiusOf start (rawPrefix N ω)) :=
    (measurable_prmStarEdges hO radiusOf start).comp (measurable_rawPrefix N)
  exact measurableSet_goalReached_preimage hV hE start hgoal

/-- In a standard Borel configuration space, with measurable oracles
and a measurable goal, the RRT success event is measurable. -/
theorem measurableSet_rrtSuccess {C : Type} [DecidableEq C] [MeasurableSpace C]
    [StandardBorelSpace C] {O : Oracles C} (hO : OraclesMeasurable O) (start : C)
    {goal : Set C} (hgoal : MeasurableSet goal) (N : ℕ) :
    MeasurableSet (rrtSuccess O start goal N) := by
  rw [rrtSuccess_eq_vertex_event]
  exact measurableSet_rrt_vertex_event hO start N hgoal

/-- In a standard Borel configuration space, with measurable oracles
and a measurable goal, the RRT* success event is measurable. -/
theorem measurableSet_rrtStarSuccess {C : Type} [DecidableEq C] [MeasurableSpace C]
    [StandardBorelSpace C] {O : Oracles C} (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ)
    (start : C) {goal : Set C} (hgoal : MeasurableSet goal) (N : ℕ) :
    MeasurableSet (rrtStarSuccess O radiusOf start goal N) := by
  rw [rrtStarSuccess_eq_vertex_event]
  exact measurableSet_rrtStar_vertex_event hO radiusOf start N hgoal

/-! ## Limit clauses and the raw clock -/

/-- For a sequence bounded by `1`, convergence to `1` is KF Definition 14's liminf
clause. -/
theorem tendsto_one_iff_liminf_eq_one {u : ℕ → ℝ≥0∞} (hu : ∀ n, u n ≤ 1) :
    Tendsto u atTop (𝓝 1) ↔ liminf u atTop = 1 := by
  constructor
  · intro h
    exact h.liminf_eq
  · intro h
    have hsup : limsup u atTop ≤ 1 :=
      limsup_le_of_le isCobounded_le_of_bot (Eventually.of_forall hu)
    exact tendsto_of_le_liminf_of_limsup_le (le_of_eq h.symm) hsup isBounded_le_of_top
      isBounded_ge_of_bot

/-- Limit-clause transport: under a probability measure, events containing success events
whose probabilities tend to `1` also have probabilities tending to `1`. This transports
only the limit clause. -/
theorem tendsto_found_of_success_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S F : ℕ → Set Ω} (hsub : ∀ N, S N ⊆ F N)
    (hS : Tendsto (fun N => μ (S N)) atTop (𝓝 1)) :
    Tendsto (fun N => μ (F N)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hS tendsto_const_nhds
    (Eventually.of_forall fun N => measure_mono (hsub N))
    (Eventually.of_forall fun N => prob_le_one)

/-- When the (measurable) collision test accepts a set of full sample
mass under the probability law `ν`, almost surely no raw prefix loses
a sample to the filter, simultaneously for every `N`. This is a
no-rejection identity, not a time change between raw and accepted samples. -/
theorem ae_rawPrefix_filter_eq {C : Type} [MeasurableSpace C] (O : Oracles C)
    (hfree : Measurable O.free) (ν : Measure C) [IsProbabilityMeasure ν]
    (hν : ν {x | O.free x = true} = 1) :
    ∀ᵐ ω ∂(streamLaw ν), ∀ N, (rawPrefix N ω).filter O.free = rawPrefix N ω := by
  have hmem : ∀ᵐ x ∂ν, O.free x = true :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun hfree measurable_const)).mpr hν
  have hcoord (i : ℕ) : ∀ᵐ ω ∂(streamLaw ν), O.free (ω i) = true :=
    ae_of_ae_map (f := fun ω : ℕ → C => ω i) (measurable_pi_apply i).aemeasurable
      (by rwa [streamLaw_map_eval ν i])
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω N
  rw [List.filter_eq_self, rawPrefix, List.forall_mem_ofFn_iff]
  exact fun i => hω _

/-! ## Euclidean box carrier -/

namespace SourceBox

/-- The box law transported to `EuclideanSpace ℝ (Fin d)` by `WithLp.toLp 2`. The map
preserves volume; it does not carry sup-metric balls to Euclidean balls. -/
noncomputable def euclidLaw {d : ℕ} (B : SourceBox d) : Measure (EuclideanSpace ℝ (Fin d)) :=
  B.law.map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))

/-- The Euclidean box law is a probability measure. -/
instance isProbabilityMeasure_euclidLaw {d : ℕ} (B : SourceBox d) :
    IsProbabilityMeasure B.euclidLaw := by
  unfold euclidLaw
  infer_instance

/-- The box in `EuclideanSpace ℝ (Fin d)`: the preimage of the box under `WithLp.ofLp`. -/
def euclidCarrier {d : ℕ} (B : SourceBox d) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' B.carrier

/-- The Euclidean box is the image of the box under `WithLp.toLp 2`. -/
theorem euclidCarrier_eq_image {d : ℕ} (B : SourceBox d) :
    B.euclidCarrier = (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) '' B.carrier := by
  rw [euclidCarrier]
  ext x
  exact ⟨fun hx => ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hx⟩ => hx ▸ hy⟩

/-- The Euclidean box is measurable. -/
theorem measurableSet_euclidCarrier {d : ℕ} (B : SourceBox d) :
    MeasurableSet B.euclidCarrier :=
  (PiLp.continuous_ofLp 2 _).measurable B.measurableSet_carrier

/-- The Euclidean box is bounded. -/
private theorem isBounded_euclidCarrier {d : ℕ} (B : SourceBox d) :
    Bornology.IsBounded B.euclidCarrier :=
  (PiLp.antilipschitzWith_ofLp 2 _).isBounded_preimage
    (Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _)

/-- The Euclidean box law is Lebesgue measure restricted to the Euclidean box and
normalized. -/
theorem euclidLaw_eq_cond {d : ℕ} (B : SourceBox d) :
    B.euclidLaw = ProbabilityTheory.cond volume B.euclidCarrier := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have hB := measurableSet_euclidCarrier B
  ext s hs
  rw [euclidLaw, law, Measure.map_apply hmp.measurable hs,
    ProbabilityTheory.cond_apply B.measurableSet_carrier, ProbabilityTheory.cond_apply hB,
    ← hmp.measure_preimage hB.nullMeasurableSet,
    ← hmp.measure_preimage (hB.inter hs).nullMeasurableSet]
  rfl

/-- The Euclidean box law is supported on the Euclidean box. -/
theorem euclidLaw_compl_euclidCarrier {d : ℕ} (B : SourceBox d) :
    B.euclidLaw B.euclidCarrierᶜ = 0 := by
  rw [euclidLaw_eq_cond, ProbabilityTheory.cond_apply (measurableSet_euclidCarrier B),
    Set.inter_compl_self, measure_empty, mul_zero]

/-- Under the stream law of the Euclidean box law, every raw sample is uniform on the
Euclidean box. -/
theorem isUniform_euclidSample {d : ℕ} (B : SourceBox d) (i : ℕ) :
    MeasureTheory.pdf.IsUniform (fun ω : ℕ → EuclideanSpace ℝ (Fin d) => ω i) B.euclidCarrier
      (streamLaw B.euclidLaw) volume := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  rw [streamLaw_map_eval]
  exact euclidLaw_eq_cond B

/-- The source domain of KF Section 2 on a box: the free set is the closure of an open
subset of the box, and the goal is open relative to the free set. Ambient openness of the
goal is a sufficient special case. -/
structure IsKFProblem {d : ℕ} (B : SourceBox d) (P : RegionProblem (EuclideanSpace ℝ (Fin d))) :
    Prop where
  /-- The free set is the closure of an open subset of the box. -/
  exists_isOpen : ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ U ⊆ B.euclidCarrier ∧
    P.free = closure U
  /-- The goal is open relative to the free set. -/
  goalRelOpen : P.IsGoalRelOpen

/-- The free set of a source problem has positive volume. -/
private theorem volume_free_pos {d : ℕ} (B : SourceBox d)
    {P : RegionProblem (EuclideanSpace ℝ (Fin d))} (hP : B.IsKFProblem P) :
    0 < volume P.free := by
  obtain ⟨U, hU, _, hfree⟩ := hP.exists_isOpen
  rw [hfree]
  exact (hU.measure_pos volume (closure_nonempty_iff.mp ⟨P.init, hfree ▸ P.init_mem⟩)).trans_le
    (measure_mono subset_closure)

/-- The free set of a source problem has finite volume. -/
private theorem volume_free_ne_top {d : ℕ} (B : SourceBox d)
    {P : RegionProblem (EuclideanSpace ℝ (Fin d))} (hP : B.IsKFProblem P) :
    volume P.free ≠ ⊤ := by
  obtain ⟨U, _, hUsub, hfree⟩ := hP.exists_isOpen
  rw [hfree]
  exact (B.isBounded_euclidCarrier.subset hUsub).closure.measure_lt_top.ne

/-- The free-set law of a source problem is a probability measure: the free set has
positive finite volume. -/
theorem isProbabilityMeasure_freeLaw {d : ℕ} (B : SourceBox d)
    {P : RegionProblem (EuclideanSpace ℝ (Fin d))} (hP : B.IsKFProblem P) :
    IsProbabilityMeasure P.freeLaw := by
  unfold RegionProblem.freeLaw
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite (ne_of_gt (volume_free_pos B hP))
    (volume_free_ne_top B hP)

/-- A robustly feasible source problem has a goal of positive mass under the free-set law,
by the goal ball and the support of the law. -/
theorem IsKFProblem.freeLaw_goal_pos {d : ℕ} {B : SourceBox d}
    {P : RegionProblem (EuclideanSpace ℝ (Fin d))} (hP : B.IsKFProblem P)
    (h : P.RobustlyFeasible) : 0 < P.freeLaw P.goal := by
  obtain ⟨U, _, _, hfree⟩ := hP.exists_isOpen
  obtain ⟨g, r, hr, hball⟩ := h.exists_ball_subset_goal hP.goalRelOpen
  unfold RegionProblem.freeLaw
  rw [ProbabilityTheory.cond_apply (hfree ▸ isClosed_closure.measurableSet),
    Set.inter_eq_self_of_subset_right P.goal_subset]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (volume_free_ne_top B hP))
    ((Metric.measure_ball_pos volume g hr).trans_le (measure_mono hball)).ne'

/-- A robustly feasible source problem has a goal of positive mass under the Euclidean box
law, by the goal ball and the support of the law. -/
theorem IsKFProblem.euclidLaw_goal_pos {d : ℕ} {B : SourceBox d}
    {P : RegionProblem (EuclideanSpace ℝ (Fin d))} (hP : B.IsKFProblem P)
    (h : P.RobustlyFeasible) : 0 < B.euclidLaw P.goal := by
  obtain ⟨U, hU, hUsub, hfree⟩ := hP.exists_isOpen
  obtain ⟨g, r, hr, hball⟩ := h.exists_ball_subset_goal hP.goalRelOpen
  have hg : g ∈ closure U := hfree ▸ P.goal_subset (hball (Metric.mem_ball_self hr))
  have hpos := (Metric.isOpen_ball.inter hU).measure_pos volume
    (mem_closure_iff_nhds.mp hg _ (Metric.ball_mem_nhds g hr))
  rw [euclidLaw_eq_cond, ProbabilityTheory.cond_apply (measurableSet_euclidCarrier B),
    Set.inter_comm B.euclidCarrier P.goal]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr B.isBounded_euclidCarrier.measure_lt_top.ne)
    (hpos.trans_le (measure_mono (Set.inter_subset_inter hball hUsub))).ne'

end SourceBox

/-! ## Native outputs and the Definition-14 limit clause -/

/-- The native sPRM graph of a problem, for problem-dependent oracles, rooted at the
initial configuration. -/
def sprmOutput {E : Type} [TopologicalSpace E] [DecidableEq E] (O : RegionProblem E → Oracles E)
    (P : RegionProblem E) (samples : List E) : PlannerGraph E :=
  (sprmVertices (O P) P.init samples, sprmEdges (O P) P.init samples)

/-- The native PRM* graph of a problem, for problem-dependent oracles, rooted at the
initial configuration. -/
def prmStarOutput {E : Type} [TopologicalSpace E] [DecidableEq E]
    (O : RegionProblem E → Oracles E) (radiusOf : ℕ → ℚ) (P : RegionProblem E)
    (samples : List E) : PlannerGraph E :=
  (prmStarVertices (O P) P.init samples, prmStarEdges (O P) radiusOf P.init samples)

/-- The native RRT tree of a problem, for problem-dependent oracles, rooted at the initial
configuration. -/
def rrtOutput {E : Type} [TopologicalSpace E] [DecidableEq E] (O : RegionProblem E → Oracles E)
    (P : RegionProblem E) (samples : List E) : PlannerGraph E :=
  rrt (O P) P.init samples

/-- The native RRT* vertex and edge lists of a problem, for problem-dependent oracles,
rooted at the initial configuration. -/
def rrtStarOutput {E : Type} [TopologicalSpace E] [DecidableEq E]
    (O : RegionProblem E → Oracles E) (radiusOf : ℕ → ℚ) (P : RegionProblem E)
    (samples : List E) : PlannerGraph E :=
  ((rrtStar (O P) radiusOf P.init samples).1, (rrtStar (O P) radiusOf P.init samples).2.1)

/-- The stream law assigns probability at most `1` to any event. -/
private theorem streamLaw_apply_le_one {C : Type*} [MeasurableSpace C] {ν : Measure C}
    (hν : IsProbabilityMeasure ν) (s : Set (ℕ → C)) :
    @streamLaw _ _ ν hν s ≤ 1 := by
  have hS := @isProbabilityMeasure_streamLaw _ _ ν hν
  have hZ := @instIsZeroOrProbabilityMeasureOfIsProbabilityMeasure _ _ _ hS
  exact @prob_le_one _ _ _ hZ _

/-- KF Definition 14's liminf clause is convergence of the success
probabilities to `1`. For unrestricted `output` the two sides compare
outer measures of the success events unless those events are
measurable. -/
theorem kf_graph_success_liminf_eq_one_iff_tendsto {d : ℕ} (B : SourceBox d)
    (output : RegionProblem (EuclideanSpace ℝ (Fin d)) → List (EuclideanSpace ℝ (Fin d)) →
      PlannerGraph (EuclideanSpace ℝ (Fin d))) :
    (∀ (P : RegionProblem (EuclideanSpace ℝ (Fin d))) (hP : B.IsKFProblem P),
        P.RobustlyFeasible →
        liminf (fun N => (@streamLaw _ _ P.freeLaw (B.isProbabilityMeasure_freeLaw hP))
          {ω | GoalReached (output P (rawPrefix N ω)).1 (output P (rawPrefix N ω)).2 P.init
            P.goal}) atTop = 1) ↔
      ∀ (P : RegionProblem (EuclideanSpace ℝ (Fin d))) (hP : B.IsKFProblem P),
        P.RobustlyFeasible →
        Tendsto (fun N => (@streamLaw _ _ P.freeLaw (B.isProbabilityMeasure_freeLaw hP))
          {ω | GoalReached (output P (rawPrefix N ω)).1 (output P (rawPrefix N ω)).2 P.init
            P.goal}) atTop (𝓝 1) := by
  constructor
  · intro h P hP hR
    refine (tendsto_one_iff_liminf_eq_one ?_).mpr (h P hP hR)
    exact fun N => streamLaw_apply_le_one (B.isProbabilityMeasure_freeLaw hP) _
  · intro h P hP hR
    refine (tendsto_one_iff_liminf_eq_one ?_).mp (h P hP hR)
    exact fun N => streamLaw_apply_le_one (B.isProbabilityMeasure_freeLaw hP) _

end Cslib.Planning.MotionPlanning.SamplingPlanners
