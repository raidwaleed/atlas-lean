/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
import MathlibExt.Analysis.FunctionalAnalysis.EberleinSmulian
import MathlibExt.Analysis.FunctionalAnalysis.MilmanPettis

@[expose] public section

open MeasureTheory
open scoped ENNReal
open scoped Pointwise

namespace MathlibExt.Analysis.FunctionalAnalysis.DunfordPettisWanted

open Filter Topology

/-- Weakly compact sets are norm bounded. -/
private theorem dpc_isBounded_preimage_toWeakSpace_of_isCompact
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set (WeakSpace ℝ X)} (hK : IsCompact K) :
    Bornology.IsBounded ((toWeakSpace ℝ X) ⁻¹' K) := by
  have hpt : ∀ φ : StrongDual ℝ X, ∃ C, ∀ x : ↥((toWeakSpace ℝ X) ⁻¹' K),
      ‖NormedSpace.inclusionInDoubleDual ℝ X x.val φ‖ ≤ C := by
    intro φ
    have hcont : Continuous (fun k : WeakSpace ℝ X => φ ((toWeakSpace ℝ X).symm k)) :=
      WeakBilin.eval_continuous _ φ
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨C, fun x => hC _ x.property⟩
  obtain ⟨M, hM⟩ := banach_steinhaus
    (g := fun x : ↥((toWeakSpace ℝ X) ⁻¹' K) =>
      NormedSpace.inclusionInDoubleDual ℝ X x.val) hpt
  exact isBounded_iff_forall_norm_le.mpr ⟨M, fun x hx =>
    ((NormedSpace.inclusionInDoubleDualLi ℝ).norm_map x).symm.trans_le (hM ⟨x, hx⟩)⟩

/-- Bidual half of Grothendieck's criterion. -/
private theorem dpc_closure_image_inclusionInDoubleDualWeak_subset_range_of_approx
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : Set (WeakSpace ℝ X)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set (WeakSpace ℝ X), IsCompact K ∧
      ∀ x : X, toWeakSpace ℝ X x ∈ S →
        ∃ y : X, toWeakSpace ℝ X y ∈ K ∧ ‖x - y‖ ≤ ε) :
    closure (NormedSpace.inclusionInDoubleDualWeak ℝ X '' S) ⊆
      Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ X) := by
  set J := NormedSpace.inclusionInDoubleDualWeak ℝ X
  have hJ : ∀ y : X, WeakDual.toStrongDual (J (toWeakSpace ℝ X y)) =
      NormedSpace.inclusionInDoubleDual ℝ X y := fun y =>
    ContinuousLinearMap.ext fun φ => NormedSpace.inclusionInDoubleDualWeak_apply_apply ℝ X _ φ
  have hball : ∀ (F : StrongDual ℝ (StrongDual ℝ X)) (r : ℝ),
      F ∈ Metric.closedBall 0 r ↔ ‖F‖ ≤ r := fun F r => by
    rw [Metric.mem_closedBall, dist_eq_norm F 0, sub_zero F]
  have hiso : Isometry (NormedSpace.inclusionInDoubleDual ℝ X) :=
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).isometry
  intro Φ hΦ
  -- `Φ` is a norm limit of points of the double dual coming from `X`, whose image is closed.
  have hmem : WeakDual.toStrongDual Φ ∈
      closure (Set.range (NormedSpace.inclusionInDoubleDual ℝ X)) := by
    refine (SeminormedAddCommGroup.mem_closure_iff (a := WeakDual.toStrongDual Φ)
      (s := Set.range (NormedSpace.inclusionInDoubleDual ℝ X))).2 fun ε hε => ?_
    obtain ⟨K, hK, happrox⟩ := h (ε / 2) (half_pos hε)
    have hsub : J '' S ⊆ J '' K + WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) (ε / 2) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, rfl⟩ := (toWeakSpace ℝ X).surjective w
      obtain ⟨y, hy, hxy⟩ := happrox x hw
      refine ⟨_, ⟨_, hy, rfl⟩, J (toWeakSpace ℝ X (x - y)), ?_, ?_⟩
      · rw [Set.mem_preimage, hJ]
        exact (hball _ _).2 ((NormedSpace.double_dual_bound ℝ X _).trans hxy)
      · change J _ + J _ = J _
        rw [← map_add, ← map_add, add_sub_cancel]
    obtain ⟨_, ⟨k, -, rfl⟩, b, hb, rfl⟩ := closure_minimal hsub
      ((hK.image J.continuous).add (WeakDual.isCompact_closedBall
        (0 : StrongDual ℝ (StrongDual ℝ X)) _)).isClosed hΦ
    obtain ⟨y, rfl⟩ := (toWeakSpace ℝ X).surjective k
    refine ⟨_, ⟨y, rfl⟩, ?_⟩
    change ‖WeakDual.toStrongDual (J _ + b) - _‖ < ε
    rw [map_add, hJ, add_sub_cancel_left]
    exact ((hball _ _).1 hb).trans_lt (half_lt_self hε)
  obtain ⟨x, hx⟩ := hiso.isClosedEmbedding.isClosed_range.closure_subset hmem
  exact ⟨toWeakSpace ℝ X x, by rw [← WeakDual.toStrongDual_inj, hJ, hx]⟩

/-- Grothendieck's criterion. -/
private theorem dpc_isCompact_closure_weakSpace_of_approx
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : Set (WeakSpace ℝ X)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set (WeakSpace ℝ X), IsCompact K ∧
      ∀ x : X, toWeakSpace ℝ X x ∈ S →
        ∃ y : X, toWeakSpace ℝ X y ∈ K ∧ ‖x - y‖ ≤ ε) :
    IsCompact (closure S) := by
  refine NormedSpace.isCompact_closure_of_isBounded _ _ _ ?_
    (dpc_closure_image_inclusionInDoubleDualWeak_subset_range_of_approx h)
  obtain ⟨K, hKcomp, happrox⟩ := h 1 one_pos
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1
    (dpc_isBounded_preimage_toWeakSpace_of_isCompact hKcomp)
  refine isBounded_iff_forall_norm_le.2 ⟨M + 1, fun x hx => ?_⟩
  obtain ⟨y, hyK, hxy⟩ := happrox x hx
  linarith [hM y hyK, norm_sub_norm_le x y]

/-- Closed balls of uniformly convex Banach spaces are relatively weakly compact. -/
private theorem dpc_isCompact_closure_toWeakSpace_closedBall
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [UniformConvexSpace H] [CompleteSpace H]
    (r : ℝ) :
    IsCompact (closure (toWeakSpace ℝ H '' Metric.closedBall 0 r)) := by
  refine NormedSpace.isCompact_closure_of_isBounded _ _ _ ?_ fun Φ _ => ?_
  · rw [Set.preimage_image_eq _ (toWeakSpace ℝ H).injective]
    exact Metric.isBounded_closedBall
  · obtain ⟨x, hx⟩ := MathlibExt.Analysis.FunctionalAnalysis.MilmanPettisWanted.milman_pettis
      (WeakDual.toStrongDual Φ)
    exact ⟨toWeakSpace ℝ H x, (WeakDual.toStrongDual_inj _ _).1 (ContinuousLinearMap.ext fun φ =>
      (NormedSpace.inclusionInDoubleDualWeak_apply_apply ℝ H _ φ).trans (hx φ).symm)⟩

/-- The `L² → L¹` inclusion as a continuous linear map. -/
private noncomputable def dpcLpTwoToLpOneCLM
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] :
    (Lp ℝ 2 μ) →L[ℝ] (Lp ℝ 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun g => ((Lp.memLp g).mono_exponent one_le_two).toLp (⇑g)
      map_add' := fun g₁ g₂ => (MemLp.toLp_congr _ _ (Lp.coeFn_add g₁ g₂)).trans
        (MemLp.toLp_add ((Lp.memLp g₁).mono_exponent one_le_two)
          ((Lp.memLp g₂).mono_exponent one_le_two))
      map_smul' := fun c g => (MemLp.toLp_congr _ _ (Lp.coeFn_smul c g)).trans
        (MemLp.toLp_const_smul c ((Lp.memLp g).mono_exponent one_le_two)) }
    (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal fun g => by
      change ‖((Lp.memLp g).mono_exponent one_le_two).toLp (⇑g)‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top g)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness)))
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (Lp.aestronglyMeasurable g))

/-- CoeFn lemma. -/
private theorem dpcLpTwoToLpOneCLM_coeFn
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (g : Lp ℝ 2 μ) : ⇑(dpcLpTwoToLpOneCLM (μ := μ) g) =ᵐ[μ] ⇑g :=
  MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent one_le_two)

/-- Truncation approximants. -/
private theorem dpc_truncation_mem_closedBall_and_dist
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (v : Lp ℝ 1 μ) (C : NNReal) :
    ∃ G : Lp ℝ 2 μ,
      ‖G‖ ≤ measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹ * (C : ℝ) ∧
      ‖v - dpcLpTwoToLpOneCLM (μ := μ) G‖ ≤
        (eLpNorm ({x | C ≤ ‖v x‖₊}.indicator ⇑v) 1 μ).toReal := by
  set A : Set α := {x | C ≤ ‖v x‖₊}
  have hAmeas : MeasurableSet A :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable v).measurable.nnNorm
  have hbnd : ∀ x, ‖Aᶜ.indicator ⇑v x‖ ≤ (C : ℝ) := by
    intro x
    by_cases hx : x ∈ A
    · simp [Set.indicator, hx]
    · rw [Set.indicator_of_mem (Set.mem_compl hx)]
      exact_mod_cast (not_le.1 hx).le
  have hGmem : MemLp (Aᶜ.indicator ⇑v) 2 μ := MemLp.of_bound
    ((Lp.aestronglyMeasurable v).indicator hAmeas.compl) _ (Filter.Eventually.of_forall hbnd)
  refine ⟨hGmem.toLp _, Lp.norm_le_of_ae_bound C.2 ?_, ?_⟩
  · filter_upwards [MemLp.coeFn_toLp hGmem] with x hx
    rw [hx]
    exact hbnd x
  · have hAind : MemLp (A.indicator ⇑v) 1 μ := MemLp.indicator hAmeas.nullMeasurableSet (Lp.memLp v)
    have heq : v - dpcLpTwoToLpOneCLM (hGmem.toLp (Aᶜ.indicator ⇑v)) = hAind.toLp _ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub v (dpcLpTwoToLpOneCLM (hGmem.toLp (Aᶜ.indicator ⇑v))),
        dpcLpTwoToLpOneCLM_coeFn (hGmem.toLp (Aᶜ.indicator ⇑v)),
        MemLp.coeFn_toLp hGmem, MemLp.coeFn_toLp hAind] with x hx1 hx2 hx3 hx4
      rw [hx1, Pi.sub_apply, hx2, hx3, hx4, Set.indicator_compl, Pi.sub_apply, sub_sub_cancel]
    rw [heq]
    exact (Lp.norm_toLp _ _).le

/-- Forward direction. -/
private theorem dpc_isCompact_closure_of_uniformIntegrable_Lp
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ι : Type*} {u : ι → Lp ℝ 1 μ}
    (hu : UniformIntegrable (fun i ↦ ⇑(u i)) 1 μ) :
    IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' Set.range u)) := by
  refine dpc_isCompact_closure_weakSpace_of_approx fun ε hε => ?_
  obtain ⟨C, hC⟩ := UniformIntegrable.spec one_ne_zero ENNReal.one_ne_top hu
    (ENNReal.ofReal_pos.mpr hε)
  refine ⟨WeakSpace.map dpcLpTwoToLpOneCLM ''
      closure (toWeakSpace ℝ (Lp ℝ 2 μ) ''
        Metric.closedBall 0 (measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹ * (C : ℝ))),
    (dpc_isCompact_closure_toWeakSpace_closedBall _).image
      (WeakSpace.map dpcLpTwoToLpOneCLM).continuous, ?_⟩
  rintro x ⟨_, ⟨i, rfl⟩, hzx⟩
  obtain rfl := (toWeakSpace ℝ (Lp ℝ 1 μ)).injective hzx
  obtain ⟨G, hGball, hGdist⟩ := dpc_truncation_mem_closedBall_and_dist (u i) C
  exact ⟨dpcLpTwoToLpOneCLM G, ⟨toWeakSpace ℝ (Lp ℝ 2 μ) G,
    subset_closure (Set.mem_image_of_mem _ (mem_closedBall_zero_iff.2 hGball)),
    WeakSpace.map_apply _ _⟩, hGdist.trans (ENNReal.toReal_le_of_le_ofReal hε.le (hC i))⟩

/-- Set integrals as elements of the dual of `L¹`. -/
private noncomputable def dpcSetIntegralL1CLM
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (s : Set α) :
    StrongDual ℝ (Lp ℝ 1 μ) :=
  L1.integralCLM.comp (LpToLpRestrictCLM α ℝ ℝ μ 1 s)

/-- Apply lemma. -/
private theorem dpcSetIntegralL1CLM_apply
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (s : Set α)
    (v : Lp ℝ 1 μ) :
    dpcSetIntegralL1CLM (μ := μ) s v = ∫ x in s, v x ∂μ := by
  change L1.integralCLM (LpToLpRestrictCLM α ℝ ℝ μ 1 s v) = ∫ x in s, v x ∂μ
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s v)

/-- Sign split. -/
private theorem dpc_exists_subset_abs_setIntegral_ge_half
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : α → ℝ} (hv : StronglyMeasurable v) (hvi : Integrable v μ)
    {C : Set α} (hC : MeasurableSet C) :
    ∃ D : Set α, MeasurableSet D ∧ D ⊆ C ∧
      (1 / 2 : ℝ) * (∫ x in C, |v x| ∂μ) ≤ |∫ x in D, v x ∂μ| := by
  have hP : MeasurableSet {x | 0 ≤ v x} := measurableSet_le measurable_const hv.measurable
  by_contra! h
  have h1 := h _ (hC.inter hP) Set.inter_subset_left
  have h2 := h _ (hC.diff hP) Set.sdiff_subset
  have e1 : ∫ x in C ∩ {x | 0 ≤ v x}, |v x| ∂μ = ∫ x in C ∩ {x | 0 ≤ v x}, v x ∂μ :=
    setIntegral_congr_fun (hC.inter hP) fun x hx => abs_of_nonneg hx.2
  have e2 : ∫ x in C \ {x | 0 ≤ v x}, |v x| ∂μ = -∫ x in C \ {x | 0 ≤ v x}, v x ∂μ := by
    rw [← integral_neg]
    exact setIntegral_congr_fun (hC.diff hP) fun x hx => abs_of_neg (not_le.1 hx.2)
  linarith [integral_inter_add_sdiff (s := C) hP hvi.abs.integrableOn,
    le_abs_self (∫ x in C ∩ {x | 0 ≤ v x}, v x ∂μ), neg_le_abs (∫ x in C \ {x | 0 ≤ v x}, v x ∂μ)]

/-- For real `v` in `L¹(μ)` and any set `s`, the `L¹` seminorm of `v` over `μ` restricted to `s` is
the Bochner integral of `|v|` over `s`. -/
private theorem dpc_eLpNorm_one_restrict
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {v : α → ℝ} (hv : MemLp v 1 μ) (s : Set α) :
    eLpNorm v 1 (μ.restrict s) = ENNReal.ofReal (∫ x in s, |v x| ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable.restrict]
  exact (ofReal_integral_norm_eq_lintegral_eNorm (memLp_one_iff_integrable.1 hv).restrict).symm

/-- Subsequence with geometrically small measures relative to per-index moduli. -/
private theorem dpc_exists_seq_small_measure
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → Set α}
    (hμ : ∀ n, μ (s n) ≤ (4⁻¹ : ℝ≥0∞) ^ n)
    {δ : ℕ → ℝ≥0∞} (hδpos : ∀ x, 0 < δ x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ m n, m < n → μ (s (φ n)) ≤ (2⁻¹ : ℝ≥0∞) ^ (φ n + 1) * δ (φ m) := by
  have h42 : (4⁻¹ : ℝ≥0∞) = 2⁻¹ * 2⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have hev : ∀ x : ℕ, ∀ᶠ y in atTop, x < y ∧ μ (s y) ≤ (2⁻¹ : ℝ≥0∞) ^ (y + 1) * δ x := by
    intro x
    filter_upwards [eventually_gt_atTop x, (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      ENNReal.one_half_lt_one).eventually_le_const (ENNReal.mul_pos (by simp)
        (hδpos x).ne' : 0 < 2⁻¹ * δ x)] with y hxy hy
    refine ⟨hxy, (hμ y).trans ?_⟩
    rw [h42, mul_pow, pow_succ, mul_assoc]
    gcongr
  obtain ⟨φ, -, hφr⟩ := exists_seq_of_forall_finset_exists (fun _ : ℕ => True) _ fun σ _ =>
    (((Filter.eventually_all_finset σ).mpr fun x _ => hev x).exists).imp fun _ hy => ⟨trivial, hy⟩
  exact ⟨φ, fun a b hab => (hφr a b hab).1, fun m n hmn => (hφr m n hmn).2⟩

/-- Disjointification. -/
private theorem dpc_exists_disjoint_of_small_sets
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : ℕ → α → ℝ} (hv : ∀ n, MemLp (v n) 1 μ)
    {s : ℕ → Set α} (hs : ∀ n, MeasurableSet (s n))
    (hμ : ∀ n, μ (s n) ≤ (4⁻¹ : ℝ≥0∞) ^ n)
    {η : ℝ} (hη : 0 < η)
    (hmass : ∀ n, η ≤ ∫ x in s n, |v n x| ∂μ) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ C : ℕ → Set α,
      (∀ j, MeasurableSet (C j)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      ∀ j, η / 2 ≤ ∫ x in C j, |v (φ j) x| ∂μ := by
  choose δ hδpos hδ using fun n => (hv n).eLpNorm_indicator_le le_rfl ENNReal.one_ne_top
    (ENNReal.ofReal_pos.mpr (half_pos hη))
  obtain ⟨φ, hφm, hφb⟩ := dpc_exists_seq_small_measure hμ hδpos
  have hUmeas : ∀ j, MeasurableSet (⋃ l, s (φ (l + j + 1))) :=
    fun j => MeasurableSet.iUnion (fun l => hs _)
  have hUle : ∀ j, μ (⋃ l, s (φ (l + j + 1))) ≤ δ (φ j) := by
    intro j
    have hinj : Function.Injective (fun l => φ (l + j + 1)) := fun a b hab => by
      have := hφm.injective hab
      omega
    calc μ (⋃ l, s (φ (l + j + 1)))
        ≤ ∑' l, (2⁻¹ : ℝ≥0∞) ^ (φ (l + j + 1) + 1) * δ (φ j) := (measure_iUnion_le _).trans
          (tsum_le_tsum fun l => hφb j (l + j + 1) (by omega))
      _ ≤ (∑' m, (2⁻¹ : ℝ≥0∞) ^ (m + 1)) * δ (φ j) := by
          rw [ENNReal.tsum_mul_right]
          exact mul_le_mul' (tsum_comp_le_tsum_of_injective hinj
            fun m => (2⁻¹ : ℝ≥0∞) ^ (m + 1)) le_rfl
      _ = δ (φ j) := by
          rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hsmall : ∀ j,
      ∫ x in s (φ j) ∩ ⋃ l, s (φ (l + j + 1)), |v (φ j) x| ∂μ ≤ η / 2 := by
    intro j
    have hT := ((hs (φ j)).inter (hUmeas j)).nullMeasurableSet (μ := μ)
    refine (ENNReal.ofReal_le_ofReal_iff (half_pos hη).le).mp ?_
    rw [← dpc_eLpNorm_one_restrict (hv _), ← eLpNorm_indicator_eq_eLpNorm_restrict hT]
    exact hδ (φ j) _ hT ((measure_mono Set.inter_subset_right).trans (hUle j))
  have hdisj : ∀ a b : ℕ, a < b → Disjoint (s (φ a) \ ⋃ l, s (φ (l + a + 1)))
      (s (φ b) \ ⋃ l, s (φ (l + b + 1))) := fun a b hab =>
    Set.disjoint_left.2 fun x hxa hxb => hxa.2 (Set.mem_iUnion.2 ⟨b - a - 1, by
      rw [show b - a - 1 + a + 1 = b by omega]
      exact hxb.1⟩)
  refine ⟨φ, hφm, fun j => s (φ j) \ ⋃ l, s (φ (l + j + 1)), fun j => (hs _).diff (hUmeas j),
    fun a b hab => hab.lt_or_gt.elim (hdisj a b) fun h => (hdisj b a h).symm, fun j => ?_⟩
  linarith [hsmall j, hmass (φ j), integral_inter_add_sdiff (s := s (φ j)) (hUmeas j)
    (memLp_one_iff_integrable.1 (hv (φ j))).abs.integrableOn]

/-- Index extraction for the gliding hump (tail moduli plus subsequence). -/
private theorem dpc_gliding_hump_index
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : ℕ → α → ℝ} (hw : ∀ k, Integrable (w k) μ)
    {D : ℕ → Set α} (hDm : ∀ k, MeasurableSet (D k))
    (hDdisj : Pairwise (Function.onFun Disjoint D))
    {η : ℝ} (hη : 0 < η)
    (htend : ∀ A : Set α, MeasurableSet A →
      Filter.Tendsto (fun k ↦ ∫ x in A, w k x ∂μ) Filter.atTop (𝓝 0)) :
    ∃ N : ℕ → ℕ, ∃ j : ℕ → ℕ, StrictMono j ∧
      (∀ c, ∫ x in ⋃ k, D (k + N c), |w c x| ∂μ < η / 4) ∧
      ∀ m n, m < n → N (j m) ≤ j n ∧
        |∫ x in D (j m), w (j n) x ∂μ| ≤ (η / 8) * (1 / 2) ^ (j m) := by
  have hN : ∀ c, ∃ N, ∫ x in (⋃ k, D (k + N)), |w c x| ∂μ < η / 4 := by
    intro c
    obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add fun k => ∫ x in D k, |w c x| ∂μ).eventually_lt_const
      (by linarith : 0 < η / 4)).exists
    refine ⟨N, ?_⟩
    rwa [integral_iUnion (fun k => hDm _) (hDdisj.comp_of_injective (add_left_injective N))
      (hw c).abs.integrableOn]
  choose N hN using hN
  have hev : ∀ x : ℕ, ∀ᶠ y in atTop,
      x < y ∧ N x ≤ y ∧ |∫ x_ in D x, w y x_ ∂μ| ≤ (η / 8) * (1 / 2) ^ x := by
    intro x
    have hev3 := (htend (D x) (hDm x)).abs.eventually_le_const
      (by simpa using hη : |(0 : ℝ)| < (η / 8) * (1 / 2) ^ x)
    filter_upwards [eventually_gt_atTop x, eventually_ge_atTop (N x), hev3] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨j, -, hjr⟩ := exists_seq_of_forall_finset_exists (fun _ : ℕ => True) _ fun σ _ =>
    (((Filter.eventually_all_finset σ).mpr fun x _ => hev x).exists).imp fun _ hy => ⟨trivial, hy⟩
  exact ⟨N, j, fun a b hab => (hjr a b hab).1, hN, fun m n hmn => (hjr m n hmn).2⟩

/-- Gliding hump. -/
private theorem dpc_false_of_gliding_hump
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : ℕ → α → ℝ} (hw : ∀ k, Integrable (w k) μ)
    {D : ℕ → Set α} (hDm : ∀ k, MeasurableSet (D k))
    (hDdisj : Pairwise (Function.onFun Disjoint D))
    {η : ℝ} (hη : 0 < η)
    (hmass : ∀ k, η ≤ |∫ x in D k, w k x ∂μ|)
    (htend : ∀ A : Set α, MeasurableSet A →
      Filter.Tendsto (fun k ↦ ∫ x in A, w k x ∂μ) Filter.atTop (𝓝 0)) :
    False := by
  obtain ⟨N, j, hjm, hNmod, hjrel⟩ :=
    dpc_gliding_hump_index hw hDm hDdisj hη htend
  have hd : Pairwise (Function.onFun Disjoint fun l => D (j l)) :=
    hDdisj.comp_of_injective hjm.injective
  obtain ⟨m, hm⟩ := (((htend _ (MeasurableSet.iUnion fun l => hDm (j l))).comp
    hjm.tendsto_atTop).abs.eventually_lt_const (by simpa using hη : |(0 : ℝ)| < η / 2)).exists
  rw [Function.comp_apply] at hm
  -- Split the integral over the union at the index `m`.
  have hS := hasSum_integral_iUnion (f := w (j m)) (fun l => hDm (j l)) hd (hw _).integrableOn
  have hsplit := hS.summable.sum_add_tsum_nat_add (m + 1)
  rw [hS.tsum_eq, Finset.sum_range_succ, ← integral_iUnion (fun _ => hDm _)
    (hd.comp_of_injective (add_left_injective (m + 1))) (hw _).integrableOn] at hsplit
  have htail : |∫ x in ⋃ k, D (j (k + (m + 1))), w (j m) x ∂μ| ≤ η / 4 := by
    have hsub : ⋃ k, D (j (k + (m + 1))) ⊆ ⋃ k, D (k + N (j m)) := Set.iUnion_subset fun k => by
      have h1 := (hjrel m (k + (m + 1)) (by omega)).1
      simpa only [Nat.sub_add_cancel h1] using
        Set.subset_iUnion (fun i => D (i + N (j m))) (j (k + (m + 1)) - N (j m))
    exact abs_integral_le_integral_abs.trans ((setIntegral_mono_set (hw _).abs.integrableOn
      (Filter.Eventually.of_forall fun x => abs_nonneg _)
      (Filter.Eventually.of_forall hsub)).trans (hNmod (j m)).le)
  have hhead : |∑ l ∈ Finset.range m, ∫ x in D (j l), w (j m) x ∂μ| ≤ η / 4 := by
    calc _ ≤ ∑ l ∈ Finset.range m, (η / 8) * (1 / 2) ^ l := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          refine (hjrel l m (Finset.mem_range.mp hl)).2.trans ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hjm.id_le l)) (by linarith)
      _ ≤ (η / 8) * 2 := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((summable_geometric_two.sum_le_tsum _
            fun i _ => by positivity).trans_eq tsum_geometric_two) (by linarith)
      _ = η / 4 := by ring
  rw [abs_lt] at hm
  rw [abs_le] at htail hhead
  rcases le_abs.1 (hmass (j m)) with h | h <;> linarith

/-- Weakly null sequences have vanishing mass on small sets. -/
private theorem dpc_tendsto_eLpNorm_restrict_of_weakly_null
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : ℕ → Lp ℝ 1 μ}
    (hv : ∀ φ : StrongDual ℝ (Lp ℝ 1 μ),
      Filter.Tendsto (fun k ↦ φ (v k)) Filter.atTop (𝓝 0))
    {s : ℕ → Set α} (hs : ∀ k, MeasurableSet (s k))
    (hμ : ∀ k, μ (s k) ≤ (4⁻¹ : ℝ≥0∞) ^ k) :
    Filter.Tendsto (fun k ↦ eLpNorm (⇑(v k)) 1 (μ.restrict (s k)))
      Filter.atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra hnot
  obtain ⟨ψ, hψm, hψ⟩ := Filter.extraction_of_frequently_atTop (Filter.not_eventually.1 hnot)
  have htop : ε ≠ ⊤ := by
    rintro rfl
    exact hψ 0 le_top
  have hηpos : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
  have hmass : ∀ n, ε.toReal ≤ ∫ x in s (ψ n), |⇑(v (ψ n)) x| ∂μ := fun n => by
    have h := not_le.1 (hψ n)
    rw [dpc_eLpNorm_one_restrict (Lp.memLp _)] at h
    exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun x => abs_nonneg _) h.le
  obtain ⟨φ, hφm, C, hCmeas, hCdisj, hCmass⟩ :=
    dpc_exists_disjoint_of_small_sets (v := fun k => ⇑(v (ψ k)))
      (fun n => Lp.memLp _) (fun n => hs _) (fun n => (hμ _).trans
        (pow_le_pow_of_le_one zero_le (by norm_num) (hψm.id_le n))) hηpos hmass
  have hwint : ∀ k, Integrable (⇑(v (ψ (φ k)))) μ := fun k =>
    memLp_one_iff_integrable.mp (Lp.memLp _)
  choose D hDmeas hDsub hDint using fun j => dpc_exists_subset_abs_setIntegral_ge_half
    (Lp.stronglyMeasurable (v (ψ (φ j)))) (hwint j) (hCmeas j)
  refine dpc_false_of_gliding_hump (w := fun k => ⇑(v (ψ (φ k)))) hwint
    hDmeas (fun i j hne => Disjoint.mono (hDsub i) (hDsub j) (hCdisj hne))
    (by linarith : 0 < ε.toReal / 4) (fun k => by linarith [hCmass k, hDint k]) fun A hA => ?_
  simpa only [dpcSetIntegralL1CLM_apply, Function.comp_def] using
    (hv (dpcSetIntegralL1CLM (μ := μ) A)).comp (hψm.comp hφm).tendsto_atTop

/-- Reverse direction. -/
private theorem dpc_uniformIntegrable_of_isCompact_closure_Lp
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} {u : ι → Lp ℝ 1 μ}
    (hK : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' Set.range u))) :
    UniformIntegrable (fun i ↦ ⇑(u i)) 1 μ := by
  have hmem : ∀ i, toWeakSpace ℝ (Lp ℝ 1 μ) (u i) ∈
      closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' Set.range u) := fun i =>
    subset_closure (Set.mem_image_of_mem _ (Set.mem_range_self i))
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1
    (dpc_isBounded_preimage_toWeakSpace_of_isCompact hK)
  have hC : ∀ i, eLpNorm (⇑(u i)) 1 μ ≤ ENNReal.ofReal M := fun i => by
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u i)), ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal (hM _ (hmem i))
  refine ⟨?_, (iSup_le hC).trans_lt ENNReal.ofReal_lt_top⟩
  rw [unifIntegrable_iff']
  intro ε hε
  by_contra! hnot
  choose i s hs hμs hlt using fun n : ℕ => hnot ((4⁻¹ : ℝ≥0∞) ^ n) (ENNReal.pow_pos (by simp) n)
  obtain ⟨a, -, ψ, hψm, hlim⟩ :=
    MathlibExt.Analysis.FunctionalAnalysis.BanachSpaceWanted.eberlein_smulian.mp hK
      fun n => hmem (i n)
  set g : Lp ℝ 1 μ := (toWeakSpace ℝ (Lp ℝ 1 μ)).symm a with hgdef
  have hnull : ∀ f : StrongDual ℝ (Lp ℝ 1 μ),
      Filter.Tendsto (fun j => f (u (i (ψ j)) - g)) Filter.atTop (𝓝 0) := by
    intro f
    have hcont : Continuous (fun w : WeakSpace ℝ (Lp ℝ 1 μ) =>
        f ((toWeakSpace ℝ (Lp ℝ 1 μ)).symm w)) := WeakBilin.eval_continuous _ f
    simpa [hgdef] using ((hcont.tendsto a).comp hlim).sub_const (f g)
  have hN12 := dpc_tendsto_eLpNorm_restrict_of_weakly_null hnull (fun k => hs (ψ k)) fun k =>
    (hμs _).trans (pow_le_pow_of_le_one zero_le (by norm_num) (hψm.id_le k))
  have hg0 : Filter.Tendsto
      (fun k ↦ eLpNorm (⇑g) 1 (μ.restrict (s (ψ k)))) Filter.atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε' hε' => ?_
    obtain ⟨δ, hδpos', hδ⟩ :=
      (Lp.memLp g).eLpNorm_indicator_le le_rfl ENNReal.one_ne_top hε'
    filter_upwards [((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 4⁻¹) (by norm_num)).comp
      hψm.tendsto_atTop).eventually_le_const hδpos'] with k hk
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (hs _).nullMeasurableSet]
    exact hδ _ (hs _).nullMeasurableSet ((hμs _).trans hk)
  have hleF : ∀ k, eLpNorm ⇑(u (i (ψ k))) 1 (μ.restrict (s (ψ k)))
      ≤ eLpNorm ⇑(u (i (ψ k)) - g) 1 (μ.restrict (s (ψ k)))
        + eLpNorm ⇑g 1 (μ.restrict (s (ψ k))) := by
    intro k
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_add_le le_rfl)
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (u (i (ψ k))) g)] with x hx
    rw [Pi.add_apply, hx]
    exact (sub_add_cancel _ _).symm
  have hsum := hN12.add hg0
  rw [add_zero] at hsum
  obtain ⟨k, hk⟩ := (hsum.eventually_lt_const hε).exists
  exact lt_irrefl ε ((hlt (ψ k)).trans ((hleF k).trans_lt hk))

/--
**Dunford–Pettis weak compactness criterion.** Let $\mu$ be a finite measure on a measurable
space $\alpha$ and let $(f_i)_{i \in \iota}$ be a family of integrable real functions on $\alpha$.
The family is uniformly integrable, meaning that it is bounded in $L^1(\mu)$ and that for every
$\varepsilon > 0$ there is $\delta > 0$ with $\int_s |f_i| \, d\mu \le \varepsilon$ for every $i$
and every measurable set $s$ with $\mu(s) \le \delta$, if and only if the closure of the set of
classes $\{[f_i] : i \in \iota\}$ in the weak topology of $L^1(\mu)$ is weakly compact.

Proves `Wanted` entry `dunford_pettis_compactness`.

Source: N. Dunford and B. J. Pettis,
Linear Operations on Summable Functions, Trans. Amer. Math. Soc. 47 (1940), 323–392,
DOI 10.1090/S0002-9947-1940-0002020-4, criterion for weak compactness in `L¹`;
Dunford-Schwartz IV; Lean states finite-measure real `L¹` specialization with weak-space
closure characterization.
-/
public theorem dunford_pettis_compactness
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ι : Type*} (f : ι → α → ℝ) (hf : ∀ i, MemLp (f i) 1 μ) :
    UniformIntegrable f (1 : ℝ≥0∞) μ ↔
      IsCompact
        (closure
          (toWeakSpace ℝ (Lp ℝ 1 μ) '' Set.range (fun i => (hf i).toLp (f i))
            : Set (WeakSpace ℝ (Lp ℝ 1 μ)))) := by
  rw [uniformIntegrable_congr_ae
    (fun i => (MemLp.coeFn_toLp (hf i)).symm)]
  exact ⟨dpc_isCompact_closure_of_uniformIntegrable_Lp,
    dpc_uniformIntegrable_of_isCompact_closure_Lp⟩

end MathlibExt.Analysis.FunctionalAnalysis.DunfordPettisWanted
