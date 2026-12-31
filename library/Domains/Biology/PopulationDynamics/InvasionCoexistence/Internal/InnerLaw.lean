/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.DriftBounds
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import MathlibExt.MeasureTheory.OptimalTransport.Existence
import MathlibExt.MeasureTheory.OptimalTransport.WassersteinContraction

/-!
# Invariant laws from a moment bound

We take discrete averages for one time at a time. Commutation preserves the fixed points
already obtained, and compactness yields a common fixed point. This does not require
measurability of the transition family in time.
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}

/- The extended cost can be infinite off the region of interest. -/
theorem compact_moment_budget {c : State n m → ℝ≥0∞} (hc : Continuous c)
    (hp : ∀ j : ℕ, ∃ C : Set (State n m), IsCompact C ∧ ∀ z ∉ C, (j : ℝ≥0∞) ≤ c z)
    {B : ℝ≥0∞} (hB : B ≠ ∞) :
    IsCompact {μ : ProbabilityMeasure (State n m) | (∫⁻ z, c z ∂(μ : Measure _)) ≤ B} := by
  have hcl : IsClosed {μ : ProbabilityMeasure (State n m) | (∫⁻ z, c z ∂(μ : Measure _)) ≤ B} :=
    (MathlibExt.MeasureTheory.OptimalTransport.Existence.lowerSemicontinuous_lintegral
      hc).isClosed_preimage B
  rw [← hcl.closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨j, hj⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hB hε.ne')
  have hj₀ := (bot_le.trans_lt hj).ne'
  obtain ⟨C, hC, hcost⟩ := hp j
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  apply (ENNReal.mul_le_mul_iff_right hj₀ (ENNReal.natCast_ne_top _)).mp
  exact (mul_le_mul_right (measure_mono (show Cᶜ ⊆ {z | (j : ℝ≥0∞) ≤ c z} from hcost)) _).trans
    ((mul_meas_ge_le_lintegral hc.measurable _).trans (le_trans hμ
      ((ENNReal.div_le_iff_le_mul (.inl hε.ne') (.inr hj₀)).mp hj.le)))

private noncomputable def evolve (hK : Solves d K) (t : ℝ≥0)
    (μ : ProbabilityMeasure (State n m)) : ProbabilityMeasure (State n m) :=
  ⟨K t ∘ₘ (μ : Measure _), by have := hK.markov t; infer_instance⟩

private theorem continuous_evolve (hK : Solves d K) (hF : Feller K) (t : ℝ≥0) :
    Continuous (evolve hK t) := by
  have := hK.markov t
  refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr fun f => ?_
  let g := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => ∫ y, f y ∂K t z) (hF t f) ‖f‖ fun z => by
      simpa using norm_integral_le_of_norm_le_const (μ := K t z) (f := fun y => f y)
        (C := ‖f‖) (.of_forall fun y => f.norm_coe_le_norm y)
  convert ProbabilityMeasure.continuous_integral_boundedContinuousFunction g using 1
  funext μ
  change (∫ y, f y ∂(K t ∘ₘ (μ : Measure _))) = _
  exact Measure.integral_bind _ _ (f.integrable _)

/- Feller continuity makes invariance a closed condition for weak convergence. -/
theorem isClosed_invariant_laws (hK : Solves d K) (hF : Feller K) (t : ℝ≥0) :
    IsClosed {μ : ProbabilityMeasure (State n m) | (K t).Invariant (μ : Measure _)} := by
  have e : {μ : ProbabilityMeasure (State n m) | (K t).Invariant (μ : Measure _)} =
      {μ | evolve hK t μ = μ} := by
    ext μ
    exact ⟨fun h => ProbabilityMeasure.toMeasure_injective h,
      fun h => congrArg ProbabilityMeasure.toMeasure h⟩
  rw [e]
  exact isClosed_eq (continuous_evolve hK hF t) continuous_id

/- Discrete time averages commute with every transition. -/
private noncomputable def meanLaw (hK : Solves d K) (t : ℝ≥0)
    (μ : ProbabilityMeasure (State n m)) (j : ℕ) : ProbabilityMeasure (State n m) :=
  ⟨((j + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (j + 1), K (i • t) ∘ₘ (μ : Measure _), by
    have := hK.markov
    constructor
    simp only [smul_apply, smul_eq_mul, sum_apply, measure_univ, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩

private theorem comp_meanLaw (hK : Solves d K) (t s : ℝ≥0)
    (μ : ProbabilityMeasure (State n m)) (j : ℕ) :
    K s ∘ₘ (meanLaw hK t μ j : Measure _) =
      ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (j + 1), K (i • t + s) ∘ₘ (μ : Measure _) := by
  have h (i : ℕ) : K (i • t + s) ∘ₘ (μ : Measure _) = K s ∘ₘ (K (i • t) ∘ₘ (μ : Measure _)) := by
    rw [hK.add, Measure.comp_assoc]
  simp only [meanLaw, ProbabilityMeasure.coe_mk, h, Measure.comp_smul]
  congr 1
  ext A hA
  rw [Measure.bind_apply hA (K s).aemeasurable, lintegral_finsetSum_measure, sum_apply]
  exact Finset.sum_congr rfl fun i _ => (Measure.bind_apply hA (K s).aemeasurable).symm

private theorem meanLaw_invariant (hK : Solves d K) (t s : ℝ≥0)
    {μ : ProbabilityMeasure (State n m)} (hμ : (K s).Invariant (μ : Measure _)) (j : ℕ) :
    (K s).Invariant (meanLaw hK t μ j : Measure _) := by
  have h (i : ℕ) : K (i • t + s) ∘ₘ (μ : Measure _) = K (i • t) ∘ₘ (μ : Measure _) := by
    rw [add_comm, hK.add, ← Measure.comp_assoc, hμ.def]
  rw [Kernel.Invariant, comp_meanLaw]
  simp only [h]
  rfl

private theorem meanLaw_defect (hK : Solves d K) (t : ℝ≥0)
    (μ : ProbabilityMeasure (State n m)) (f : BoundedContinuousFunction (State n m) ℝ) (j : ℕ) :
    ‖(∫ z, f z ∂(K t ∘ₘ (meanLaw hK t μ j : Measure _))) -
      (∫ z, f z ∂(meanLaw hK t μ j : Measure _))‖ ≤ 1 / (j + 1 : ℝ) * (2 * ‖f‖) := by
  have := hK.markov
  let a (i : ℕ) := ∫ z, f z ∂(K (i • t) ∘ₘ (μ : Measure _))
  have ha (i : ℕ) : ‖a i‖ ≤ ‖f‖ := by
    simpa [a] using norm_integral_le_of_norm_le_const (μ := K (i • t) ∘ₘ (μ : Measure _))
      (f := fun z => f z) (C := ‖f‖) (.of_forall fun z => f.norm_coe_le_norm z)
  rw [comp_meanLaw]
  simp only [meanLaw, ProbabilityMeasure.coe_mk, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => f.integrable _), ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib, ← succ_nsmul]
  change ‖((j + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (j + 1), (a (i + 1) - a i)‖ ≤ _
  rw [Finset.sum_range_sub, norm_mul, Real.norm_eq_abs, abs_inv, Nat.abs_cast,
    Nat.cast_add_one, ← one_div]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [two_mul]
  exact add_le_add (ha _) (ha _)

/- Weak limits of these averages are fixed by the transition used for averaging. -/
private theorem invariant_of_meanLaw_limit (hK : Solves d K) (hF : Feller K) (t : ℝ≥0)
    {μ ν : ProbabilityMeasure (State n m)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : Tendsto (meanLaw hK t μ ∘ φ) atTop (𝓝 ν)) : (K t).Invariant (ν : Measure _) := by
  have := hK.markov t
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => sub_eq_zero.mp ?_
  have h₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (((continuous_evolve hK hF t).tendsto ν).comp h) f
  have h₂ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  have h₃ : Tendsto (fun j : ℕ => 1 / (j + 1 : ℝ) * (2 * ‖f‖)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 * ‖f‖)
  exact tendsto_nhds_unique (h₁.sub h₂) (squeeze_zero_norm
    (fun j => meanLaw_defect hK t μ f (φ j)) (h₃.comp hφ.tendsto_atTop))

/- A moment bound on a tail of one orbit gives an invariant law with the same bound.
Keep the bound for every future translate when passing to a new fixed point. -/
theorem exists_invariant_of_moment (hK : Solves d K) (hF : Feller K)
    {c : State n m → ℝ≥0∞} (hc : Continuous c)
    (hp : ∀ j : ℕ, ∃ C : Set (State n m), IsCompact C ∧ ∀ z ∉ C, (j : ℝ≥0∞) ≤ c z)
    {B : ℝ≥0∞} (hB : B ≠ ∞) {z : State n m}
    (hz : ∀ᶠ t in atTop, (∫⁻ y, c y ∂K t z) ≤ B) :
    ∃ μ : Measure (State n m), IsProbabilityMeasure μ ∧ (∀ t, (K t).Invariant μ) ∧
      (∫⁻ y, c y ∂μ) ≤ B := by
  classical
  have := hK.markov
  let P := {μ : ProbabilityMeasure (State n m) | (∫⁻ y, c y ∂(μ : Measure _)) ≤ B}
  let S := ⋂ s, evolve hK s ⁻¹' P
  have hP : IsCompact P := compact_moment_budget hc hp hB
  have hSP : S ⊆ P := by
    intro μ hμ
    have h : (∫⁻ y, c y ∂(K 0 ∘ₘ (μ : Measure _))) ≤ B := mem_iInter.mp hμ 0
    rwa [hK.zero, Measure.id_comp] at h
  have hS : IsCompact S := hP.of_isClosed_subset
    (isClosed_iInter fun s => hP.isClosed.preimage (continuous_evolve hK hF s)) hSP
  have hne : S.Nonempty := by
    obtain ⟨r, hr⟩ := eventually_atTop.mp hz
    refine ⟨⟨K r z, inferInstance⟩, mem_iInter.mpr fun s => ?_⟩
    change (∫⁻ y, c y ∂(K s ∘ₘ K r z)) ≤ B
    have h := hr (r + s) (le_add_of_nonneg_right bot_le)
    rwa [hK.add, Kernel.comp_apply] at h
  have hmean (t : ℝ≥0) {μ : ProbabilityMeasure (State n m)} (hμ : μ ∈ S) (j : ℕ) :
      meanLaw hK t μ j ∈ S := by
    refine mem_iInter.mpr fun s => ?_
    change (∫⁻ y, c y ∂(K s ∘ₘ (meanLaw hK t μ j : Measure _))) ≤ B
    rw [comp_meanLaw, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
    have hb (i : ℕ) : (∫⁻ y, c y ∂(K (i • t + s) ∘ₘ (μ : Measure _))) ≤ B :=
      mem_iInter.mp hμ (i • t + s)
    refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ B (fun i _ => hb i)) _).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]
  let F := fun t => {μ : ProbabilityMeasure (State n m) | (K t).Invariant (μ : Measure _)}
  have hFcl : ∀ t, IsClosed (F t) := isClosed_invariant_laws hK hF
  have hfin (u : Finset ℝ≥0) : (S ∩ ⋂ t ∈ u, F t).Nonempty := by
    induction u using Finset.induction_on with
    | empty => simpa using hne
    | @insert t u _ ih =>
      obtain ⟨μ, hμ, hfix⟩ := ih
      have hcompact := hS.inter_right (isClosed_biInter (s := (u : Set ℝ≥0)) fun s _ => hFcl s)
      have hm (j : ℕ) : meanLaw hK t μ j ∈ S ∩ ⋂ s ∈ u, F s :=
        ⟨hmean t hμ j, mem_iInter₂.mpr fun s hs =>
          meanLaw_invariant hK t s (mem_iInter₂.mp hfix s hs) j⟩
      obtain ⟨ν, ⟨hν, hu⟩, φ, hφ, hl⟩ := hcompact.tendsto_subseq hm
      refine ⟨ν, hν, mem_iInter₂.mpr fun s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact invariant_of_meanLaw_limit hK hF _ hφ hl
      · exact mem_iInter₂.mp hu s hs
  obtain ⟨μ, hμ, hf⟩ := hS.inter_iInter_nonempty F hFcl hfin
  exact ⟨μ, μ.2, mem_iInter.mp hf, hSP hμ⟩

/- Existence on the interior under a geometric drift. Extend the drift function by infinity
on the boundary: its interior sublevels are confined to compact subsets of the interior. -/
theorem exists_inner_law (hm : 0 < m) (hK : Solves d K) (hF : Feller K)
    (hI : ∀ t, ∀ z ∈ inner n m, K t z (inner n m)ᶜ = 0)
    {W : State n m → ℝ} {T : ℝ≥0} {κ L D : ℝ} (hW : Drift K W T κ L D) :
    ∃ π : Measure (State n m), IsProbabilityMeasure π ∧ π (inner n m) = 1 ∧
      (∀ t, (K t).Invariant π) ∧ Integrable W π := by
  classical
  let z : State n m := (fun _ => 1, ⟨0, hm⟩)
  have hz : z ∈ inner n m := fun _ => one_pos
  let c (y : State n m) := if y ∈ inner n m then ENNReal.ofReal (W y) else ∞
  have hp (j : ℕ) : ∃ C : Set (State n m), IsCompact C ∧ C ⊆ inner n m ∧
      ∀ y ∉ C, (j : ℝ≥0∞) < c y := by
    obtain ⟨C, hC, hsub, h⟩ := hW.compact j
    refine ⟨C, hC, hsub, fun y hy => ?_⟩
    by_cases hi : y ∈ inner n m
    · have hlt : (j : ℝ) < W y := lt_of_not_ge fun hle => hy (h y hi hle)
      simp only [c, ite_eq_left hi]
      exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff ((Nat.cast_nonneg j).trans_lt hlt)).mpr hlt
    · simp [c, hi]
  have hc : Continuous c := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ inner n m
    · have ho := isOpen_inner.mem_nhds hy
      refine (ENNReal.continuous_ofReal.continuousAt.comp
        (hW.continuousOn.continuousAt ho)).congr_of_eventuallyEq ?_
      filter_upwards [ho] with x hx using ite_eq_left hx
    · change Tendsto c (𝓝 y) (𝓝 (c y))
      rw [show c y = ∞ from ite_eq_right hy]
      refine ENNReal.tendsto_nhds_top fun j => ?_
      obtain ⟨C, hC, hsub, h⟩ := hp j
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds
        (show y ∈ Cᶜ from fun h => hy (hsub h))] with x hx using h x hx
  obtain ⟨B, _, hB⟩ := hW.eventually_moment_le hK hI
  have horbit : ∀ᶠ t in atTop, (∫⁻ y, c y ∂K t z) ≤ ENNReal.ofReal B := by
    filter_upwards [hB z hz] with t ht
    have hae : ∀ᵐ y ∂K t z, y ∈ inner n m := ae_iff.mpr (hI t z hz)
    exact (lintegral_congr_ae (hae.mono fun y hy => ite_eq_left hy :
      c =ᵐ[K t z] fun y => ENNReal.ofReal (W y))).trans_le ht
  obtain ⟨π, hπ, hinv, hb⟩ := exists_invariant_of_moment hK hF hc (fun j => by
    obtain ⟨C, hC, _, h⟩ := hp j
    exact ⟨C, hC, fun y hy => (h y hy).le⟩) ENNReal.ofReal_ne_top horbit
  have hfin := hb.trans_lt ENNReal.ofReal_lt_top
  have hi : ∀ᵐ y ∂π, y ∈ inner n m := by
    filter_upwards [ae_lt_top hc.measurable hfin.ne] with y hy
    by_contra h
    simp [c, h] at hy
  refine ⟨π, hπ, (prob_compl_eq_zero_iff isOpen_inner.measurableSet).mp (ae_iff.mp hi), hinv,
    hW.measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall hW.nonneg)).mpr ?_⟩
  exact (lintegral_congr_ae (hi.mono fun y hy => (ite_eq_left hy).symm :
    (fun y => ENNReal.ofReal (W y)) =ᵐ[π] c)).trans_lt hfin

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
