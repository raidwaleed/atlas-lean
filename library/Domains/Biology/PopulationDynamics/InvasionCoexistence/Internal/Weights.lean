/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Faces
public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Invariant
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.InnerLaw
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Common positive weights on the boundary

The empty population yields a boundary law. The uniform moment bound for invariant laws
makes the boundary laws compact and their integrated rates continuous, so the separation
argument for compact convex sets of rate vectors applies.
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {U : (Fin n → ℝ) → ℝ}

/- Starting at zero keeps the moment of the norm zero; so does taking an invariant law. -/
private theorem boundary_nonempty (hn : 0 < n) (hm : 0 < m) (hd : Regular d)
    (hK : Solves d K) (hU : IsLyapunov d U) (hF : Feller K) : ∃ μ, IsBoundaryLaw K μ := by
  let z : State n m := (0, ⟨0, hm⟩)
  let c (y : State n m) := ENNReal.ofReal ‖coords y.1‖
  have hc : Continuous c := ENNReal.continuous_ofReal.comp (continuous_coords.comp
    continuous_fst).norm
  have hp (j : ℕ) : ∃ C : Set (State n m), IsCompact C ∧ ∀ y ∉ C, (j : ℝ≥0∞) ≤ c y := by
    refine ⟨_, isCompact_box j, fun y hy => ?_⟩
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (le_of_not_ge hy)
  have hz (t) : (∫⁻ y, c y ∂K t z) ≤ 0 := by
    have he : ∀ᵐ y ∂K t z, ∀ i, y.1 i = 0 :=
      ae_all_iff.mpr fun i => ae_iff.mpr (absent_preserved hd hK hU t (z := z) (i := i) rfl)
    refine ((lintegral_eq_zero_iff hc.measurable).mpr ?_).le
    filter_upwards [he] with y hy
    have e : coords y.1 = 0 := funext fun i => NNReal.coe_eq_zero.mpr (hy i)
    simp [c, e]
  obtain ⟨μ, hμ, hinv, hzero⟩ := exists_invariant_of_moment hK hF hc hp ENNReal.zero_ne_top
    (.of_forall hz)
  refine ⟨μ, hμ, hinv, ?_⟩
  have he := (lintegral_eq_zero_iff hc.measurable).mp (le_antisymm hzero bot_le)
  have hi : ∀ᵐ y ∂μ, y ∉ inner n m := by
    filter_upwards [he] with y hy
    have e : coords y.1 = 0 := norm_le_zero_iff.mp (ENNReal.ofReal_eq_zero.mp hy)
    intro h
    exact (h ⟨0, hn⟩).ne' (NNReal.coe_eq_zero.mp (congrFun e ⟨0, hn⟩))
  simpa only [inner, mem_ofPred_eq, not_not] using ae_iff.mp hi

private def boundaryLaws (K : ℝ≥0 → Kernel (State n m) (State n m)) :=
  {μ : ProbabilityMeasure (State n m) | IsBoundaryLaw K (μ : Measure _)}

private theorem closed_boundaryLaws (hK : Solves d K) (hF : Feller K) :
    IsClosed (boundaryLaws K) := by
  let Z := {μ : ProbabilityMeasure (State n m) | (μ : Measure _) (inner n m) = 0}
  have hZ : IsClosed Z := by
    refine isClosed_iff_forall_filter.mpr fun μ F hne hFZ hFμ => ?_
    have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (show Tendsto id F (𝓝 μ) from hFμ) isOpen_inner
    apply le_antisymm (hu.trans (liminf_le_of_frequently_le ?_)) bot_le
    have he : ∀ᶠ ν in F, ν ∈ Z := le_principal_iff.mp hFZ
    exact he.frequently.mono fun ν hν => le_of_eq hν
  have e : boundaryLaws K = Z ∩ ⋂ t,
      {μ : ProbabilityMeasure (State n m) | (K t).Invariant (μ : Measure _)} := by
    ext μ
    exact ⟨fun h => ⟨h.2.2, mem_iInter.mpr h.2.1⟩, fun h => ⟨μ.2, mem_iInter.mp h.2, h.1⟩⟩
  rw [e]
  exact hZ.inter (isClosed_iInter (isClosed_invariant_laws hK hF))

/- Outside a compact set the Lyapunov weight exceeds any prescribed level. -/
private theorem weight_tail (hU : IsLyapunov d U) (R : ℝ) :
    ∃ C : Set (State n m), IsCompact C ∧ ∀ z ∉ C, R ≤ U (coords z.1) := by
  obtain ⟨r, hr⟩ := hU.proper R
  exact ⟨_, isCompact_box r, fun z hz => (hr z.1 (le_of_not_ge hz)).le⟩

private theorem compact_boundaryLaws (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U)
    (hF : Feller K) : IsCompact (boundaryLaws K) := by
  obtain ⟨B, _, hB⟩ := invariant_control_bound hd hK hU
  let c (z : State n m) := ENNReal.ofReal (U (coords z.1))
  have hc : Continuous c :=
    ENNReal.continuous_ofReal.comp ((continuous_comp_coords hU.smooth).comp continuous_fst)
  have hp (j : ℕ) : ∃ C : Set (State n m), IsCompact C ∧ ∀ z ∉ C, (j : ℝ≥0∞) ≤ c z := by
    obtain ⟨C, hC, ht⟩ := weight_tail hU j
    refine ⟨C, hC, fun z hz => ?_⟩
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (ht z hz)
  have hcompact := compact_moment_budget hc hp (B := ENNReal.ofReal B) ENNReal.ofReal_ne_top
  refine hcompact.of_isClosed_subset (closed_boundaryLaws hK hF) ?_
  intro μ hμ
  have h : IsBoundaryLaw K (μ : Measure _) := hμ
  have hi := (invariant_control hd hK hU h.2.1).1
  have hle (z : State n m) : U (coords z.1) ≤ U (coords z.1) * control d z :=
    le_mul_of_one_le_right (zero_le_one.trans (hU.one_le _)) (one_le_control d z)
  have hn (z : State n m) := (zero_le_one.trans (hU.one_le z.1)).trans (hle z)
  exact (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (hle z))).trans
    ((ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hB μ μ.2 h.2.1)))

private theorem integrable_rate (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U)
    (μ : Measure (State n m)) (hμ : IsBoundaryLaw K μ) (i : Fin n) :
    Integrable (logGrowth d.f d.g (d.Γ.transpose * d.Γ) i) μ := by
  have := hμ.1
  refine ((invariant_control hd hK hU hμ.2.1).1.const_mul (1 + |(d.Γ.transpose * d.Γ) i i|)).mono'
    (continuous_logGrowth hd i).aestronglyMeasurable (.of_forall fun z => ?_)
  exact (abs_logGrowth_le d i z).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (zero_le_one.trans (one_le_control d z)) (hU.one_le _)) (by positivity))

/- Clip a continuous observable where it can be large. The error, relative to the
weighted control, can be made arbitrarily small everywhere. -/
private theorem clip_rate (hU : IsLyapunov d U) {f : State n m → ℝ} (hf : Continuous f)
    {D : ℝ} (hb : ∀ z, |f z| ≤ D * control d z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : BoundedContinuousFunction (State n m) ℝ,
      ∀ z, ‖f z - g z‖ ≤ δ * (U (coords z.1) * control d z) := by
  obtain ⟨C, hC, htail⟩ := weight_tail hU (D / δ)
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
  let R := max 0 M
  have hR : 0 ≤ R := le_max_left _ _
  let u (z) := max (-R) (min R (f z))
  have hu (z) : ‖u z‖ ≤ R := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self hR) (min_le_left _ _)⟩
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup u
    (continuous_const.max (continuous_const.min hf)) R hu, fun z => ?_⟩
  change ‖f z - max (-R) (min R (f z))‖ ≤ _
  rw [Real.norm_eq_abs]
  have hc := zero_le_one.trans (one_le_control d z)
  by_cases hz : z ∈ C
  · have h : |f z| ≤ R := (hM z hz).trans (le_max_right _ _)
    rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1, sub_self, abs_zero]
    exact mul_nonneg hδ.le (mul_nonneg (zero_le_one.trans (hU.one_le _)) hc)
  · have h : D ≤ δ * U (coords z.1) := by
      rw [mul_comm]
      exact (div_le_iff₀ hδ).mp (htail z hz)
    rw [← mul_assoc]
    refine le_trans ?_ ((hb z).trans (mul_le_mul_of_nonneg_right h hc))
    rw [abs_le]
    have := le_abs_self (f z)
    have := neg_le_abs (f z)
    grind

/- The uniform integral bound turns the weighted approximation into uniform
approximation of the rates on the set of boundary laws. -/
private theorem continuousOn_rates (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U) :
    ContinuousOn (fun μ : ProbabilityMeasure (State n m) =>
      invasionRate (logGrowth d.f d.g (d.Γ.transpose * d.Γ)) (μ : Measure _)) (boundaryLaws K) := by
  obtain ⟨B, hB, hbudget⟩ := invariant_control_bound hd hK hU
  refine continuousOn_pi.mpr fun i => continuousOn_of_uniform_approx_of_continuousOn fun V hV => ?_
  obtain ⟨ε, hε, hv⟩ := Metric.mem_uniformity_dist.mp hV
  let δ := ε / (B + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨g, hg⟩ := clip_rate hU (continuous_logGrowth hd i) (abs_logGrowth_le d i) hδ
  refine ⟨_, (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousOn,
    fun μ hμ => hv ?_⟩
  have h : IsBoundaryLaw K (μ : Measure _) := hμ
  have hi := (invariant_control hd hK hU h.2.1).1
  rw [dist_eq_norm, invasionRate,
    ← integral_sub (integrable_rate hd hK hU _ h i) (g.integrable _)]
  refine (norm_integral_le_of_norm_le (hi.const_mul δ) (.of_forall hg)).trans_lt ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hbudget μ μ.2 h.2.1) hδ.le).trans_lt ?_
  exact (mul_lt_mul_of_pos_left (lt_add_one B) hδ).trans_eq
    (div_mul_cancel₀ ε (by positivity : B + 1 ≠ 0))

/- Common positive weights for all boundary laws. -/
theorem exists_weights (hn : 0 < n) (hm : 0 < m) (hd : Regular d) (hK : Solves d K)
    (hU : IsLyapunov d U) (hF : Feller K)
    (hrepel : ∀ μ, IsBoundaryLaw K μ → ∃ i, 0 < invasionRate (logGrowth d.f d.g
      (d.Γ.transpose * d.Γ)) μ i) :
    ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧ ∀ μ, IsBoundaryLaw K μ →
      (∫ z, -(∑ i, p i * logGrowth d.f d.g (d.Γ.transpose * d.Γ) i z) ∂μ) ≤ -1 := by
  refine exists_uniform_boundary_drift K _ (boundary_nonempty hn hm hd hK hU hF) ?_
    (integrable_rate hd hK hU) hrepel
  have e : {μ | IsBoundaryLaw K μ} = ProbabilityMeasure.toMeasure '' boundaryLaws K := by
    ext μ
    exact ⟨fun h => ⟨⟨μ, h.1⟩, h, rfl⟩, by rintro ⟨ν, hν, rfl⟩; exact hν⟩
  rw [e, image_image]
  exact (compact_boundaryLaws hd hK hU hF).image_of_continuousOn (continuousOn_rates hd hK hU)

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
