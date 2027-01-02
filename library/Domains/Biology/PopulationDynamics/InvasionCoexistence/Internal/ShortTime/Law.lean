/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.ShortTime.Noise
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.LevyConvergence

/- The law at a short time, given that the mode at that time is the starting mode. The clipped
displacement divided by the square root of the time is close in quadratic Wasserstein distance to
the Gaussian law of the noise at the start, uniformly over starts in a compact set. -/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal.ShortTime

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped NNReal ENNReal RealInnerProductSpace

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {M : Set (Fin n → ℝ≥0)}

private theorem mem_short : ∀ᶠ p in short M, p.2 ∈ M :=
  eventually_short.mpr ⟨1, one_pos, fun _ _ _ _ hx => hx⟩

/- The law at time `h` from `(x, k)`, conditioned to be in mode `k`. -/
noncomputable def stay (K : ℝ≥0 → Kernel (State n m) (State n m)) (k : Fin m)
    (p : ℝ≥0 × (Fin n → ℝ≥0)) : Measure (State n m) :=
  ProbabilityTheory.cond (K p.1 (p.2, k)) {w | w.2 = k}

private theorem measurableSet_mode (k : Fin m) : MeasurableSet {w : State n m | w.2 = k} :=
  measurable_snd (measurableSet_singleton k)

theorem integral_stay (k : Fin m) (p : ℝ≥0 × (Fin n → ℝ≥0)) (f : State n m → ℝ) :
    ∫ z, f z ∂stay K k p = (∫ z, only k z.2 * f z ∂K p.1 (p.2, k)) /
      (K p.1 (p.2, k)).real {w | w.2 = k} := by
  rw [stay, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    ← integral_indicator (measurableSet_mode k), smul_eq_mul, inv_mul_eq_div, measureReal_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z.2 = k <;> simp [only, hz]

theorem tendsto_stay_mass (hd : Regular d) (hK : Solves d K) (hM : IsCompact M) (k : Fin m) :
    Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) => (K p.1 (p.2, k)).real {w | w.2 = k})
      (short M) (𝓝 1) := by
  have h := (tendsto_near hd hK hM k one_pos).const_sub 1
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun p => ?_) fun p => ?_
  · have := hK.markov p.1
    dsimp only
    rw [probReal_compl_eq_one_sub (measurableSet_near k 1 p.2), sub_sub_cancel]
    exact measureReal_mono fun z hz => hz.1
  · have := hK.markov p.1
    exact measureReal_le_one

theorem eventually_stay (hd : Regular d) (hK : Solves d K) (hM : IsCompact M) (k : Fin m) :
    ∀ᶠ p in short M, IsProbabilityMeasure (stay K k p) := by
  filter_upwards [(tendsto_stay_mass hd hK hM k).eventually_const_lt one_pos] with p hp
  have := hK.markov p.1
  refine cond_isProbabilityMeasure fun h₀ => ?_
  rw [measureReal_def, h₀] at hp
  simp at hp

/- Dividing by a mass that tends to one changes no limit of a bounded quantity. -/
private theorem tendsto_div_sub {ι : Type*} {l : Filter ι} {u a P : ι → ℝ} {A : ℝ}
    (hu : Tendsto (fun p => u p - a p) l (𝓝 0)) (hP : Tendsto P l (𝓝 1))
    (ha : ∀ᶠ p in l, |a p| ≤ A) : Tendsto (fun p => u p / P p - a p) l (𝓝 0) := by
  have h₁ : Tendsto (fun p => (P p)⁻¹) l (𝓝 1) := by simpa using hP.inv₀ one_ne_zero
  have h₂ : Tendsto (fun p => A * |(P p)⁻¹ - 1|) l (𝓝 0) := by
    simpa using ((h₁.sub_const 1).abs.const_mul A)
  have h₃ : Tendsto (fun p => a p * ((P p)⁻¹ - 1)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h₂
    filter_upwards [ha] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
  have h₄ := (hu.mul h₁).add h₃
  rw [zero_mul, zero_add] at h₄
  refine h₄.congr fun p => ?_
  ring

private theorem eventually_abs_le (hM : IsCompact M) {a : (Fin n → ℝ≥0) → ℝ} (ha : Continuous a) :
    ∃ A : ℝ, ∀ᶠ p in short M, |a p.2| ≤ A := by
  obtain ⟨A, hA⟩ := hM.exists_bound_of_continuousOn ha.continuousOn
  exact ⟨A, mem_short.mono fun p hp => hA _ hp⟩

theorem tendsto_stay_mean (hd : Regular d) (hK : Solves d K) (hM : IsCompact M) (i : Fin n)
    (k : Fin m) : Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      (∫ z, clip i (coords z.1 - coords p.2) ∂stay K k p) / p.1 - p.2 i * d.f i (p.2, k))
        (short M) (𝓝 0) := by
  have hc : Continuous fun x : Fin n → ℝ≥0 => (x i : ℝ) * d.f i (x, k) :=
    (NNReal.continuous_coe.comp (continuous_apply i)).mul (hd.drift i k).continuous
  obtain ⟨A, hA⟩ := eventually_abs_le hM hc
  refine (tendsto_div_sub (tendsto_mean hd hK hM i k) (tendsto_stay_mass hd hK hM k) hA).congr
    fun p => ?_
  rw [integral_stay]
  ring

private theorem tendsto_stay_square (hd : Regular d) (hK : Solves d K) (hM : IsCompact M)
    (i : Fin n) (k : Fin m) : Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      (∫ z, clip i (coords z.1 - coords p.2) ^ 2 ∂stay K k p) / p.1 -
        (p.2 i * d.g i (p.2, k)) ^ 2 * (d.Γ.transpose * d.Γ) i i) (short M) (𝓝 0) := by
  have hc : Continuous fun x : Fin n → ℝ≥0 =>
      ((x i : ℝ) * d.g i (x, k)) ^ 2 * (d.Γ.transpose * d.Γ) i i :=
    (((NNReal.continuous_coe.comp (continuous_apply i)).mul (hd.noise i k).continuous).pow 2).mul
      continuous_const
  obtain ⟨A, hA⟩ := eventually_abs_le hM hc
  refine (tendsto_div_sub (tendsto_square hd hK hM i k) (tendsto_stay_mass hd hK hM k) hA).congr
    fun p => ?_
  rw [integral_stay]
  ring

private theorem tendsto_stay_wave (hd : Regular d) (hK : Solves d K) (hM : IsCompact M)
    (ξ : Fin n → ℝ) (k : Fin m) {r : ℝ → ℝ} (hr : ContDiff ℝ 2 r)
    (hr₂ : ∀ v, deriv (deriv r) v = -r v)
    (hr₀ : ∀ v, |r v| ≤ 1) (hr₁ : ∀ v, |deriv r v| ≤ 1) :
    Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      (∫ z, r (form ξ (coords z.1 - coords p.2) / √(p.1 : ℝ)) ∂stay K k p) -
        r 0 * Real.exp (-(spread d k ξ p.2 / 2))) (short M) (𝓝 0) := by
  have hP := tendsto_stay_mass hd hK hM k
  have hc : Continuous fun x : Fin n → ℝ≥0 => r 0 * Real.exp (-(spread d k ξ x / 2)) :=
    continuous_const.mul (Real.continuous_exp.comp ((continuous_spread hd k ξ).div_const 2).neg)
  obtain ⟨A, hA⟩ := eventually_abs_le hM hc
  have h₁ : Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      (∫ z, only k z.2 * r (form ξ (coords z.1 - coords p.2) / √(p.1 : ℝ)) ∂K p.1 (p.2, k)) -
        ∫ z, r (form ξ (coords z.1 - coords p.2) / √(p.1 : ℝ)) ∂K p.1 (p.2, k))
          (short M) (𝓝 0) := by
    refine squeeze_zero_norm (fun p => ?_) (by simpa using hP.const_sub 1)
    have := hK.markov p.1
    have hi : Integrable (fun z : State n m =>
        r (form ξ (coords z.1 - coords p.2) / √(p.1 : ℝ))) (K p.1 (p.2, k)) :=
      .of_bound (continuous_wave ξ _ p.2 hr.continuous).aestronglyMeasurable 1
        (ae_of_all _ fun z => hr₀ _)
    have hi' : Integrable (fun z : State n m =>
        only k z.2 * r (form ξ (coords z.1 - coords p.2) / √(p.1 : ℝ))) (K p.1 (p.2, k)) := by
      refine (hi.indicator (measurableSet_mode k)).congr (ae_of_all _ fun z => ?_)
      by_cases hz : z.2 = k <;> simp [only, hz]
    have h₂ := abs_integral_sub_le hi' hi (measurableSet_mode k) le_rfl (B := 1)
      (fun z hz => by simp [only, show z.2 = k from hz]) fun z => by
        by_cases hz : z.2 = k
        · simp [only, hz]
        · simpa [only, hz] using hr₀ _
    rw [probReal_compl_eq_one_sub (measurableSet_mode k)] at h₂
    simpa using h₂
  have h₂ := h₁.add (tendsto_wave hd hK hM ξ k hr hr₂ hr₀ hr₁)
  rw [zero_add] at h₂
  refine (tendsto_div_sub (u := fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
    ∫ z, only k z.2 * r (form ξ (coords z.1 - coords p.2) / √(p.1 : ℝ)) ∂K p.1 (p.2, k))
      (a := fun p => r 0 * Real.exp (-(spread d k ξ p.2 / 2)))
        (h₂.congr fun p => by ring) hP hA).congr fun p => ?_
  rw [integral_stay]

/- The clipped displacement from `x`, divided by the square root of the time. -/
noncomputable def scaled (p : ℝ≥0 × (Fin n → ℝ≥0)) (z : State n m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => clip i (coords z.1 - coords p.2) / √(p.1 : ℝ)

theorem continuous_clip_sub (i : Fin n) (x : Fin n → ℝ≥0) :
    Continuous fun z : State n m => clip i (coords z.1 - coords x) :=
  (clip_contDiff i).continuous.comp ((continuous_coords.comp continuous_fst).sub continuous_const)

theorem continuous_scaled (p : ℝ≥0 × (Fin n → ℝ≥0)) :
    Continuous (scaled (n := n) (m := m) p) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_clip_sub i p.2).div_const _)

private theorem charFun_scaled (k : Fin m) (p : ℝ≥0 × (Fin n → ℝ≥0))
    [IsProbabilityMeasure (stay K k p)] (ξ : EuclideanSpace ℝ (Fin n)) :
    charFun ((stay K k p).map (scaled p)) ξ =
      ((∫ z, Real.cos (form ξ (coords z.1 - coords p.2) / √(p.1 : ℝ)) ∂stay K k p : ℝ) : ℂ) +
        ((∫ z, Real.sin (form ξ (coords z.1 - coords p.2) / √(p.1 : ℝ)) ∂stay K k p : ℝ) : ℂ) *
          Complex.I := by
  have h₁ (z : State n m) : ⟪scaled p z, ξ⟫ = form ξ (coords z.1 - coords p.2) / √(p.1 : ℝ) := by
    simp only [scaled, form, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₂ : Integrable (fun z => Complex.exp (⟪scaled p z, ξ⟫ * Complex.I)) (stay K k p) :=
    .of_bound (by
      have := continuous_scaled (m := m) p
      exact Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun z => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply, integral_map (continuous_scaled p).aemeasurable (by fun_prop),
    ← integral_re_add_im h₂]
  simp only [h₁, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, RCLike.I_to_complex]
  rfl

private theorem tendsto_charFun_scaled (hd : Regular d) (hK : Solves d K) (hM : IsCompact M)
    (k : Fin m) (ξ : EuclideanSpace ℝ (Fin n)) : Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      charFun ((stay K k p).map (scaled p)) ξ -
        ((Real.exp (-(spread d k ξ p.2 / 2)) : ℝ) : ℂ)) (short M) (𝓝 0) := by
  have h₁ := tendsto_stay_wave hd hK hM ξ k Real.contDiff_cos (fun v => by simp)
    Real.abs_cos_le_one (fun v => by simpa using Real.abs_sin_le_one v)
  have h₂ := tendsto_stay_wave hd hK hM ξ k Real.contDiff_sin (fun v => by simp)
    Real.abs_sin_le_one (fun v => by simpa using Real.abs_cos_le_one v)
  simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, sub_zero] at h₁ h₂
  have h₃ := ((Complex.continuous_ofReal.tendsto 0).comp h₁).add
    (((Complex.continuous_ofReal.tendsto 0).comp h₂).mul_const Complex.I)
  rw [Complex.ofReal_zero, zero_mul, zero_add] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_stay hd hK hM k] with p hp
  rw [charFun_scaled]
  simp only [Function.comp_apply, Complex.ofReal_sub]
  ring

open Classical in
/- The law of the scaled displacement; a point mass if the conditional law does not exist. -/
noncomputable def law (K : ℝ≥0 → Kernel (State n m) (State n m)) (k : Fin m)
    (p : ℝ≥0 × (Fin n → ℝ≥0)) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  ⟨if IsProbabilityMeasure (stay K k p) then (stay K k p).map (scaled p) else Measure.dirac 0, by
    split_ifs with h
    · infer_instance
    · infer_instance⟩

theorem law_eq (k : Fin m) (p : ℝ≥0 × (Fin n → ℝ≥0)) [h : IsProbabilityMeasure (stay K k p)] :
    (law K k p : Measure (EuclideanSpace ℝ (Fin n))) = (stay K k p).map (scaled p) :=
  ite_eq_left h

private theorem integrable_clip_sq (k : Fin m) (p : ℝ≥0 × (Fin n → ℝ≥0))
    [IsProbabilityMeasure (stay K k p)] (i : Fin n) (x : Fin n → ℝ≥0) :
    Integrable (fun z : State n m => clip i (coords z.1 - coords x) ^ 2) (stay K k p) :=
  .of_bound ((continuous_clip_sub i x).pow 2).aestronglyMeasurable 4 (ae_of_all _ fun z => by
    rw [norm_pow, Real.norm_eq_abs]
    nlinarith [abs_clip_le i (coords z.1 - coords x), abs_nonneg (clip i (coords z.1 - coords x))])

private theorem lintegral_law (k : Fin m) (p : ℝ≥0 × (Fin n → ℝ≥0))
    [IsProbabilityMeasure (stay K k p)] :
    ∫⁻ u, edist 0 u ^ (2 : ℝ) ∂(law K k p : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (∑ i, (∫ z, clip i (coords z.1 - coords p.2) ^ 2 ∂stay K k p) / p.1) := by
  have h₁ (z : State n m) : edist 0 (scaled p z) ^ (2 : ℝ) =
      ENNReal.ofReal (∑ i, clip i (coords z.1 - coords p.2) ^ 2 / p.1) := by
    rw [edist_comm, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
    simp [EuclideanSpace.real_norm_sq_eq, scaled, div_pow]
  rw [law_eq, lintegral_map (by fun_prop) (continuous_scaled p).measurable]
  simp only [h₁]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ fun i _ => (integrable_clip_sq k p i p.2).div_const _)
    (ae_of_all _ fun e => Finset.sum_nonneg fun i _ => by positivity),
    integral_finsetSum _ fun i _ => (integrable_clip_sq k p i p.2).div_const _]
  simp only [integral_div]

private theorem lintegral_law_lt_top (k : Fin m) (p : ℝ≥0 × (Fin n → ℝ≥0)) :
    ∫⁻ u, edist 0 u ^ (2 : ℝ) ∂(law K k p : Measure (EuclideanSpace ℝ (Fin n))) < ⊤ := by
  by_cases h : IsProbabilityMeasure (stay K k p)
  · rw [lintegral_law]
    exact ENNReal.ofReal_lt_top
  · have h₁ : (law K k p : Measure (EuclideanSpace ℝ (Fin n))) = Measure.dirac 0 :=
      ite_eq_right h
    rw [h₁]
    simp

/- Noise amplitudes at a density and a mode. -/
def amplitude (d : EcologicalCoefficients n m) (k : Fin m) (x : Fin n → ℝ≥0) (i : Fin n) : ℝ :=
  x i * d.g i (x, k)

private theorem continuous_amplitude (hd : Regular d) (k : Fin m) (i : Fin n) :
    Continuous fun x => amplitude d k x i :=
  (NNReal.continuous_coe.comp (continuous_apply i)).mul (hd.noise i k).continuous

/- Given the starting mode at time `h`, the clipped displacement divided by `√h` approaches the
Gaussian law of the noise at the start in quadratic Wasserstein distance, uniformly over starts in
a compact set. -/
theorem tendsto_wasserstein_law (hd : Regular d) (hK : Solves d K) (hM : IsCompact M)
    (k : Fin m) : Tendsto (fun p : ℝ≥0 × (Fin n → ℝ≥0) =>
      wasserstein 2 (law K k p) (gauss d.Γ (amplitude d k p.2))) (short M) (𝓝 0) := by
  have : (short M).IsCountablyGenerated := by
    unfold short
    infer_instance
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hM.tendsto_subseq' (x := fun j => (ns j).2)
    (hns.eventually mem_short).frequently
  have hn := hns.comp hφ.tendsto_atTop
  have hc := continuous_amplitude hd k
  refine ⟨φ, ?_⟩
  -- the fixed limit law
  have h₁ : Tendsto (fun j => wasserstein 2 (law K k (ns (φ j))) (gauss d.Γ (amplitude d k x)))
      atTop (𝓝 0) := by
    refine (MathlibExt.MeasureTheory.WassersteinWanted.tendsto_wasserstein_iff one_le_two 0 _ _
      (fun j => lintegral_law_lt_top k _) (by
        rw [lintegral_gauss]
        exact ENNReal.ofReal_lt_top)).mpr
        ⟨ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ => ?_, ?_⟩
    · have h₂ := (tendsto_charFun_scaled hd hK hM k ξ).comp hn
      have h₃ : Tendsto (fun j => ((Real.exp (-(spread d k ξ (ns (φ j)).2 / 2)) : ℝ) : ℂ)) atTop
          (𝓝 ((Real.exp (-(spread d k ξ x / 2)) : ℝ) : ℂ)) :=
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_spread hd k ξ).div_const 2).neg)).tendsto x).comp hlim
      have h₄ := h₂.add h₃
      rw [zero_add] at h₄
      rw [charFun_gauss]
      refine h₄.congr' ?_
      filter_upwards [hn.eventually (eventually_stay hd hK hM k)] with j hj
      have : IsProbabilityMeasure (stay K k (ns (φ j))) := hj
      rw [law_eq]
      simp
    · rw [lintegral_gauss]
      have h₂ : Tendsto (fun j => ∑ i, (∫ z, clip i (coords z.1 - coords (ns (φ j)).2) ^ 2
          ∂stay K k (ns (φ j))) / (ns (φ j)).1) atTop
            (𝓝 (∑ i, amplitude d k x i ^ 2 * (d.Γ.transpose * d.Γ) i i)) := by
        refine tendsto_finsetSum _ fun i _ => ?_
        have hq : Continuous fun y => amplitude d k y i ^ 2 * (d.Γ.transpose * d.Γ) i i :=
          ((hc i).pow 2).mul continuous_const
        have h₃ := ((tendsto_stay_square hd hK hM i k).comp hn).add ((hq.tendsto x).comp hlim)
        rw [zero_add] at h₃
        refine h₃.congr fun j => ?_
        simp [amplitude]
      refine ((ENNReal.continuous_ofReal.tendsto _).comp h₂).congr' ?_
      filter_upwards [hn.eventually (eventually_stay hd hK hM k)] with j hj
      have : IsProbabilityMeasure (stay K k (ns (φ j))) := hj
      rw [lintegral_law]
      rfl
  -- the limit law against the law at the moving start
  have h₂ : Tendsto (fun j => ENNReal.ofReal √(∑ i, (amplitude d k x i -
      amplitude d k (ns (φ j)).2 i) ^ 2 * (d.Γ.transpose * d.Γ) i i)) atTop (𝓝 0) := by
    have h₃ : Continuous fun y : Fin n → ℝ≥0 => ENNReal.ofReal √(∑ i, (amplitude d k x i -
        amplitude d k y i) ^ 2 * (d.Γ.transpose * d.Γ) i i) := by
      refine ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp ?_)
      fun_prop
    exact ((h₃.tendsto' x 0 (by simp)).comp hlim)
  have h₃ := h₁.add h₂
  rw [zero_add] at h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₃ (fun _ => zero_le)
    fun j => (wasserstein_triangle one_le_two _ (gauss d.Γ (amplitude d k x)) _).trans ?_
  gcongr
  exact wasserstein_gauss _ _ _

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal.ShortTime
