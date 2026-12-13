/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Set.Basic

/-!
# Fréchet Input–Output Efficiencies Fixed-Point Characterization

This file proves the Fréchet fixed-point characterization of Oberfield (*Econometrica*, 2018):
for $0 < \alpha < 1$ and $m, \zeta, \theta > 0$, the Fréchet distribution
$F(q) = \exp(-\theta q^{-\zeta})$ ($q > 0$) solves the input–output efficiencies fixed-point
equation
$$F(q) = \exp\left(-\int_{(0, \infty)} \bigl(1 - F((q / z)^{1 / \alpha})\bigr)\,\nu(dz)\right)$$
for every $q > 0$ under the power-law upstream intensity $\nu(dz) = m \zeta z^{-\zeta - 1}\,dz$
if and only if $\theta = (m \Gamma(1 - \alpha))^{1 / (1 - \alpha)}$.
-/

@[expose] public section

open MeasureTheory Set

namespace WantedExt.Economics.FrechetEfficienciesWanted

noncomputable def upstreamIntensity (m ζ : ℝ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ioi 0)).withDensity fun z =>
    ENNReal.ofReal (m * ζ * z ^ (-ζ - 1))

noncomputable def frechetCDF (θ ζ : ℝ) : ℝ → ℝ :=
  fun q => if 0 < q then Real.exp (-θ * q ^ (-ζ)) else 0

noncomputable def SolvesFixedPoint (α m ζ : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ q > 0, F q = Real.exp (-∫ z in Set.Ioi 0, (1 - F ((q / z) ^ (1 / α)))
    ∂(upstreamIntensity m ζ))

section Helpers

private lemma lintegral_exp_neg_Ioc (a : ℝ) (ha : 0 ≤ a) :
    ∫⁻ s in Ioc (0 : ℝ) a, ENNReal.ofReal (Real.exp (-s)) =
      ENNReal.ofReal (1 - Real.exp (-a)) := by
  have hint : IntervalIntegrable (fun s : ℝ => Real.exp (-s)) volume 0 a :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 a
  have hftc : ∫ s in (0 : ℝ)..a, Real.exp (-s) = 1 - Real.exp (-a) := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) a,
        HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-s)) s := fun s _ => by
      have h1 := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).neg
      convert h1 using 1
      · funext x; simp
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
    ring
  have hset : ∫ s in Ioc (0 : ℝ) a, Real.exp (-s) = 1 - Real.exp (-a) := by
    rw [← intervalIntegral.integral_of_le ha, hftc]
  have hintOn : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioc 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hint
  rw [← hset, ofReal_integral_eq_lintegral_ofReal hintOn
    (ae_of_all _ fun s => (Real.exp_pos _).le)]

private lemma lintegral_Ioi_power_tail {m ζ a : ℝ} (hm : 0 < m) (hζ : 0 < ζ) (ha : 0 < a) :
    ∫⁻ z in Ioi a, ENNReal.ofReal (m * ζ * z ^ (-ζ - 1)) =
      ENNReal.ofReal (m * a ^ (-ζ)) := by
  have hlt : -ζ - 1 < -1 := by linarith
  have hint_pow : IntegrableOn (fun z : ℝ => z ^ (-ζ - 1)) (Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt hlt ha
  have hint : IntegrableOn (fun z : ℝ => m * ζ * z ^ (-ζ - 1)) (Ioi a) volume :=
    hint_pow.const_mul (m * ζ)
  have hval : ∫ z in Ioi a, m * ζ * z ^ (-ζ - 1) = m * a ^ (-ζ) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt ha]
    have hsub : -ζ - 1 + 1 = -ζ := by ring
    rw [hsub]
    have hζne : ζ ≠ 0 := hζ.ne'
    field_simp [hζne]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi a)] fun z : ℝ => m * ζ * z ^ (-ζ - 1) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with z hz
    have hz0 : 0 < z := lt_trans ha hz
    exact mul_nonneg (mul_nonneg hm.le hζ.le) (Real.rpow_nonneg hz0.le _)
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint hnn]

private lemma lintegral_Ici_power_tail {m ζ a : ℝ} (hm : 0 < m) (hζ : 0 < ζ) (ha : 0 < a) :
    ∫⁻ z in Ici a, ENNReal.ofReal (m * ζ * z ^ (-ζ - 1)) =
      ENNReal.ofReal (m * a ^ (-ζ)) := by
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  exact lintegral_Ioi_power_tail hm hζ ha

private lemma lintegral_gamma_one_sub {α : ℝ} (hα1 : α < 1) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * s ^ (-α)) =
      ENNReal.ofReal (Real.Gamma (1 - α)) := by
  have hpos : 0 < 1 - α := sub_pos.mpr hα1
  have hgam := Real.Gamma_eq_integral hpos
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ ((1 - α) - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hpos
  have hsub : (1 - α) - 1 = -α := by ring
  rw [hsub] at hint hgam
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun s : ℝ => Real.exp (-s) * s ^ (-α) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hs) _)
  rw [hgam, ofReal_integral_eq_lintegral_ofReal hint hnn]

private lemma integral_frechet_fixedPoint_eval
    {α m ζ θ q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) (hζ : 0 < ζ)
    (hθ : 0 < θ) (hq : 0 < q) :
    ∫ z in Ioi 0, (1 - frechetCDF θ ζ ((q / z) ^ (1 / α))) ∂(upstreamIntensity m ζ) =
      m * θ ^ α * Real.Gamma (1 - α) * q ^ (-ζ) := by
  set β : ℝ := ζ / α
  set c : ℝ := θ * q ^ (-β)
  have hβ : 0 < β := div_pos hζ hα0
  have hc : 0 < c := mul_pos hθ (Real.rpow_pos_of_pos hq _)
  have hrestrict : (upstreamIntensity m ζ).restrict (Ioi 0) = upstreamIntensity m ζ := by
    simp only [upstreamIntensity]
    rw [restrict_withDensity measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_self]
  -- Simplify the integrand on Ioi 0
  have hintegrand : ∀ z : ℝ, 0 < z →
      1 - frechetCDF θ ζ ((q / z) ^ (1 / α)) = 1 - Real.exp (-c * z ^ β) := by
    intro z hz
    have hqz : 0 < q / z := div_pos hq hz
    have hpos : 0 < (q / z) ^ (1 / α) := Real.rpow_pos_of_pos hqz _
    simp only [frechetCDF, hpos, ↓reduceIte]
    congr 2
    rw [← Real.rpow_mul hqz.le, Real.div_rpow hq.le hz.le]
    have hexp : 1 / α * -ζ = -β := by simp only [β]; ring
    rw [hexp, Real.rpow_neg hz.le, div_inv_eq_mul]
    simp only [c]
    ring
  have hcongr :
      ∫ z in Ioi 0, (1 - frechetCDF θ ζ ((q / z) ^ (1 / α))) ∂(upstreamIntensity m ζ) =
        ∫ z, (1 - Real.exp (-c * z ^ β)) ∂(upstreamIntensity m ζ) := by
    rw [hrestrict]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))), 0 < z :=
      self_mem_ae_restrict measurableSet_Ioi
    have hae' : ∀ᵐ z ∂(upstreamIntensity m ζ), 0 < z :=
      ae_withDensity_iff (by fun_prop) |>.mpr (hae.mono fun z hz _ => hz)
    exact hae'.mono fun z hz => hintegrand z hz
  rw [hcongr]
  -- Convert Bochner integral to lintegral via nonnegativity
  have hnn : 0 ≤ᵐ[upstreamIntensity m ζ] fun z : ℝ => 1 - Real.exp (-c * z ^ β) := by
    have hae : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))), 0 < z :=
      self_mem_ae_restrict measurableSet_Ioi
    have hae' : ∀ᵐ z ∂(upstreamIntensity m ζ), 0 < z :=
      ae_withDensity_iff (by fun_prop) |>.mpr (hae.mono fun z hz _ => hz)
    refine hae'.mono fun z hz => ?_
    have hle : Real.exp (-c * z ^ β) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ c * z ^ β := mul_nonneg hc.le (Real.rpow_nonneg hz.le _)
      linarith
    exact sub_nonneg.mpr hle
  have hmeas_f : Measurable fun z : ℝ => 1 - Real.exp (-c * z ^ β) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas_f.aestronglyMeasurable]
  -- Unfold withDensity into lintegral over volume.restrict (Ioi 0)
  have hmeas_dens : Measurable fun z : ℝ => ENNReal.ofReal (m * ζ * z ^ (-ζ - 1)) := by
    fun_prop
  have hlint :
      ∫⁻ z, ENNReal.ofReal (1 - Real.exp (-c * z ^ β)) ∂(upstreamIntensity m ζ) =
        ENNReal.ofReal (m * θ ^ α * Real.Gamma (1 - α) * q ^ (-ζ)) := by
    simp only [upstreamIntensity]
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_dens
      (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (1 - Real.exp (-c * z ^ β)))]
    -- Rewrite 1 - exp(-c z^β) as an inner lintegral over s ∈ (0, ∞)
    have hinner : ∀ z ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (m * ζ * z ^ (-ζ - 1)) * ENNReal.ofReal (1 - Real.exp (-c * z ^ β)) =
          ∫⁻ s in Ioi (0 : ℝ),
            {p : ℝ × ℝ | p.2 ≤ c * p.1 ^ β}.indicator
              (fun p => ENNReal.ofReal (m * ζ * p.1 ^ (-ζ - 1)) *
                ENNReal.ofReal (Real.exp (-p.2))) (z, s) := by
      intro z hz
      have hcz : 0 ≤ c * z ^ β := mul_nonneg hc.le (Real.rpow_nonneg (le_of_lt hz) _)
      rw [show -c * z ^ β = -(c * z ^ β) by ring,
        ← lintegral_exp_neg_Ioc (c * z ^ β) hcz, ← lintegral_const_mul _ (by fun_prop)]
      have hIoc : Ioc (0 : ℝ) (c * z ^ β) = Iic (c * z ^ β) ∩ Ioi (0 : ℝ) := by
        rw [inter_comm]; rfl
      rw [hIoc, ← Measure.restrict_restrict measurableSet_Iic,
        ← lintegral_indicator measurableSet_Iic]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      by_cases hs : s ≤ c * z ^ β
      · simp [indicator_of_mem, hs]
      · simp [indicator_of_notMem, hs]
    simp only [Pi.mul_apply]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    -- Apply Tonelli (lintegral_lintegral_swap)
    have hset_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ c * p.1 ^ β} :=
      measurableSet_le measurable_snd (measurable_const.mul (measurable_fst.pow_const β))
    have hF_meas : AEMeasurable
        (Function.uncurry fun z s : ℝ =>
          {p : ℝ × ℝ | p.2 ≤ c * p.1 ^ β}.indicator
            (fun p => ENNReal.ofReal (m * ζ * p.1 ^ (-ζ - 1)) *
              ENNReal.ofReal (Real.exp (-p.2))) (z, s))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      refine Measurable.aemeasurable ?_
      change Measurable ({p : ℝ × ℝ | p.2 ≤ c * p.1 ^ β}.indicator
        (fun p => ENNReal.ofReal (m * ζ * p.1 ^ (-ζ - 1)) *
          ENNReal.ofReal (Real.exp (-p.2))))
      exact (Measurable.mul
        (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _)))
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          measurable_snd.neg))).indicator hset_meas
    rw [lintegral_lintegral_swap hF_meas]
    -- Evaluate the inner lintegral over z ∈ Ioi 0 for each s > 0
    have houter : ∀ s ∈ Ioi (0 : ℝ),
        (∫⁻ z in Ioi (0 : ℝ),
          {p : ℝ × ℝ | p.2 ≤ c * p.1 ^ β}.indicator
            (fun p => ENNReal.ofReal (m * ζ * p.1 ^ (-ζ - 1)) *
              ENNReal.ofReal (Real.exp (-p.2))) (z, s)) =
        ENNReal.ofReal (m * θ ^ α * q ^ (-ζ)) *
          ENNReal.ofReal (Real.exp (-s) * s ^ (-α)) := by
      intro s hs
      set a : ℝ := (s / c) ^ (1 / β)
      have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hs hc) _
      have hiff : ∀ z ∈ Ioi (0 : ℝ), s ≤ c * z ^ β ↔ a ≤ z := by
        intro z hz
        constructor
        · intro hle
          have h1 : s / c ≤ z ^ β := (div_le_iff₀' hc).mpr hle
          have h2 : (s / c) ^ (1 / β) ≤ (z ^ β) ^ (1 / β) :=
            Real.rpow_le_rpow (div_pos hs hc).le h1 (div_nonneg zero_le_one hβ.le)
          rwa [← Real.rpow_mul hz.le, mul_one_div_cancel hβ.ne', Real.rpow_one] at h2
        · intro hle
          have h1 : a ^ β ≤ z ^ β := Real.rpow_le_rpow ha.le hle hβ.le
          have haβ : a ^ β = s / c := by
            simp only [a]
            rw [← Real.rpow_mul (div_pos hs hc).le, one_div_mul_cancel hβ.ne', Real.rpow_one]
          rw [haβ] at h1
          exact (div_le_iff₀' hc).mp h1
      have hEq :
          (∫⁻ z in Ioi (0 : ℝ),
            {p : ℝ × ℝ | p.2 ≤ c * p.1 ^ β}.indicator
              (fun p => ENNReal.ofReal (m * ζ * p.1 ^ (-ζ - 1)) *
                ENNReal.ofReal (Real.exp (-p.2))) (z, s)) =
          (∫⁻ z in Ici a, ENNReal.ofReal (m * ζ * z ^ (-ζ - 1))) *
            ENNReal.ofReal (Real.exp (-s)) := by
        rw [← lintegral_mul_const _ hmeas_dens]
        have hIci : Ici a = Ici a ∩ Ioi (0 : ℝ) := (inter_eq_left.mpr fun z hz =>
          lt_of_lt_of_le ha hz).symm
        rw [hIci, ← Measure.restrict_restrict measurableSet_Ici,
          ← lintegral_indicator measurableSet_Ici]
        refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
        by_cases hza : a ≤ z
        · have hsz : s ≤ c * z ^ β := (hiff z hz).mpr hza
          simp [indicator_of_mem, hza, hsz]
        · have hsz : ¬ s ≤ c * z ^ β := mt (hiff z hz).mp hza
          simp [indicator_of_notMem, hza, hsz]
      rw [hEq, lintegral_Ici_power_tail hm hζ ha]
      -- Simplify a ^ (-ζ) = θ ^ α * q ^ (-ζ) * s ^ (-α)
      have ha_pow : a ^ (-ζ) = θ ^ α * q ^ (-ζ) * s ^ (-α) := by
        simp only [a]
        rw [← Real.rpow_mul (div_pos hs hc).le, Real.div_rpow hs.le hc.le]
        have hexp : 1 / β * -ζ = -α := by
          simp only [β]
          have hζne : ζ ≠ 0 := hζ.ne'
          field_simp [hζne]
        rw [hexp, Real.rpow_neg hc.le, div_inv_eq_mul]
        have hcα : c ^ α = θ ^ α * q ^ (-ζ) := by
          simp only [c]
          rw [Real.mul_rpow hθ.le (Real.rpow_pos_of_pos hq _).le,
            ← Real.rpow_mul hq.le]
          have hβα : -β * α = -ζ := by
            simp only [β]
            have hαne : α ≠ 0 := hα0.ne'
            field_simp [hαne]
          rw [hβα]
        rw [hcα]
        ring
      have h1nn : 0 ≤ m * (θ ^ α * q ^ (-ζ) * s ^ (-α)) :=
        mul_nonneg hm.le (mul_nonneg (mul_nonneg (Real.rpow_nonneg hθ.le _)
          (Real.rpow_nonneg hq.le _)) (Real.rpow_nonneg (le_of_lt hs) _))
      have h2nn : 0 ≤ m * θ ^ α * q ^ (-ζ) :=
        mul_nonneg (mul_nonneg hm.le (Real.rpow_nonneg hθ.le _)) (Real.rpow_nonneg hq.le _)
      rw [ha_pow, ← ENNReal.ofReal_mul h1nn, ← ENNReal.ofReal_mul h2nn]
      congr 1
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi houter,
      lintegral_const_mul _ (by fun_prop), lintegral_gamma_one_sub hα1,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hm.le (Real.rpow_nonneg hθ.le _))
        (Real.rpow_nonneg hq.le _))]
    congr 1
    ring
  rw [hlint, ENNReal.toReal_ofReal]
  exact mul_nonneg (mul_nonneg (mul_nonneg hm.le (Real.rpow_nonneg hθ.le _))
    (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le) (Real.rpow_nonneg hq.le _)

end Helpers

/-- **Which Fréchet distributions solve the efficiencies fixed-point equation.**
Let $0<\alpha<1$ and $m,\zeta,\theta>0$. On $(0,\infty)$ let $\nu$ have density
$m\zeta z^{-\zeta-1}$ with respect to Lebesgue measure. Let $F(q)=\exp(-\theta q^{-\zeta})$ for
$q>0$ and $F(q)=0$ otherwise. Then $F(q)=\exp(-\int_{(0,\infty)}[1-F((q/z)^{1/\alpha})]\,\nu(dz))$
for every $q>0$ if and only if $\theta=(m\Gamma(1-\alpha))^{1/(1-\alpha)}$.

Source: E. Oberfield, "A theory of input–output architecture", Econometrica
86(2):559–589, 2018, https://doi.org/10.3982/ECTA10731: Section 4, Assumption 2 and
the Fréchet solution of equation (12) of Section 3 (pp. 575–576). -/
theorem frechetEfficiencies_fixedPoint_iff
    (α m ζ θ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hζ : 0 < ζ) (hθ : 0 < θ) :
    SolvesFixedPoint α m ζ (frechetCDF θ ζ)
      ↔ θ = (m * Real.Gamma (1 - α)) ^ ((1 - α)⁻¹) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hmΓ : 0 < m * Real.Gamma (1 - α) := mul_pos hm hΓ
  constructor
  · intro hfp
    have h1 := hfp 1 one_pos
    rw [integral_frechet_fixedPoint_eval hα0 hα1 hm hζ hθ one_pos] at h1
    simp only [frechetCDF, one_pos, ↓reduceIte, Real.one_rpow, mul_one] at h1
    have heq : θ = m * θ ^ α * Real.Gamma (1 - α) := by
      have := Real.exp_injective h1
      linarith
    have hpow : θ ^ (1 - α) = m * Real.Gamma (1 - α) := by
      rw [Real.rpow_sub hθ, Real.rpow_one, div_eq_iff (Real.rpow_pos_of_pos hθ α).ne']
      linarith
    rw [← hpow, ← Real.rpow_mul hθ.le, mul_inv_cancel₀ h1α.ne', Real.rpow_one]
  · intro hθeq q hq
    rw [integral_frechet_fixedPoint_eval hα0 hα1 hm hζ hθ hq]
    simp only [frechetCDF, hq, ↓reduceIte]
    congr 1
    have hpow : θ ^ (1 - α) = m * Real.Gamma (1 - α) := by
      rw [hθeq, ← Real.rpow_mul hmΓ.le, inv_mul_cancel₀ h1α.ne', Real.rpow_one]
    have hθ_id : θ = m * θ ^ α * Real.Gamma (1 - α) := by
      rw [Real.rpow_sub hθ, Real.rpow_one, div_eq_iff (Real.rpow_pos_of_pos hθ α).ne'] at hpow
      linarith
    linarith [congrArg (· * q ^ (-ζ)) hθ_id]

end WantedExt.Economics.FrechetEfficienciesWanted
