/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengths
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Rates of convergence for the lengths of the Bolthausen–Sznitman coalescent

For the Bolthausen–Sznitman coalescent of a sample of `n` genes,
`Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengths` proves limits for the
internal length, the external length and the numbers of mutations on the internal and on the
external branches at rate `μ`. All four are rescaled by `(log n)² / n`. The two external quantities
are then centred: `log n + log log n` is subtracted from the rescaled external length, and
`μ (log n + log log n)` from the rescaled number of external mutations. Their limits are those of
the centred quantities. This module bounds the distance to the four limits.

## Main result

* `rate_internalLength_externalLength`: at each frequency, the characteristic functions of the
  rescaled internal length and number of internal mutations, and those of the rescaled and centred
  external length and number of external mutations, are within a constant times `1 / √(log n)` of
  their limits. The probability that the rescaled internal length, or the rescaled number of
  internal mutations, is at least `ε > 0` away from its limit is at most a constant times
  `1 / √(log n)`.

The limits are those of G. Kersting, J. C. Pardo and A. Siri-Jégousse, "Total internal and external
lengths of the Bolthausen-Sznitman coalescent", J. Appl. Probab. 51A (2014), 73–86 (preprint
arXiv:1302.1463), and the limit law of the total length is that of M. Drmota, A. Iksanov, M. Möhle
and U. Rösler, "Asymptotic results concerning the total branch length of the Bolthausen–Sznitman
coalescent", Stochastic Process. Appl. 117 (2007), 1404–1421. This module proves the stated rate
bounds.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology unitInterval
open scoped NNReal ENNReal

namespace Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengths

open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open WantedExt.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengthsWanted

local notation "Steps" n => ℕ → (SamplePartition n → SamplePartition n) × ℝ

variable {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] {X V : Ω → ℝ}

/-! ### Characteristic functions from Laplace transforms -/

/-- The distance of `exp (iθv)` to `exp (iθ)` is at most a multiple of that of `exp (-v)` to
`exp (-1)`. -/
private lemma norm_cexp_sub_le (θ v : ℝ) :
    ‖Complex.exp ((θ * v : ℝ) * Complex.I) - Complex.exp (θ * Complex.I)‖ ≤
      Real.exp 2 * (|θ| + 2) * |Real.exp (-v) - Real.exp (-1)| := by
  have h1 : ‖Complex.exp ((θ * v : ℝ) * Complex.I) - Complex.exp (θ * Complex.I)‖ ≤
      |θ| * |v - 1| := by
    have h2 : Complex.exp ((θ * v : ℝ) * Complex.I) - Complex.exp (θ * Complex.I) =
        Complex.exp (θ * Complex.I) * (Complex.exp (Complex.I * ((θ * (v - 1) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have h2 : ‖Complex.exp ((θ * v : ℝ) * Complex.I) - Complex.exp (θ * Complex.I)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h3 : Real.exp 2 * |Real.exp (-v) - Real.exp (-1)| = |Real.exp (2 - v) - Real.exp 1| := by
    rw [← abs_of_pos (Real.exp_pos 2), ← abs_mul, mul_sub, ← Real.exp_add, ← Real.exp_add]
    norm_num [sub_eq_add_neg]
  have h4 := Real.add_one_le_exp (1 : ℝ)
  have h5 : Real.exp 2 * (|θ| + 2) * |Real.exp (-v) - Real.exp (-1)| =
      (|θ| + 2) * |Real.exp (2 - v) - Real.exp 1| := by rw [← h3]; ring
  rw [h5]
  rcases le_total v 2 with h | h
  · refine h1.trans ?_
    have h6 : |v - 1| ≤ |Real.exp (2 - v) - Real.exp 1| := by
      rcases le_total v 1 with h7 | h7
      · have h8 : Real.exp (2 - v) = Real.exp 1 * Real.exp (1 - v) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h9 := Real.add_one_le_exp (1 - v)
        rw [abs_of_nonpos (by linarith), h8, abs_of_nonneg (by nlinarith)]
        nlinarith
      · have h8 : Real.exp 1 = Real.exp (2 - v) * Real.exp (v - 1) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h9 := Real.add_one_le_exp (v - 1)
        have h10 := Real.one_le_exp (sub_nonneg.2 h)
        rw [abs_of_nonneg (by linarith), h8, abs_of_nonpos (by nlinarith)]
        nlinarith
    gcongr
    linarith
  · refine h2.trans ?_
    have h6 : 1 ≤ |Real.exp (2 - v) - Real.exp 1| := by
      have h7 : Real.exp (2 - v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [abs_of_nonpos (by linarith)]
      linarith
    nlinarith [abs_nonneg θ]

/-- The mean distance of `exp (-V)` to `exp (-1)`, from the Laplace transform of `V` at `1` and
at `2`. -/
private lemma integral_abs_exp_neg_sub_le (hV : Measurable V) (hV0 : ∀ ω, 0 ≤ V ω) {δ s : ℝ}
    (hs : 0 < s) (h1 : |∫ ω, Real.exp (-(1 * V ω)) ∂Q - Real.exp (-1)| ≤ δ)
    (h2 : |∫ ω, Real.exp (-(2 * V ω)) ∂Q - Real.exp (-2)| ≤ δ) :
    ∫ ω, |Real.exp (-V ω) - Real.exp (-1)| ∂Q ≤ (3 * δ * s + 1 / s) / 2 := by
  have hi : ∀ r : ℝ, 0 ≤ r → Integrable (fun ω => Real.exp (-(r * V ω))) Q := fun r hr =>
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr (hV0 ω))))
  have hi1 := hi 1 zero_le_one
  have hi2 := hi 2 zero_le_two
  have hsq : ∀ ω, |Real.exp (-V ω) - Real.exp (-1)| ≤ s / 2 * (Real.exp (-(2 * V ω)) -
      2 * Real.exp (-1) * Real.exp (-(1 * V ω)) + Real.exp (-2)) + 1 / s / 2 := fun ω => by
    have e1 : Real.exp (-(2 * V ω)) = Real.exp (-V ω) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [e1, e2, one_mul]
    set f := Real.exp (-V ω) - Real.exp (-1) with hf
    have e3 : Real.exp (-V ω) ^ 2 - 2 * Real.exp (-1) * Real.exp (-V ω) + Real.exp (-1) ^ 2 =
        |f| ^ 2 := by rw [sq_abs, hf]; ring
    have e4 : s / 2 * |f| ^ 2 + 1 / s / 2 - |f| = s / 2 * (|f| - 1 / s) ^ 2 := by
      field_simp
      ring
    rw [e3]
    have : 0 ≤ s / 2 * (|f| - 1 / s) ^ 2 := by positivity
    linarith
  have hi3 : Integrable (fun ω => Real.exp (-(2 * V ω)) -
      2 * Real.exp (-1) * Real.exp (-(1 * V ω))) Q := hi2.sub (hi1.const_mul _)
  have hi4 : Integrable (fun ω => Real.exp (-(2 * V ω)) -
      2 * Real.exp (-1) * Real.exp (-(1 * V ω)) + Real.exp (-2)) Q :=
    hi3.add (integrable_const _)
  have hi5 : Integrable (fun ω => s / 2 * (Real.exp (-(2 * V ω)) -
      2 * Real.exp (-1) * Real.exp (-(1 * V ω)) + Real.exp (-2)) + 1 / s / 2) Q :=
    (hi4.const_mul _).add (integrable_const _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) hi5
    (ae_of_all _ hsq)).trans ?_
  rw [integral_add (hi4.const_mul _) (integrable_const _), integral_const_mul,
    integral_add hi3 (integrable_const _), integral_sub hi2 (hi1.const_mul _),
    integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have e1 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]
    norm_num
  have e2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have e3 := Real.exp_pos (-1)
  have h3 := (abs_le.1 h1).1
  have h4 := (abs_le.1 h2).2
  have h5 : 0 ≤ δ := (abs_nonneg _).trans h1
  have h6 : ∫ ω, Real.exp (-(2 * V ω)) ∂Q -
      2 * Real.exp (-1) * ∫ ω, Real.exp (-(1 * V ω)) ∂Q + Real.exp (-2) ≤ 3 * δ := by
    nlinarith
  calc _ ≤ s / 2 * (3 * δ) + 1 / s / 2 := by gcongr
    _ = _ := by ring

/-- When `exp (-V)` is close to `exp (-1)` in mean, adding `a V` to `X` multiplies the
characteristic function at `t` by about `exp (i t a)`. -/
private lemma norm_charFun_add_mul_sub_le (hX : Measurable X) (hV : Measurable V)
    (hV0 : ∀ ω, 0 ≤ V ω) (a t : ℝ) :
    ‖charFun (Q.map fun ω => X ω + a * V ω) t -
      Complex.exp ((t * a : ℝ) * Complex.I) * charFun (Q.map X) t‖ ≤
        Real.exp 2 * (|t * a| + 2) * ∫ ω, |Real.exp (-V ω) - Real.exp (-1)| ∂Q := by
  have hi : ∀ Y : Ω → ℝ, Measurable Y →
      Integrable (fun ω => Complex.exp (t * Y ω * Complex.I)) Q := fun Y hY =>
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← integral_const_mul,
    ← integral_sub (hi _ (by fun_prop)) ((hi _ hX).const_mul _), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun ω => ?_)
  · refine (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => ?_)).const_mul _
    have h1 : Real.exp (-V ω) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hV0 ω))
    have h2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [Real.exp_pos (-V ω), Real.exp_pos (-1)]
  · refine le_trans (le_of_eq ?_) (norm_cexp_sub_le (t * a) (V ω))
    rw [show Complex.exp (t * ((X ω + a * V ω : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t * X ω : ℝ) * Complex.I) * Complex.exp ((t * a * V ω : ℝ) * Complex.I) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring,
      mul_comm (Complex.exp ((t * a : ℝ) * Complex.I)), ← Complex.ofReal_mul, ← mul_sub, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]

omit [IsProbabilityMeasure Q] in
/-- The characteristic function of a translate. -/
private lemma charFun_map_sub_const (hX : Measurable X) (b t : ℝ) :
    charFun (Q.map fun ω => X ω - b) t =
      charFun (Q.map X) t * Complex.exp (-(t * b : ℝ) * Complex.I) := by
  have h := charFun_map_add_const (μ := Q.map X) (-b) t
  rw [Measure.map_map (by fun_prop) hX, Real.inner_apply] at h
  rw [show (fun ω => X ω - b) = (fun x => x + -b) ∘ X from funext fun ω => sub_eq_add_neg _ _, h]
  congr 2
  push_cast
  ring

/-- A deviation probability from a bound on the characteristic function on an interval. -/
private lemma measure_abs_sub_ge_le (hX : Measurable X) (c : ℝ) {ε B : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ, |t| ≤ 4 / ε →
      ‖charFun (Q.map X) t - Complex.exp ((t * c : ℝ) * Complex.I)‖ ≤ B) :
    Q {ω | ε ≤ |X ω - c|} ≤ ENNReal.ofReal (2 * B) := by
  have hY : Measurable fun ω => X ω - c := hX.sub_const c
  have : IsProbabilityMeasure (Q.map fun ω => X ω - c) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hcf : ∀ t : ℝ, |t| ≤ 4 / ε → ‖1 - charFun (Q.map fun ω => X ω - c) t‖ ≤ B := fun t ht => by
    have h1 : Complex.exp ((t * c : ℝ) * Complex.I) * Complex.exp (-(t * c : ℝ) * Complex.I) =
        1 := by rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    rw [charFun_map_sub_const Q hX, ← h1, ← sub_mul, norm_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_sub_rev]
    exact h t ht
  have hb : (Q.map fun ω => X ω - c).real {x | ε / 2 < |x|} ≤ 2 * B := by
    refine (measureReal_abs_gt_le_integral_charFun (half_pos hε)).trans ?_
    have h1 : 2 * (ε / 2)⁻¹ = 4 / ε := by field_simp; ring
    have h2 : 0 < 4 / ε := by positivity
    rw [neg_mul, h1]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := B) fun t ht => ?_) (by positivity)).trans_eq ?_
    · rw [Set.uIoc_of_le (by linarith)] at ht
      exact hcf t (abs_le.2 ⟨ht.1.le, ht.2⟩)
    · rw [sub_neg_eq_add, abs_of_pos (by linarith)]
      field_simp
      ring
  have hQ := ENNReal.ofReal_le_ofReal hb
  rw [ofReal_measureReal, Measure.map_apply hY (measurableSet_lt measurable_const (by fun_prop))]
    at hQ
  exact (measure_mono fun ω hω => (half_lt_self hε).trans_le hω).trans hQ

/-! ### The genealogy -/

variable {n : ℕ}

/-- For the rescaled internal length `V`, `exp (-V)` is within `O(1 / √(log n))` of `exp (-1)` in
mean. -/
private lemma integral_internalLength_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∫ ω, |Real.exp (-(Real.log n ^ 2 / n * (internalLength volume n ω).toReal)) - Real.exp (-1)|
      ∂inputMeasure volume n ≤ C / √(Real.log n) := by
  obtain ⟨C₁, hC₁, h₁⟩ := Internal.laplace_internalLength_le zero_le_one
  obtain ⟨C₂, hC₂, h₂⟩ := Internal.laplace_internalLength_le zero_le_two
  refine ⟨(3 * (C₁ + C₂) + 1) / 2, by positivity, ?_⟩
  filter_upwards [h₁, h₂, eventually_gt_atTop 1] with n h1 h2 hn
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hs : 0 < √(Real.log n) := Real.sqrt_pos.2 hl
  refine (integral_abs_exp_neg_sub_le (inputMeasure volume n)
    ((measurable_internalLength volume n).ennreal_toReal.const_mul _)
    (fun ω => by positivity) (δ := (C₁ + C₂) / Real.log n) hs (h1.trans ?_) (h2.trans ?_)).trans
      (le_of_eq ?_)
  · gcongr
    linarith
  · gcongr
    linarith
  · have h3 : (C₁ + C₂) / Real.log n * √(Real.log n) = (C₁ + C₂) / √(Real.log n) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, Real.sqrt_div_self, ← div_eq_mul_inv]
    rw [mul_assoc, h3]
    ring

/-- The characteristic function of a count of mutations is close to that of its conditional mean
given the genealogy. -/
private lemma norm_charFun_count_sub_le (hn : 0 < n) (μ : ℝ≥0) (k : ℕ × ℕ → ℕ)
    {ℓ : (Steps n) → ℝ≥0∞} (hℓ : Measurable ℓ) (hle : ∀ ω, ℓ ω ≤ totalLength volume n ω)
    (hk : ∀ ω, (mutationKernel volume n μ ω).map k = poissonMeasure (μ * (ℓ ω).toNNReal))
    {c t : ℝ} (hc : |t * c| ≤ 1) :
    ‖charFun ((mutationMeasure volume n μ).map fun p => c * (k p.2 : ℝ)) t -
      charFun ((inputMeasure volume n).map fun ω => c * (ℓ ω).toReal) (μ * t)‖ ≤
        4 * μ * (t * c) ^ 2 * n := by
  have hkm : Measurable k := .of_discrete
  have hℓm := hℓ.ennreal_toReal
  set z : ℂ := (t * c : ℝ) * Complex.I with hz
  have hzn : ‖z‖ = |t * c| := by
    rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hzre : z.re = 0 := by simp [hz]
  -- the law of the count given the genealogy
  have h1 : charFun ((mutationMeasure volume n μ).map fun p => c * (k p.2 : ℝ)) t =
      ∫ ω, Complex.exp ((μ * (ℓ ω).toReal : ℝ) * (Complex.exp z - 1)) ∂inputMeasure volume n := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), mutationMeasure,
      Measure.integral_compProd]
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have h2 := charFun_map_cast_poissonMeasure (μ * (ℓ ω).toNNReal) (t * c)
      rw [charFun_apply_real, integral_map .of_discrete (by fun_prop), ← hk,
        integral_map .of_discrete .of_discrete] at h2
      simp only
      rw [hz, show ((μ * (ℓ ω).toReal : ℝ) : ℂ) = ((μ * (ℓ ω).toNNReal : ℝ≥0) : ℂ) by
        push_cast; rfl, ← h2]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only
      push_cast
      ring_nf
    · refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => ?_)
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h2 : charFun ((inputMeasure volume n).map fun ω => c * (ℓ ω).toReal) (μ * t) =
      ∫ ω, Complex.exp ((μ * (ℓ ω).toReal : ℝ) * z) ∂inputMeasure volume n := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hz]
    push_cast
    ring_nf
  -- the two integrands
  have h3 : ∀ x : ℝ, 0 ≤ x → ‖Complex.exp (x * (Complex.exp z - 1))‖ ≤ 1 ∧
      ‖Complex.exp (x * z)‖ = 1 ∧
      ‖Complex.exp (x * (Complex.exp z - 1)) - Complex.exp (x * z)‖ ≤ 2 * (t * c) ^ 2 * x :=
    fun x hx => by
      have e1 : (Complex.exp z - 1).re ≤ 0 := by
        have := Complex.re_le_norm (Complex.exp z)
        rw [Complex.norm_exp, hzre, Real.exp_zero] at this
        simpa using this
      have e2 : ‖Complex.exp (x * (Complex.exp z - 1))‖ ≤ 1 := by
        rw [Complex.norm_exp, Complex.re_ofReal_mul]
        exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hx e1)
      have e3 : ‖Complex.exp (x * z)‖ = 1 := by
        rw [Complex.norm_exp, Complex.re_ofReal_mul, hzre, mul_zero, Real.exp_zero]
      refine ⟨e2, e3, ?_⟩
      set w : ℂ := x * (Complex.exp z - 1 - z) with hw
      have e4 : ‖w‖ ≤ (t * c) ^ 2 * x := by
        rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx, mul_comm]
        have := Complex.norm_exp_sub_one_sub_id_le (x := z) (by rwa [hzn])
        rw [hzn, sq_abs] at this
        gcongr
      have e5 : Complex.exp (x * (Complex.exp z - 1)) - Complex.exp (x * z) =
          Complex.exp (x * z) * (Complex.exp w - 1) := by
        rw [show x * (Complex.exp z - 1) = x * z + w by rw [hw]; ring, Complex.exp_add]
        ring
      rcases le_total ‖w‖ 1 with h | h
      · rw [e5, norm_mul, e3, one_mul]
        linarith [Complex.norm_exp_sub_one_le h]
      · refine (norm_sub_le _ _).trans ?_
        linarith
  have hmean' := (lintegral_mono hle).trans (Internal.lintegral_totalLength_le hn)
  have htop := ne_top_of_le_ne_top (by finiteness) hmean'
  have hint := integrable_toReal_of_lintegral_ne_top hℓ.aemeasurable htop
  have hmean : ∫ ω, (ℓ ω).toReal ∂inputMeasure volume n ≤ 2 * n := by
    rw [integral_toReal hℓ.aemeasurable (ae_lt_top hℓ htop)]
    exact (ENNReal.toReal_mono (by finiteness) hmean').trans_eq (by simp)
  rw [h1, h2, ← integral_sub]
  · refine (norm_integral_le_of_norm_le ((hint.const_mul μ).const_mul (2 * (t * c) ^ 2))
      (ae_of_all _ fun ω => (h3 _ (by positivity)).2.2)).trans ?_
    rw [integral_const_mul, integral_const_mul]
    calc _ ≤ 2 * (t * c) ^ 2 * (μ * (2 * n)) := by gcongr
      _ = _ := by ring
  · exact Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun ω => (h3 _ (by positivity)).1)
  · exact Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun ω => (h3 _ (by positivity)).2.1.le)

/-- The error of `norm_charFun_count_sub_le` at the scale `(log n)² / n` is at most
`1 / √(log n)` for large `n`, uniformly on `[-T, T]`. -/
private lemma eventually_count_error_le (μ : ℝ≥0) (T : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ T →
    |t * (Real.log n ^ 2 / n)| ≤ 1 ∧
      4 * μ * (t * (Real.log n ^ 2 / n)) ^ 2 * n ≤ 1 / √(Real.log n) := by
  have hlim : ∀ k : ℕ, Tendsto (fun n : ℕ => Real.log n ^ k / n) atTop (𝓝 0) := fun k => by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k
      one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := (hlim 2).const_mul T
  have h2 := (hlim 5).const_mul (4 * μ * T ^ 2)
  rw [mul_zero] at h1 h2
  filter_upwards [h1.eventually_le_const zero_lt_one, h2.eventually_le_const zero_lt_one,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n h3 h4 hl hn t ht
  change 1 ≤ Real.log n at hl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(Real.log n) := Real.sqrt_pos.2 (by linarith)
  have hs1 : √(Real.log n) ≤ Real.log n := Real.sqrt_le_self_iff.2 (Or.inr hl)
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (show 0 ≤ Real.log n ^ 2 / n by positivity)]
    exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans h3
  · rw [le_div_iff₀ hs]
    calc 4 * μ * (t * (Real.log n ^ 2 / n)) ^ 2 * n * √(Real.log n)
        = 4 * μ * |t| ^ 2 * (Real.log n ^ 4 / n) * √(Real.log n) := by
          rw [sq_abs]
          field_simp
      _ ≤ 4 * μ * T ^ 2 * (Real.log n ^ 4 / n) * Real.log n := by gcongr
      _ = 4 * μ * T ^ 2 * (Real.log n ^ 5 / n) := by ring
      _ ≤ 1 := h4

/-- The characteristic functions of the rescaled internal length, uniformly on `[-T, T]`. -/
private lemma norm_charFun_internalLength_sub_le {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖charFun ((inputMeasure volume n).map fun ω =>
        Real.log n ^ 2 / n * (internalLength volume n ω).toReal) t -
          Complex.exp (t * Complex.I)‖ ≤ C / √(Real.log n) := by
  obtain ⟨C, hC, h⟩ := integral_internalLength_le
  refine ⟨Real.exp 2 * (T + 2) * C, by positivity, h.mono fun n hn t ht => ?_⟩
  have key := norm_charFun_add_mul_sub_le (inputMeasure volume n) (X := fun _ => 0)
    measurable_const ((measurable_internalLength volume n).ennreal_toReal.const_mul
      (Real.log n ^ 2 / n)) (fun ω => by positivity) 1 t
  simp only [zero_add, one_mul, mul_one, Measure.map_const, measure_univ, one_smul,
    charFun_dirac, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at key
  refine key.trans ?_
  rw [mul_div_assoc]
  gcongr

/-- The characteristic functions of the rescaled and centered external length. -/
private lemma norm_charFun_externalLength_sub_le (t : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ‖charFun ((inputMeasure volume n).map fun ω => Real.log n ^ 2 / n *
      (externalLength volume n ω).toReal - Real.log n - Real.log (Real.log n)) t -
        Complex.exp (-(t * Complex.I)) *
          Complex.exp (-↑(Real.pi / 2 * |t|) + ↑(t * Real.log |t|) * Complex.I)‖ ≤
      C / √(Real.log n) := by
  obtain ⟨C, hC, h⟩ := integral_internalLength_le
  refine ⟨Real.exp 2 * (|t| + 2) * C + 1, by positivity, ?_⟩
  filter_upwards [h, (Internal.tendsto_sqrt_mul_charFun_totalLength t).eventually_le_const
    zero_lt_one, eventually_gt_atTop 1] with n h1 h2 hn
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hmL := (measurable_totalLength volume n).ennreal_toReal
  have hmI := (measurable_internalLength volume n).ennreal_toReal
  -- the external length is the difference of the total and the internal length
  have h3 : (fun ω => Real.log n ^ 2 / n * (externalLength volume n ω).toReal - Real.log n -
      Real.log (Real.log n)) =ᵐ[inputMeasure volume n]
      fun ω => (Real.log n ^ 2 / n * (totalLength volume n ω).toReal - Real.log n -
        Real.log (Real.log n)) + -1 * (Real.log n ^ 2 / n *
          (internalLength volume n ω).toReal) := by
    filter_upwards [ae_lt_top (measurable_totalLength volume n) (ne_top_of_le_ne_top (by finiteness)
      (Internal.lintegral_totalLength_le (zero_lt_one.trans hn)))] with ω hω
    rw [← internalLength_add_externalLength] at hω ⊢
    obtain ⟨h4, h5⟩ := ENNReal.add_lt_top.1 hω
    rw [ENNReal.toReal_add h4.ne h5.ne]
    ring
  have key := norm_charFun_add_mul_sub_le (inputMeasure volume n)
    (((hmL.const_mul (Real.log n ^ 2 / n)).sub_const (Real.log n)).sub_const
      (Real.log (Real.log n))) (hmI.const_mul (Real.log n ^ 2 / n)) (fun ω => by positivity) (-1) t
  rw [mul_neg, mul_one, abs_neg, Complex.ofReal_neg, neg_mul] at key
  rw [Measure.map_congr h3, add_div, mul_div_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (key.trans ?_) ?_)
  · gcongr
  · rw [← mul_sub, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
      one_mul, le_div_iff₀' (Real.sqrt_pos.2 hl)]
    exact h2

/-- **Rates of convergence for the internal and external lengths of the Bolthausen–Sznitman
coalescent.** For the Bolthausen–Sznitman coalescent (`Λ = volume` on `[0, 1]`) of a sample of `n`
genes, let `I⁽ⁿ⁾` and `E⁽ⁿ⁾` be the internal and external branch lengths (`internalLength`,
`externalLength`, read in `ℝ` through `ENNReal.toReal`), under `inputMeasure volume n`. Let `μ ≥ 0`
be a mutation rate per unit branch length, and let `M_I⁽ⁿ⁾` and `M_E⁽ⁿ⁾` be the numbers of mutations
on the internal and on the external branches. Under `mutationMeasure volume n μ`, whose points are
`(ω, (M_I⁽ⁿ⁾, M_E⁽ⁿ⁾))`, they are, given the genealogy `ω`, independent Poisson counts with means
`μ I⁽ⁿ⁾(ω)` and `μ E⁽ⁿ⁾(ω)`. There is a probability measure `ν` on `ℝ` with characteristic function
`exp (-(π / 2) |θ| + iθ log |θ|)` such that, for `Z` of law `ν`:

1. for every real `t` there is a `C > 0` such that, for all large enough `n`, the characteristic
   functions at `t` of `(log n)² / n · I⁽ⁿ⁾`, `(log n)² / n · E⁽ⁿ⁾ - log n - log log n`,
   `(log n)² / n · M_I⁽ⁿ⁾` and `(log n)² / n · M_E⁽ⁿ⁾ - μ log n - μ log log n` are within
   `C / √(log n)` of those of `1`, `Z - 1`, `μ` and `μ (Z - 1)`, respectively;
2. for every `ε > 0` there is a `C > 0` such that, for all large enough `n`, the probabilities of
   `|(log n)² / n · I⁽ⁿ⁾ - 1| ≥ ε` and of `|(log n)² / n · M_I⁽ⁿ⁾ - μ| ≥ ε` are at most
   `C / √(log n)`.

These are rates for the limits of `tendsto_internalLength_externalLength`. The limits come from the
works below; this module proves the stated rate bounds. The constant and the threshold for `n` can
depend on `μ` and on `t` or `ε`. They are not explicit, and the statement does not say that the
order `1 / √(log n)` is the best possible. The bounds on the characteristic functions hold at each
`t` separately and bound no distance between distribution functions.

Sources:
- G. Kersting, J. C. Pardo and A. Siri-Jégousse, "Total internal and external lengths of the
  Bolthausen-Sznitman coalescent", J. Appl. Probab. 51A (2014), 73–86,
  doi:10.1239/jap/1417528468, Theorem 1, Corollary 1 and Proposition 2 (Theorem 1.1, Corollary 1.2
  and Proposition 3.1 of the preprint arXiv:1302.1463), for the limits.
- M. Drmota, A. Iksanov, M. Möhle and U. Rösler, "Asymptotic results concerning the total branch
  length of the Bolthausen–Sznitman coalescent", Stochastic Process. Appl. 117 (2007), 1404–1421,
  for the limit law of the total length. -/
theorem rate_internalLength_externalLength (μ : ℝ≥0) :
    ∃ ν : ProbabilityMeasure ℝ,
      (∀ θ : ℝ, charFun (ν : Measure ℝ) θ =
        Complex.exp (-↑(Real.pi / 2 * |θ|) + ↑(θ * Real.log |θ|) * Complex.I)) ∧
      (∀ t : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        ‖charFun ((inputMeasure volume n).map (fun ω =>
          Real.log n ^ 2 / n * (internalLength volume n ω).toReal)) t -
          Complex.exp (t * Complex.I)‖ ≤ C / Real.sqrt (Real.log n) ∧
        ‖charFun ((inputMeasure volume n).map (fun ω =>
          Real.log n ^ 2 / n * (externalLength volume n ω).toReal -
            Real.log n - Real.log (Real.log n))) t -
          charFun ((ν : Measure ℝ).map (fun z => z - 1)) t‖ ≤ C / Real.sqrt (Real.log n) ∧
        ‖charFun ((mutationMeasure volume n μ).map (fun p =>
          Real.log n ^ 2 / n * (p.2.1 : ℝ))) t -
          Complex.exp (↑(μ * t : ℝ) * Complex.I)‖ ≤ C / Real.sqrt (Real.log n) ∧
        ‖charFun ((mutationMeasure volume n μ).map (fun p =>
          Real.log n ^ 2 / n * (p.2.2 : ℝ) - μ * Real.log n - μ * Real.log (Real.log n))) t -
          charFun ((ν : Measure ℝ).map (fun z : ℝ => (μ : ℝ) * (z - 1))) t‖ ≤
            C / Real.sqrt (Real.log n)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        inputMeasure volume n
          {ω | ε ≤ |Real.log n ^ 2 / n * (internalLength volume n ω).toReal - 1|} ≤
            ENNReal.ofReal (C / Real.sqrt (Real.log n)) ∧
        mutationMeasure volume n μ
          {p | ε ≤ |Real.log n ^ 2 / n * (p.2.1 : ℝ) - μ|} ≤
            ENNReal.ofReal (C / Real.sqrt (Real.log n))) := by
  obtain ⟨ν, hν, -⟩ := tendsto_internalLength_externalLength μ
  -- the characteristic functions of the internal length and of its count of mutations
  have hI : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖charFun ((inputMeasure volume n).map (fun ω =>
        Real.log n ^ 2 / n * (internalLength volume n ω).toReal)) t -
        Complex.exp (t * Complex.I)‖ ≤ C / √(Real.log n) ∧
      ‖charFun ((mutationMeasure volume n μ).map (fun p =>
        Real.log n ^ 2 / n * (p.2.1 : ℝ))) t -
        Complex.exp (↑(μ * t : ℝ) * Complex.I)‖ ≤ C / √(Real.log n) := by
    intro T hT
    obtain ⟨C₁, hC₁, h₁⟩ := norm_charFun_internalLength_sub_le hT
    obtain ⟨C₂, hC₂, h₂⟩ := norm_charFun_internalLength_sub_le (T := μ * T) (by positivity)
    refine ⟨C₁ + C₂ + 1, by positivity, ?_⟩
    filter_upwards [h₁, h₂, eventually_count_error_le μ T, eventually_gt_atTop 0]
      with n h1 h2 h3 hn t ht
    obtain ⟨h4, h5⟩ := h3 t ht
    refine ⟨(h1 t ht).trans (by gcongr; linarith), ?_⟩
    have h6 := norm_charFun_count_sub_le hn μ Prod.fst (measurable_internalLength volume n)
      (fun ω => by rw [← internalLength_add_externalLength]; exact le_self_add)
      (fun ω => by
        rw [mutationKernel, Kernel.prod_apply, Measure.map_fst_prod]
        simp [poissonMeasureKernel_apply]) h4
    have h7 := h2 (μ * t) (by rw [abs_mul, NNReal.abs_eq]; gcongr)
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (h6.trans h5) h7).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  -- the characteristic function of an affine image of the limit
  have hZ : ∀ a t : ℝ, charFun ((ν : Measure ℝ).map (fun z : ℝ => a * (z - 1))) t =
      Complex.exp (-(((a * t : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-↑(Real.pi / 2 * |a * t|) + ↑(a * t * Real.log |a * t|) * Complex.I) :=
    fun a t => by
      have h1 := charFun_map_sub_const (ν : Measure ℝ) measurable_id 1 (a * t)
      simp only [id, Measure.map_id, hν, mul_one] at h1
      rw [charFun_map_mul_comp (by fun_prop), h1, mul_comm, neg_mul]
  refine ⟨ν, hν, fun t => ?_, fun ε hε => ?_⟩
  · obtain ⟨C₁, hC₁, h₁⟩ := hI |t| (abs_nonneg t)
    obtain ⟨C₂, hC₂, h₂⟩ := norm_charFun_externalLength_sub_le t
    obtain ⟨C₃, hC₃, h₃⟩ := norm_charFun_externalLength_sub_le (μ * t)
    refine ⟨C₁ + C₂ + C₃ + 1, by positivity, ?_⟩
    filter_upwards [h₁, h₂, h₃, eventually_count_error_le μ |t|, eventually_gt_atTop 0]
      with n h1 h2 h3 h4 hn
    obtain ⟨h5, h6⟩ := h1 t le_rfl
    obtain ⟨h7, h8⟩ := h4 t le_rfl
    refine ⟨h5.trans (by gcongr; linarith), ?_, h6.trans (by gcongr; linarith), ?_⟩
    · have h9 := hZ 1 t
      simp only [one_mul] at h9
      rw [h9]
      exact h2.trans (by gcongr; linarith)
    · have h9 := norm_charFun_count_sub_le hn μ Prod.snd (measurable_externalLength volume n)
        (fun ω => by rw [← internalLength_add_externalLength]; exact le_add_self)
        (fun ω => by
          rw [mutationKernel, Kernel.prod_apply, Measure.map_snd_prod]
          simp [poissonMeasureKernel_apply]) h7
      have h10 := charFun_map_sub_const (mutationMeasure volume n μ)
        (X := fun p => Real.log n ^ 2 / n * (p.2.2 : ℝ)) (by fun_prop)
        (μ * Real.log n + μ * Real.log (Real.log n)) t
      have h11 := charFun_map_sub_const (inputMeasure volume n)
        ((measurable_externalLength volume n).ennreal_toReal.const_mul (Real.log n ^ 2 / n))
        (Real.log n + Real.log (Real.log n)) (μ * t)
      rw [show (μ : ℝ) * t * (Real.log n + Real.log (Real.log n)) =
        t * (μ * Real.log n + μ * Real.log (Real.log n)) by ring] at h11
      simp only [← sub_sub] at h10 h11
      rw [h11] at h3
      rw [h10, hZ μ t]
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (le_of_eq ?_) h3).trans
        ((add_le_add_left (h9.trans h8) _).trans ?_))
      · rw [← sub_mul, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
      · rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · obtain ⟨C, hC, h⟩ := hI (4 / ε) (by positivity)
    refine ⟨2 * C, by positivity, h.mono fun n hn => ?_⟩
    rw [mul_div_assoc]
    refine ⟨measure_abs_sub_ge_le _ ?_ 1 hε fun t ht => ?_,
      measure_abs_sub_ge_le _ ?_ μ hε fun t ht => ?_⟩
    · exact (measurable_internalLength volume n).ennreal_toReal.const_mul _
    · simpa only [mul_one] using (hn t ht).1
    · fun_prop
    · simpa only [mul_comm t] using (hn t ht).2

end Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengths
