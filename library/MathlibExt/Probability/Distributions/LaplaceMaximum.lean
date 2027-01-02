/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ExponentialMaximum
public import MathlibExt.Probability.Distributions.ExponentialMoments
public import MathlibExt.Probability.Distributions.Laplace
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-!
# The maximum of the absolute values of independent Laplace variables

Two independent variables uniform on `[0, 1]` have a ratio whose logarithm is Laplace with
location `0` and scale `1`. The absolute value of a Laplace variable of location `0` and scale
`b > 0` is exponential with mean `b`, so the largest of `n` independent such absolute values has
distribution function `(1 - e^{-x/b}) ^ n` on `x ≥ 0` and the density `(n / b) e^{-x/b}
(1 - e^{-x/b}) ^ (n-1)` there; the probability of exceeding `x` is `1 - (1 - e^{-x/b}) ^ n`.
This is the null model of Baumgarten, Rumpf, Kessler and Schulz (2024) for the differential
binding score of a sequence variant and for the largest such score over the subsequences that
overlap the variant.

The Laplace law is `ProbabilityTheory.laplaceMeasure` of
`MathlibExt.Probability.Distributions.Laplace`, the exponential law is Mathlib's
`ProbabilityTheory.expMeasure`, and the uniform law on `[0, 1]` is Lebesgue measure restricted
to `[0, 1]`.

## Main results

* `ProbabilityTheory.map_log_div_uniformIcc`, `ProbabilityTheory.hasLaw_log_div_of_uniform`: the
  logarithm of a ratio of independent uniform variables is Laplace of location `0`, scale `1`;
* `ProbabilityTheory.map_abs_laplaceMeasure`,
  `ProbabilityTheory.hasLaw_abs_of_hasLaw_laplaceMeasure`: the absolute value of a Laplace
  variable of scale `b > 0` is exponential of rate `1 / b`;
* `ProbabilityTheory.measureReal_iSup_abs_le`: the distribution function of the largest absolute
  value of `n ≥ 1` independent Laplace variables;
* `ProbabilityTheory.laplace_null_of_max_abs`: all of these together, with the density of the
  largest absolute value and the upper tail used as a `p`-value.

## Implementation notes

The distribution function of the largest absolute value comes from
`ProbabilityTheory.iIndepFun.measureReal_iSup_le`
(`MathlibExt.Probability.Distributions.ExponentialMaximum`). Laws are compared through their
values on the intervals `(-∞, t]` (`MeasureTheory.Measure.ext_of_Iic`), which for the Laplace
law are computed from the density by the fundamental theorem of calculus. The ratio `W / Z` is
read with `w / 0` and `log 0` taken as `0`; those values occur only on a null set of the unit
square. In the law of the largest absolute value, the variables need only be almost everywhere
measurable, as `HasLaw` gives.

## References

* N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for identifying
  single nucleotide variants that affect transcription factor binding*, iScience 27 (2024)
  109765, STAR Methods.
-/

@[expose] public section

open MeasureTheory Set Real Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {b : ℝ}

-- The Laplace density is continuous, hence integrable on every compact interval.
private theorem continuous_laplacePDFReal (m b : ℝ) : Continuous (laplacePDFReal m b) := by
  unfold laplacePDFReal
  fun_prop

-- The integral over `[0, t]`, `t ≥ 0`, of the Laplace density of location `0` and scale `b > 0`.
private theorem integral_laplacePDFReal_of_nonneg (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z in (0 : ℝ)..t, laplacePDFReal 0 b z = (1 - Real.exp (-t / b)) / 2 := by
  rw [intervalIntegral.integral_congr (g := fun z => Real.exp (-z / b) / (2 * b)) fun z hz => ?_,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => -(Real.exp (-z / b) / 2))
      (fun z _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp
    ring
  · refine (((hasDerivAt_neg z).div_const b).exp.div_const 2).neg.congr_deriv ?_
    field_simp
  · rw [Set.uIcc_of_le ht] at hz
    simp [laplacePDFReal, abs_of_nonneg hz.1]

-- The Laplace law of a symmetric interval `[-t, t]`, `t ≥ 0`.
private theorem laplaceMeasure_Icc (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    laplaceMeasure 0 b (Icc (-t) t) = ENNReal.ofReal (1 - Real.exp (-t / b)) := by
  have hI (u v : ℝ) := (continuous_laplacePDFReal 0 b).intervalIntegrable (μ := volume) u v
  have hneg : ∫ z in (-t)..(0 : ℝ), laplacePDFReal 0 b z =
      ∫ z in (0 : ℝ)..t, laplacePDFReal 0 b z := by
    simpa [laplacePDFReal] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := t) (laplacePDFReal 0 b)).symm
  rw [laplaceMeasure, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (continuous_laplacePDFReal 0 b).integrableOn_Icc
      (.of_forall (laplacePDFReal_nonneg hb 0)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hI _ 0) (hI 0 _), hneg,
    integral_laplacePDFReal_of_nonneg hb ht, add_halves]

-- The exponential law of an interval `(-∞, t]`.
private theorem expMeasure_Iic {r : ℝ} (hr : 0 < r) (t : ℝ) :
    expMeasure r (Iic t) = ENNReal.ofReal (if 0 ≤ t then 1 - Real.exp (-(r * t)) else 0) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← ofReal_measureReal (measure_ne_top _ _), ← cdf_eq_real, cdf_expMeasure_eq hr]

/-- **Absolute value of the Laplace law.** For a scale `b > 0`, the image
of the Laplace law of location `0` and scale `b` under `x ↦ |x|` is the exponential law of rate
`1 / b`.

Source: N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for
identifying single nucleotide variants that affect transcription factor binding*, iScience 27
(2024) 109765, read in the PubMed Central version (PMC11088338): STAR Methods, Equations 3 to 5.
The distribution function of the absolute value is $0$ for $x<0$ and $1-e^{-x/b}$ for $x\ge 0$.
The proof is derived here: for `t ≥ 0` the Laplace law gives `[-t, t]` the mass `1 - e^{-t/b}`,
which is the exponential distribution function of rate `1 / b`. -/
theorem map_abs_laplaceMeasure (hb : 0 < b) :
    (laplaceMeasure 0 b).map (fun x => |x|) = expMeasure b⁻¹ := by
  have hp := isProbabilityMeasure_laplaceMeasure hb 0
  have habs : Measurable (fun x : ℝ => |x|) := by fun_prop
  have : IsProbabilityMeasure ((laplaceMeasure 0 b).map fun x => |x|) := inferInstance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply habs measurableSet_Iic, expMeasure_Iic (inv_pos.2 hb),
    show (fun x : ℝ => |x|) ⁻¹' Iic t = Icc (-t) t from by ext x; simp [abs_le]]
  rcases le_or_gt 0 t with ht | ht
  · rw [laplaceMeasure_Icc hb ht, ite_eq_left ht]
    congr 1
    rw [inv_mul_eq_div, neg_div]
  · rw [Set.Icc_eq_empty (by linarith), measure_empty, ite_eq_right (not_le.2 ht),
      ENNReal.ofReal_zero]

/-- **Absolute value of a Laplace random variable.** If `X` has
the Laplace law of location `0` and scale `b > 0`, then `|X|` has the exponential law of rate
`1 / b`.

Source: N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for
identifying single nucleotide variants that affect transcription factor binding*, iScience 27
(2024) 109765, read in the PubMed Central version (PMC11088338): STAR Methods, Equations 3
to 5. The proof is derived here, from `map_abs_laplaceMeasure`. -/
theorem hasLaw_abs_of_hasLaw_laplaceMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hb : 0 < b) (hX : HasLaw X (laplaceMeasure 0 b) P) :
    HasLaw (fun ω => |X ω|) (expMeasure b⁻¹) P :=
  HasLaw.fun_comp ⟨(by fun_prop : Measurable (fun x : ℝ => |x|)).aemeasurable,
    map_abs_laplaceMeasure hb⟩ hX

/-- **Distribution function of the largest absolute value.** For `n ≥ 1` independent random
variables with the Laplace law of location `0` and scale `b > 0`, and every `x ≥ 0`,

`P(max_i |X i| ≤ x) = (1 - e^{-x/b}) ^ n`.

Source: N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for
identifying single nucleotide variants that affect transcription factor binding*, iScience 27
(2024) 109765, read in the PubMed Central version (PMC11088338): STAR Methods, Equations 6
and 7, which give the distribution function of a maximum of independent variables and its value
`(1 - e^{-|x|/b})^n` for absolute Laplace variables. The proof is derived here, from
`map_abs_laplaceMeasure` and the distribution function of a maximum of independent random
variables. -/
theorem measureReal_iSup_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hb : 0 < b) (hn : 0 < n)
    (hX : ∀ i, HasLaw (X i) (laplaceMeasure 0 b) P) (hind : iIndepFun X P) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ⨆ i, |X i ω| ≤ x} = (1 - Real.exp (-x / b)) ^ n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have habs : iIndepFun (fun i ω => |X i ω|) P :=
    hind.comp (fun _ y => |y|) fun _ => by fun_prop
  rw [habs.measureReal_iSup_le x,
    Finset.prod_congr rfl fun i _ => by
      rw [measureReal_le_of_hasLaw_expMeasure (inv_pos.2 hb)
        (hasLaw_abs_of_hasLaw_laplaceMeasure hb (hX i)) hx, inv_mul_eq_div],
    Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, neg_div]

-- The derivative of `x ↦ (1 - e^{-x/b})^n`, the distribution function of the largest absolute
-- value, is the density below.
private theorem hasDerivAt_one_sub_exp_pow (hb : 0 < b) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x => (1 - Real.exp (-x / b)) ^ n)
      ((n : ℝ) / b * Real.exp (-x / b) * (1 - Real.exp (-x / b)) ^ (n - 1)) x := by
  have hinner : HasDerivAt (fun x : ℝ => -x / b) (-1 / b) x := by
    simpa using ((hasDerivAt_id x).neg.div_const b)
  have h1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x / b)) (Real.exp (-x / b) / b) x := by
    have h := hinner.exp.const_sub 1
    convert h using 1
    field_simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hasDerivAt_const x (1 : ℝ)
  · have h2 := h1.pow n
    convert h2 using 1
    rw [Nat.sub_one]
    field_simp

-- The candidate density of the largest absolute value, zero on the negative half-line.
private noncomputable def maxAbsDensity (b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then (n : ℝ) / b * Real.exp (-x / b) * (1 - Real.exp (-x / b)) ^ (n - 1) else 0

private theorem maxAbsDensity_nonneg (hb : 0 < b) (n : ℕ) (x : ℝ) : 0 ≤ maxAbsDensity b n x := by
  rw [maxAbsDensity]
  split_ifs with hx
  · have h1 : Real.exp (-x / b) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
    have : (0 : ℝ) ≤ 1 - Real.exp (-x / b) := by linarith
    positivity
  · exact le_rfl

-- The mass the candidate density gives to `(-∞, t]`.
private theorem withDensity_maxAbsDensity_Iic (hb : 0 < b) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (volume.withDensity fun x => ENNReal.ofReal (maxAbsDensity b n x)) (Iic t) =
      ENNReal.ofReal (if 0 ≤ t then (1 - Real.exp (-t / b)) ^ n else 0) := by
  rw [withDensity_apply _ measurableSet_Iic]
  rcases le_or_gt 0 t with ht | ht
  · rw [← Set.Iic_union_Ioc_eq_Iic ht, lintegral_union measurableSet_Ioc
      (Set.Iic_disjoint_Ioc le_rfl), ite_eq_left ht]
    have hzero : ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (maxAbsDensity b n x) = 0 := by
      rw [setLIntegral_congr (μ := volume) (s := Iic (0 : ℝ)) (t := Iio (0 : ℝ))
        Iio_ae_eq_Iic.symm]
      refine setLIntegral_eq_zero measurableSet_Iio fun x hx => ?_
      change ENNReal.ofReal (maxAbsDensity b n x) = 0
      rw [maxAbsDensity, ite_eq_right (not_le.2 hx), ENNReal.ofReal_zero]
    rw [hzero, zero_add]
    have hg : ∀ x ∈ Ioc (0 : ℝ) t, maxAbsDensity b n x =
        (n : ℝ) / b * Real.exp (-x / b) * (1 - Real.exp (-x / b)) ^ (n - 1) :=
      fun x hx => ite_eq_left hx.1.le
    have hcont : Continuous fun x : ℝ =>
        (n : ℝ) / b * Real.exp (-x / b) * (1 - Real.exp (-x / b)) ^ (n - 1) := by fun_prop
    have hint : IntegrableOn (maxAbsDensity b n) (Ioc 0 t) :=
      (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
        (fun x hx => (hg x hx).symm) measurableSet_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (maxAbsDensity_nonneg hb n))]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioc hg,
      ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_one_sub_exp_pow hb n x) (hcont.intervalIntegrable _ _)]
    simp [hn]
  · have : ∀ x ∈ Iic t, ENNReal.ofReal (maxAbsDensity b n x) = 0 := fun x hx => by
      rw [maxAbsDensity, ite_eq_right (not_le.2 (lt_of_le_of_lt hx ht)), ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Iic this, lintegral_zero,
      ite_eq_right (not_le.2 ht), ENNReal.ofReal_zero]

/-! ### The logarithm of a ratio of uniform variables -/

-- The standard Laplace law of `(-∞, t]`.
private theorem laplaceMeasure_one_Iic (t : ℝ) :
    laplaceMeasure 0 1 (Iic t) =
      ENNReal.ofReal (if t ≤ 0 then Real.exp t / 2 else 1 - Real.exp (-t) / 2) := by
  have hnonpos : ∀ u ≤ (0 : ℝ), laplaceMeasure 0 1 (Iic u) = ENNReal.ofReal (Real.exp u / 2) := by
    intro u hu
    rw [laplaceMeasure, withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun (g := fun x => ENNReal.ofReal (Real.exp x / 2)) measurableSet_Iic
        fun x hx => by simp [laplacePDFReal, abs_of_nonpos (le_trans hx hu)],
      ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_Iic u).div_const 2)
        (.of_forall fun x => by positivity),
      integral_div, integral_exp_Iic]
  rcases le_or_gt t 0 with ht | ht
  · rw [hnonpos t ht, ite_eq_left ht]
  · have h1 : Real.exp (-t / 1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [ite_eq_right (not_le.2 ht), ← Set.Iic_union_Ioc_eq_Iic ht.le,
      measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, hnonpos 0 le_rfl,
      laplaceMeasure, withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
        ((continuous_laplacePDFReal 0 1).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (.of_forall (laplacePDFReal_nonneg one_pos 0)), ← intervalIntegral.integral_of_le ht.le,
      integral_laplacePDFReal_of_nonneg one_pos ht.le,
      ← ENNReal.ofReal_add (by positivity) (by linarith)]
    congr 1
    rw [Real.exp_zero, div_one]
    ring

-- The uniform law on `[0, 1]` is a probability measure.
private theorem isProbabilityMeasure_uniformIcc :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

-- For `w > 0`, the uniform mass of the section `{z | log (w / z) ≤ t}`.
private theorem uniform_section (t : ℝ) {w : ℝ} (hw : 0 < w) :
    (volume.restrict (Icc (0 : ℝ) 1)) {z | Real.log (w / z) ≤ t} =
      ENNReal.ofReal (1 - min 1 (w * Real.exp (-t))) := by
  have hae : {z : ℝ | Real.log (w / z) ≤ t} =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      Ici (w * Real.exp (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne (0 : ℝ))]
      with z hz h0
    have hz0 : 0 < z := hz.1.lt_of_ne' h0
    change Real.log (w / z) ≤ t ↔ w * Real.exp (-t) ≤ z
    rw [Real.log_le_iff_le_exp (div_pos hw hz0), div_le_iff₀ hz0, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos t), mul_comm]
  have hset : Ici (w * Real.exp (-t)) ∩ Icc 0 1 = Icc (w * Real.exp (-t)) 1 := by
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, le_trans (by positivity) h.1, h.2⟩⟩
  rw [measure_congr hae, Measure.restrict_apply measurableSet_Ici, hset, Real.volume_Icc]
  rcases le_total 1 (w * Real.exp (-t)) with h | h
  · rw [min_eq_left h, sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (by linarith)]
  · rw [min_eq_right h]

-- `∫_0^u (1 - c w) dw`.
private theorem integral_one_sub_mul (c u : ℝ) :
    ∫ w in (0 : ℝ)..u, (1 - c * w) = u - c * u ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

-- The average over the first coordinate of the section mass.
private theorem integral_uniform_section (t : ℝ) :
    ∫ w in Icc (0 : ℝ) 1, (1 - min 1 (w * Real.exp (-t))) =
      (if t ≤ 0 then Real.exp t / 2 else 1 - Real.exp (-t) / 2) := by
  set c : ℝ := Real.exp (-t) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hcont : Continuous fun w : ℝ => 1 - min 1 (w * c) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hlow {u : ℝ} (hu : 0 ≤ u) (huc : u * c ≤ 1) :
      ∫ w in (0 : ℝ)..u, (1 - min 1 (w * c)) = u - c * u ^ 2 / 2 := by
    rw [← integral_one_sub_mul]
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [Set.uIcc_of_le hu] at hw
    rw [min_eq_right ((mul_le_mul_of_nonneg_right hw.2 hc0.le).trans huc), mul_comm]
  rcases le_or_gt t 0 with ht | ht
  · have hc1 : 1 ≤ c := Real.one_le_exp (by linarith)
    have hhigh : ∫ w in (1 / c : ℝ)..1, (1 - min 1 (w * c)) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun w hw => ?_).trans
        (by simp)
      rw [Set.uIcc_of_le ((div_le_one hc0).2 hc1)] at hw
      rw [min_eq_left ((div_le_iff₀ hc0).1 hw.1), sub_self]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / c)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), hhigh, add_zero,
      hlow (by positivity) (one_div_mul_cancel hc0.ne').le, ite_eq_left ht, hc, Real.exp_neg]
    field_simp
    norm_num
  · rw [hlow zero_le_one (by simpa [hc] using ht.le), ite_eq_right (not_le.2 ht)]
    norm_num

/-- **Logarithm of a ratio of uniform laws.** The image of the product of two
copies of the uniform law on `[0, 1]` under `(w, z) ↦ log (w / z)` is the Laplace law of location
`0` and scale `1`.

Source: N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for
identifying single nucleotide variants that affect transcription factor binding*, iScience 27
(2024) 109765, read in the PubMed Central version (PMC11088338): STAR Methods, Theorem 1,
which states it for random variables and credits S. Kotz, T. J. Kozubowski and K. Podgórski,
*The Laplace Distribution and Generalizations*, Birkhäuser (2001). The proof is derived here:
for `t ≥ 0` the section `{z | log (w / z) ≤ t}` of the unit square has uniform mass
`1 - min 1 (w e^{-t})`, whose average over `w` is the Laplace distribution function. -/
theorem map_log_div_uniformIcc :
    ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))).map
        (fun p : ℝ × ℝ => Real.log (p.1 / p.2)) = laplaceMeasure 0 1 := by
  have := isProbabilityMeasure_uniformIcc
  have := isProbabilityMeasure_laplaceMeasure one_pos 0
  have hg : Measurable fun p : ℝ × ℝ => Real.log (p.1 / p.2) :=
    Real.measurable_log.comp (measurable_fst.div measurable_snd)
  have : IsProbabilityMeasure
      (((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))).map
        fun p : ℝ × ℝ => Real.log (p.1 / p.2)) := inferInstance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hg measurableSet_Iic, Measure.prod_apply (hg measurableSet_Iic),
    laplaceMeasure_one_Iic, ← integral_uniform_section,
    ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop))
      (.of_forall fun w => sub_nonneg.2 (min_le_left _ _))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne (0 : ℝ))]
    with w hw h0 using uniform_section t (hw.1.lt_of_ne' h0)

/-- **Logarithm of a ratio of uniform random variables.** If `W` and `Z` are independent and
uniform on `[0, 1]`, then `log (W / Z)` has the Laplace law of location `0` and scale `1`.

Source: N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for
identifying single nucleotide variants that affect transcription factor binding*, iScience 27
(2024) 109765, read in the PubMed Central version (PMC11088338): STAR Methods, Theorem 1,
which credits S. Kotz, T. J. Kozubowski and K. Podgórski, *The Laplace Distribution and
Generalizations*, Birkhäuser (2001). The proof is derived here, from
`map_log_div_uniformIcc`. -/
theorem hasLaw_log_div_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W Z : Ω → ℝ}
    (hW : HasLaw W (volume.restrict (Icc (0 : ℝ) 1)) P)
    (hZ : HasLaw Z (volume.restrict (Icc (0 : ℝ) 1)) P) (hind : IndepFun W Z P) :
    HasLaw (fun ω => Real.log (W ω / Z ω)) (laplaceMeasure 0 1) P := by
  have := isProbabilityMeasure_uniformIcc
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hpair : HasLaw (fun ω => (W ω, Z ω))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) P := by
    refine ⟨hW.aemeasurable.prodMk hZ.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hZ.aemeasurable).1 hind,
      hW.map_eq, hZ.map_eq]
  have hlaw : HasLaw (fun p : ℝ × ℝ => Real.log (p.1 / p.2)) (laplaceMeasure 0 1)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    ⟨(Real.measurable_log.comp (measurable_fst.div measurable_snd)).aemeasurable,
      map_log_div_uniformIcc⟩
  exact hlaw.comp hpair

/-- **Laplace null of the largest absolute score.** Let `P` be a measure, `b > 0` and `n ≥ 1`.
Each part's distributional hypotheses make `P` a probability measure, which the source assumes;
this is derived here.

* If `W` and `Z` are independent and uniform on `[0, 1]`, then `D = log (W / Z)` has the Laplace
  law of location `0` and scale `1`.
* Let `X 0, …, X (n-1)` be independent random variables with the Laplace law of location `0`
  and scale `b`, and let `Y = max_i |X i|`. Then each `|X i|` has the exponential law of rate
  `1 / b`;
  `P(Y ≤ x) = (1 - e^{-x/b}) ^ n` for `x ≥ 0`; the law of `Y` has density
  `x ↦ (n / b) e^{-x/b} (1 - e^{-x/b}) ^ (n - 1)` on `x ≥ 0` and `0` below; and
  `P(Y > x) = 1 - (1 - e^{-x/b}) ^ n` for `x ≥ 0`.

Source: N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, *A statistical approach for
identifying single nucleotide variants that affect transcription factor binding*, iScience 27
(2024) 109765, read in the PubMed Central version (PMC11088338): STAR Methods, Theorem 1 for
the law of `log (W / Z)`; Equations 3 to 5 for the law of `|X i|`; Equations 6 to 8 and
Theorem 2 for the distribution function and the density of the maximum, which Equation 2
defines; and the sentence after Equation 9 for the `p`-value `1 - F(x)`. The source applies the
last part to the `n = 2m` scores of the subsequences overlapping a variant on both strands,
which it treats as independent; independence is a hypothesis here. -/
theorem laplace_null_of_max_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    (∀ W Z : Ω → ℝ, HasLaw W (volume.restrict (Icc (0 : ℝ) 1)) P →
        HasLaw Z (volume.restrict (Icc (0 : ℝ) 1)) P → IndepFun W Z P →
        HasLaw (fun ω => Real.log (W ω / Z ω)) (laplaceMeasure 0 1) P) ∧
      ∀ X : Fin n → Ω → ℝ, (∀ i, HasLaw (X i) (laplaceMeasure 0 b) P) → iIndepFun X P →
        (∀ i, HasLaw (fun ω => |X i ω|) (expMeasure b⁻¹) P) ∧
        (∀ x : ℝ, 0 ≤ x → P.real {ω | ⨆ i, |X i ω| ≤ x} = (1 - Real.exp (-x / b)) ^ n) ∧
        P.map (fun ω => ⨆ i, |X i ω|) = volume.withDensity (fun x => ENNReal.ofReal
          (if 0 ≤ x then (n : ℝ) / b * Real.exp (-x / b) * (1 - Real.exp (-x / b)) ^ (n - 1)
            else 0)) ∧
        ∀ x : ℝ, 0 ≤ x → P.real {ω | x < ⨆ i, |X i ω|} = 1 - (1 - Real.exp (-x / b)) ^ n := by
  refine ⟨fun W Z hW hZ hind => hasLaw_log_div_of_uniform hW hZ hind, fun X hX hind => ?_⟩
  -- The Laplace law of `X 0` makes `P` a probability measure.
  have : IsProbabilityMeasure P :=
    (hX ⟨0, hn⟩).isProbabilityMeasure_iff.2 (isProbabilityMeasure_laplaceMeasure hb 0)
  have hY : AEMeasurable (fun ω => ⨆ i, |X i ω|) P :=
    .iSup fun i => continuous_abs.measurable.comp_aemeasurable (hX i).aemeasurable
  refine ⟨fun i => hasLaw_abs_of_hasLaw_laplaceMeasure hb (hX i),
    fun x hx => measureReal_iSup_abs_le hb hn hX hind hx,
    Measure.ext_of_Iic _ _ fun t => ?_, fun x hx => ?_⟩
  · refine Eq.trans ?_ (withDensity_maxAbsDensity_Iic hb hn.ne' t).symm
    rw [Measure.map_apply₀ hY measurableSet_Iic.nullMeasurableSet]
    split_ifs with ht
    · rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact congrArg _ (measureReal_iSup_abs_le hb hn hX hind ht)
    · rw [ENNReal.ofReal_zero, show (fun ω => ⨆ i, |X i ω|) ⁻¹' Iic t = ∅ from
        Set.eq_empty_of_forall_notMem fun ω h =>
          ht ((Real.iSup_nonneg fun i => abs_nonneg (X i ω)).trans h), measure_empty]
  · have hnm : NullMeasurableSet {ω | ⨆ i, |X i ω| ≤ x} P :=
      hY.nullMeasurableSet_preimage (measurableSet_Iic (a := x))
    rw [← measureReal_iSup_abs_le hb hn hX hind hx, ← probReal_compl_eq_one_sub₀ hnm]
    congr 1
    ext ω
    simp [not_le]

end ProbabilityTheory
