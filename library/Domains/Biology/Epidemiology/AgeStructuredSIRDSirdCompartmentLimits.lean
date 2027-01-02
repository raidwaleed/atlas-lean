/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AgeStructuredSIRD
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Limits of the counts under the linearizing vaccination law

Suppose that every age class has positive contact with itself. Take a solution of the SIRD system on
`[0, ∞)` under the quotient law with positive gains, which starts in the population box and stays in
the regularity domain at all nonnegative times. Then the susceptible, recovered and deceased counts
have finite limits. The law may prescribe negative rates, and box membership is assumed only at
time zero.

* The susceptible counts and the infection hazards are continuous, do not vanish, and are
  nonnegative at time zero. So they stay positive, and the infected counts are positive at positive
  times.
* Under the law each infected count `I` solves `I'' + α₂ I' + α₁ I = 0`. A positive solution cannot
  oscillate, so the characteristic roots are real. Hence `I` is asymptotic to a positive multiple of
  `t ^ p * exp (-r t)` for some `r > 0`, the ratio `I' / I` tends to `-r`, and both `I` and `I'`
  tend to zero.
* The susceptible count in a class with removal rate `γ` and hazard `F` is
  `(I' / I + γ) / (F / I)`. The quotient `F / I` is a nonnegative combination of ratios of infected
  counts, each of which has a finite limit or tends to infinity. It is bounded below by a positive
  constant because of the contact within the class. So the susceptible count converges.
* The deceased count plus a fixed multiple of `I' + α₂ I` is constant, and so is the class total. So
  the deceased and the recovered counts converge as well.

## Main results

* `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_compartment_limits`: if contact
  within every class is positive, then along a solution on `[0, ∞)` under the quotient law with
  positive gains that starts in the box and stays in the regularity domain at all nonnegative times,
  the vectors of susceptible, recovered and deceased counts have finite limits.

## References

* The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
  locates exponential stability in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and
  J. J. Winkin, arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer].
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open Filter MeasureTheory Set Topology

/-- A function whose derivative vanishes at all positive times is constant there. -/
private theorem exists_eq_const {f : ℝ → ℝ} (hf : ∀ t > 0, HasDerivAt f 0 t) :
    ∃ c, ∀ t > 0, f t = c :=
  ⟨f 1, fun _ ht => isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hf s hs).deriv) ht (mem_Ioi.mpr one_pos)⟩

/-- The derivative of a function times an exponential. -/
private theorem hasDerivAt_mul_exp {f : ℝ → ℝ} {f' t : ℝ} (r : ℝ) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => f s * Real.exp (r * s)) ((f' + r * f t) * Real.exp (r * t)) t := by
  have he : HasDerivAt (fun s => Real.exp (r * s)) (Real.exp (r * t) * r) t := by
    simpa using ((hasDerivAt_id' t).const_mul r).exp
  exact (hf.mul he).congr_deriv (by ring)

section SecondOrder

variable {a b : ℝ} {y z : ℝ → ℝ}

/-- If `y' = z` and `z' = -b z - a y` at all positive times and `y` is positive there, then the
characteristic polynomial `r² - b r + a` has a nonnegative discriminant, because otherwise `y`
would oscillate. -/
private theorem four_mul_le_sq (hy : ∀ t > 0, HasDerivAt y (z t) t)
    (hz : ∀ t > 0, HasDerivAt z (-(b * z t) - a * y t) t) (hpos : ∀ t > 0, 0 < y t) :
    4 * a ≤ b ^ 2 := by
  by_contra! hlt
  obtain ⟨w, hw, hw2⟩ : ∃ w : ℝ, 0 < w ∧ w ^ 2 = a - b ^ 2 / 4 :=
    ⟨√(a - b ^ 2 / 4), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  -- A conserved quantity: the Wronskian of `exp (b t / 2) * y t` and `sin (w (t - 1))`, up to sign.
  obtain ⟨c, hc⟩ := exists_eq_const (f := fun t => ((z t + b / 2 * y t) * Real.sin (w * (t - 1)) -
      w * y t * Real.cos (w * (t - 1))) * Real.exp (b / 2 * t)) fun t ht => by
    have hl : HasDerivAt (fun s => w * (s - 1)) w t := by
      simpa using ((hasDerivAt_id' t).sub_const 1).const_mul w
    refine (hasDerivAt_mul_exp (b / 2) ((((hz t ht).fun_add ((hy t ht).const_mul (b / 2))).fun_mul
      hl.sin).fun_sub (((hy t ht).const_mul w).fun_mul hl.cos))).congr_deriv ?_
    refine mul_eq_zero_of_left ?_ _
    linear_combination y t * Real.sin (w * (t - 1)) * hw2
  have hp : 0 < 1 + Real.pi / w := by positivity
  have h₁ := hc 1 one_pos
  have h₂ := hc (1 + Real.pi / w) hp
  have hl : w * (1 + Real.pi / w - 1) = Real.pi := by field_simp; ring
  rw [← h₁] at h₂
  simp only [hl, sub_self, mul_zero, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero] at h₂
  have h₃ := mul_pos (mul_pos hw (hpos 1 one_pos)) (Real.exp_pos (b / 2 * 1))
  have h₄ := mul_pos (mul_pos hw (hpos _ hp)) (Real.exp_pos (b / 2 * (1 + Real.pi / w)))
  linarith

/-- If `y' = z` and `z' = -b z - a y` at all positive times with `a, b > 0`, and `y` is positive
there, then `y` is asymptotic to a positive multiple of `t ^ p * exp (-r t)` for some `r > 0`, and
its logarithmic derivative tends to `-r`. -/
private theorem exists_asymptotics (ha : 0 < a) (hb : 0 < b)
    (hy : ∀ t > 0, HasDerivAt y (z t) t)
    (hz : ∀ t > 0, HasDerivAt z (-(b * z t) - a * y t) t) (hpos : ∀ t > 0, 0 < y t) :
    ∃ c r p : ℝ, 0 < c ∧ 0 < r ∧
      Tendsto (fun t => y t / (t ^ p * Real.exp (-r * t))) atTop (𝓝 c) ∧
      Tendsto (fun t => z t / y t) atTop (𝓝 (-r)) := by
  have hdisc := four_mul_le_sq hy hz hpos
  -- The characteristic roots `r₂ ≤ r₁` are real and positive.
  obtain ⟨r₁, r₂, hr₂, hle, hsum, hprod⟩ :
      ∃ r₁ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ r₁ ∧ r₁ + r₂ = b ∧ r₁ * r₂ = a := by
    have hs := Real.sq_sqrt (sub_nonneg.mpr hdisc)
    have hs₀ := Real.sqrt_nonneg (b ^ 2 - 4 * a)
    have hsb : √(b ^ 2 - 4 * a) < b := (Real.sqrt_lt' hb).mpr (by linarith)
    exact ⟨(b + √(b ^ 2 - 4 * a)) / 2, (b - √(b ^ 2 - 4 * a)) / 2, by linarith, by linarith,
      by ring, by linear_combination -hs / 4⟩
  have hexp (r t : ℝ) : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  -- `z + r₁ y` is a multiple of `exp (-r₂ t)`.
  obtain ⟨A, hA⟩ := exists_eq_const (f := fun t => (z t + r₁ * y t) * Real.exp (r₂ * t))
    fun t ht => (hasDerivAt_mul_exp r₂ ((hz t ht).fun_add ((hy t ht).const_mul r₁))).congr_deriv
      (mul_eq_zero_of_left (by rw [← hsum, ← hprod]; ring) _)
  have hzA {t : ℝ} (ht : 0 < t) : z t = -r₁ * y t + A * Real.exp (-r₂ * t) := by
    linear_combination Real.exp (-r₂ * t) * hA t ht - (z t + r₁ * y t) * hexp r₂ t
  -- If this multiple is zero, then `y` is a multiple of `exp (-r₁ t)`.
  rcases eq_or_ne A 0 with rfl | hA₀
  · have hz₁ {t : ℝ} (ht : 0 < t) : z t = -r₁ * y t := by rw [hzA ht]; ring
    obtain ⟨c, hc⟩ := exists_eq_const (f := fun t => y t * Real.exp (r₁ * t)) fun t ht =>
      (hasDerivAt_mul_exp r₁ (hy t ht)).congr_deriv (mul_eq_zero_of_left (by rw [hz₁ ht]; ring) _)
    refine ⟨c, r₁, 0, ?_, hr₂.trans_le hle, ?_, ?_⟩
    · rw [← hc 1 one_pos]
      exact mul_pos (hpos 1 one_pos) (Real.exp_pos _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [Real.rpow_zero, one_mul, eq_div_iff (Real.exp_pos _).ne', ← hc t ht, mul_assoc, hexp,
        mul_one]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [hz₁ ht, mul_div_cancel_right₀ _ (hpos t ht).ne']
  -- Otherwise the smaller root dominates, with a linear factor if the roots coincide.
  · obtain ⟨c, p, q, hc₀, hyc, hq, hcq⟩ : ∃ c p q : ℝ, c ≠ 0 ∧
        Tendsto (fun t => y t / (t ^ p * Real.exp (-r₂ * t))) atTop (𝓝 c) ∧
        Tendsto (fun t => t ^ (-p)) atTop (𝓝 q) ∧ A * q = (r₁ - r₂) * c := by
      rcases hle.lt_or_eq with hlt | heq
      · have hd : 0 < r₁ - r₂ := sub_pos.mpr hlt
        obtain ⟨B, hB⟩ := exists_eq_const (f := fun t => (z t + r₂ * y t) * Real.exp (r₁ * t))
          fun t ht => (hasDerivAt_mul_exp r₁
            ((hz t ht).fun_add ((hy t ht).const_mul r₂))).congr_deriv
            (mul_eq_zero_of_left (by rw [← hsum, ← hprod]; ring) _)
        refine ⟨A / (r₁ - r₂), 0, 1, div_ne_zero hA₀ hd.ne', ?_, ?_, ?_⟩
        · have h₀ : Tendsto (fun t => Real.exp (-(r₁ - r₂) * t)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp
              (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hd))
          have h := ((h₀.const_mul B).const_sub A).div_const (r₁ - r₂)
          rw [mul_zero, sub_zero] at h
          refine h.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with t ht
          have he : Real.exp (-(r₁ - r₂) * t) * Real.exp (-r₂ * t) = Real.exp (-r₁ * t) := by
            rw [← Real.exp_add]; ring_nf
          rw [Real.rpow_zero, one_mul, div_eq_div_iff hd.ne' (Real.exp_pos _).ne']
          linear_combination -B * he - hzA ht + Real.exp (-r₁ * t) * hB t ht -
            (z t + r₂ * y t) * hexp r₁ t
        · simp only [neg_zero, Real.rpow_zero]
          exact tendsto_const_nhds
        · field_simp
      · subst heq
        obtain ⟨B, hB⟩ := exists_eq_const (f := fun t => y t * Real.exp (r₂ * t) - A * t)
          fun t ht => ((hasDerivAt_mul_exp r₂ (hy t ht)).sub
            ((hasDerivAt_id' t).const_mul A)).congr_deriv (by rw [← hA t ht]; ring)
        refine ⟨A, 1, 0, hA₀, ?_, tendsto_rpow_neg_atTop one_pos, by ring⟩
        have h := (tendsto_const_nhds (x := B)).div_atTop tendsto_id |>.const_add A
        rw [add_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        rw [Real.rpow_one, id_eq, eq_div_iff (mul_pos ht (Real.exp_pos _)).ne']
        linear_combination Real.exp (-r₂ * t) * div_mul_cancel₀ B ht.ne' -
          Real.exp (-r₂ * t) * hB t ht + y t * hexp r₂ t
    have hc : 0 < c := hc₀.symm.lt_of_le <| ge_of_tendsto hyc <| by
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact (div_pos (hpos t ht) (mul_pos (Real.rpow_pos_of_pos ht p) (Real.exp_pos _))).le
    refine ⟨c, r₂, p, hc, hr₂, hyc, ?_⟩
    have h := ((hq.const_mul A).div hyc hc₀).const_add (-r₁)
    rw [hcq, mul_div_cancel_right₀ _ hc₀, show -r₁ + (r₁ - r₂) = -r₂ by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h₁ := (hpos t ht).ne'
    have h₂ := (Real.rpow_pos_of_pos ht p).ne'
    have h₃ := (Real.exp_pos (-r₂ * t)).ne'
    rw [Pi.div_apply, hzA ht, Real.rpow_neg ht.le]
    field_simp

end SecondOrder

/-- The ratio of two functions `t ^ p * exp (-r t)` has a finite limit or tends to infinity. -/
private theorem weight_ratio (p q r s : ℝ) :
    (∃ L, Tendsto (fun t : ℝ => t ^ p * Real.exp (-r * t) / (t ^ q * Real.exp (-s * t)))
      atTop (𝓝 L)) ∨
    Tendsto (fun t : ℝ => t ^ p * Real.exp (-r * t) / (t ^ q * Real.exp (-s * t)))
      atTop atTop := by
  have heq : (fun t : ℝ => t ^ (p - q) * Real.exp (-(r - s) * t)) =ᶠ[atTop]
      fun t => t ^ p * Real.exp (-r * t) / (t ^ q * Real.exp (-s * t)) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [mul_div_mul_comm, ← Real.rpow_sub ht, ← Real.exp_sub]
    ring_nf
  rcases lt_trichotomy r s with h | rfl | h
  · refine .inr (((tendsto_exp_mul_div_rpow_atTop (q - p) (s - r) (sub_pos.mpr h)).congr' ?_).congr'
      heq)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← neg_sub q p, Real.rpow_neg ht.le, neg_sub, div_eq_inv_mul]
  · simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, mul_one] at heq
    rcases lt_trichotomy p q with h | rfl | h
    · have h₀ := tendsto_rpow_neg_atTop (sub_pos.mpr h)
      rw [neg_sub] at h₀
      exact .inl ⟨0, h₀.congr' heq⟩
    · simp only [sub_self, Real.rpow_zero] at heq
      exact .inl ⟨1, tendsto_const_nhds.congr' heq⟩
    · exact .inr ((tendsto_rpow_atTop (sub_pos.mpr h)).congr' heq)
  · exact .inl ⟨0, (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p - q) (r - s)
      (sub_pos.mpr h)).congr' heq⟩

/-- A finite sum of functions that are eventually nonnegative, and each of which has a finite limit
or tends to infinity, has a finite limit or tends to infinity. -/
private theorem sum_limit {n : ℕ} {f : Fin n → ℝ → ℝ} (h₀ : ∀ j, ∀ᶠ t in atTop, 0 ≤ f j t)
    (h : ∀ j, (∃ L, Tendsto (f j) atTop (𝓝 L)) ∨ Tendsto (f j) atTop atTop) :
    (∃ L, Tendsto (fun t => ∑ j, f j t) atTop (𝓝 L)) ∨
      Tendsto (fun t => ∑ j, f j t) atTop atTop := by
  by_cases hfin : ∀ j, ∃ L, Tendsto (f j) atTop (𝓝 L)
  · choose L hL using hfin
    exact .inl ⟨∑ j, L j, tendsto_finsetSum _ fun j _ => hL j⟩
  · push Not at hfin
    obtain ⟨j, hj⟩ := hfin
    refine .inr (tendsto_atTop_mono' _ ?_ ((h j).resolve_left (not_exists.mpr hj)))
    filter_upwards [eventually_all.mpr h₀] with t ht
    exact Finset.single_le_sum (f := fun j => f j t) (fun j _ => ht j) (Finset.mem_univ j)

variable {n : ℕ} (m : Parameters n) (a : Gains n)

/-- A solution on `[0, ∞)` under the quotient law that stays in the regularity domain is
differentiable at all positive times, and its derivative is the field. It is also continuous on
`[0, ∞)`. -/
private theorem solution_regularity {x : ℝ → State n}
    (hx : m.IsSolutionOn (m.law a ∘ x) x (Ici 0)) (hd : ∀ t ≥ 0, x t ∈ m.domain) :
    ContinuousOn x (Ici 0) ∧
      ∀ t > 0, HasDerivAt x (m.field (x t) (m.law a (x t))) t := by
  have hc : ContinuousOn x (Ici 0) := by
    intro t ht
    have ht' : (0 : ℝ) ≤ t + 1 := by linarith [mem_Ici.mp ht]
    have h := intervalIntegral.continuousOn_primitive_interval' (hx (t + 1) ht').1 left_mem_uIcc
    rw [uIcc_of_le ht'] at h
    refine (((h.const_add (x 0)).congr fun s hs => (hx s hs.1).2) t
      ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by simp, fun s hs => ⟨hs.2, hs.1.le⟩⟩
  refine ⟨hc, fun t ht => ?_⟩
  have hF (k : Fin n) : ContinuousOn (fun s => m.force (x s).1.2 k) (Ici 0) := by
    unfold Parameters.force
    fun_prop
  have hs : ContinuousOn (fun s => m.slope (x s)) (Ici 0) := by
    refine continuousOn_pi.mpr fun k => ?_
    unfold Parameters.slope
    fun_prop
  have hFs (k : Fin n) : ContinuousOn (fun s => m.force (m.slope (x s)) k) (Ici 0) := by
    unfold Parameters.force
    fun_prop
  have hu (k : Fin n) : ContinuousOn (fun s => m.law a (x s) k) (Ici 0) := by
    unfold Parameters.law
    refine ContinuousOn.div ?_ ?_ fun s hs => neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (m.efficacy_mem k).1.ne' (hd s hs k).1) (hd s hs k).2)
    · unfold Parameters.drift
      fun_prop
    · unfold Parameters.coefficient
      fun_prop
  have hf : ContinuousOn (fun s => m.field (x s) (m.law a (x s))) (Ici 0) := by
    simp only [Parameters.field]
    fun_prop
  have h := (intervalIntegral.integral_hasDerivAt_right (hx t ht.le).1
    ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hf.continuousAt (Ici_mem_nhds ht))).const_add (x 0)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (hx s hs.le).2

/-- A function that is continuous and nonzero on `[0, ∞)` and nonnegative at `0` is positive on
`[0, ∞)`. -/
private theorem pos_of_ne_zero {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) (h₀ : 0 ≤ f 0)
    (hne : ∀ t ≥ 0, f t ≠ 0) {t : ℝ} (ht : 0 ≤ t) : 0 < f t := by
  by_contra! hle
  obtain ⟨s, hs, hs₀⟩ := intermediate_value_Icc' ht (hc.mono Icc_subset_Ici_self) ⟨hle, h₀⟩
  exact hne s hs.1 hs₀

-- Self-contact matters for this theorem: a signed input need not preserve the box.
-- For example, with both removal rates γₖ = 2 and both forces equal to I₂, the modes
-- I₁ = exp(-t/2), I₂ = exp(-t) have positive gains (1/4, 1) and (1, 2), respectively.
-- The susceptible counts reconstructed from them are (3/2) exp(t/2) and 1.
/-- Sonveaux, Prieur, Besançon and Winkin state that the susceptible, recovered and deceased
counts converge under the linearizing feedback. The narrower version derived here assumes
positive within-class contact in every class. For positive gains and a solution from the box
under the quotient law staying in `𝒟` for all nonnegative times, all three vectors have
finite limits.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates exponential stability in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem sird_compartment_limits (hself : ∀ k, 0 < m.contact k k)
    (x : ℝ → State n) (h₀ : x 0 ∈ m.box)
    (hx : m.IsSolutionOn (m.law a ∘ x) x (Ici 0)) (hd : ∀ t ≥ 0, x t ∈ m.domain) :
    ∃ s r d : Fin n → ℝ, Tendsto (fun t => (x t).1.1) atTop (𝓝 s) ∧
      Tendsto (fun t => (x t).2.1) atTop (𝓝 r) ∧ Tendsto (fun t => (x t).2.2) atTop (𝓝 d) := by
  obtain ⟨hc, hderiv⟩ := solution_regularity m a hx hd
  have hw (k j : Fin n) : 0 ≤ m.transmission * (m.contact k j / m.size j) :=
    mul_nonneg m.transmission_mem.1.le (div_nonneg (m.contact_nonneg k j) (m.size_pos j).le)
  have hforce (i : Fin n → ℝ) (k : Fin n) :
      m.force i k = ∑ j, m.transmission * (m.contact k j / m.size j) * i j := by
    rw [Parameters.force, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- The four coordinates have the derivatives that the field prescribes.
  have hS' (k : Fin n) (t : ℝ) (ht : t > 0) : HasDerivAt (fun s => (x s).1.1 k)
      (-((x t).1.1 k * m.force (x t).1.2 k) - m.efficacy k * m.law a (x t) k * (x t).1.1 k) t :=
    hasDerivAt_pi.mp (hderiv t ht).fst.fst k
  have hI' (k : Fin n) (t : ℝ) (ht : t > 0) :
      HasDerivAt (fun s => (x s).1.2 k) (m.slope (x t) k) t :=
    hasDerivAt_pi.mp (hderiv t ht).fst.snd k
  have hR' (k : Fin n) (t : ℝ) (ht : t > 0) : HasDerivAt (fun s => (x s).2.1 k)
      (m.recovery k * (x t).1.2 k + m.efficacy k * m.law a (x t) k * (x t).1.1 k) t :=
    hasDerivAt_pi.mp (hderiv t ht).snd.fst k
  have hD' (k : Fin n) (t : ℝ) (ht : t > 0) :
      HasDerivAt (fun s => (x s).2.2 k) (m.mortality k * (x t).1.2 k) t :=
    hasDerivAt_pi.mp (hderiv t ht).snd.snd k
  -- Under the quotient law each infected count solves a linear equation of second order.
  have hz' (k : Fin n) (t : ℝ) (ht : t > 0) : HasDerivAt (fun s => m.slope (x s) k)
      (-(a.α₂ k * m.slope (x t) k) - a.α₁ k * (x t).1.2 k) t := by
    have hF : HasDerivAt (fun s => m.force (x s).1.2 k) (m.force (m.slope (x t)) k) t := by
      simp only [hforce]
      exact HasDerivAt.fun_sum fun j _ => (hI' j t ht).const_mul _
    have hu : m.law a (x t) k * m.coefficient (x t) k =
        -(a.α₂ k * m.slope (x t) k) - a.α₁ k * (x t).1.2 k - m.drift (x t) k :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero (m.efficacy_mem k).1.ne' (hd t ht.le k).1) (hd t ht.le k).2))
    rw [Parameters.coefficient, Parameters.drift] at hu
    exact (((hS' k t ht).mul hF).sub ((hI' k t ht).const_mul (m.removal k))).congr_deriv
      (by linear_combination hu)
  -- The susceptible counts and the hazards keep their initial sign, so infections are positive.
  have hS (k : Fin n) {t : ℝ} (ht : 0 ≤ t) : 0 < (x t).1.1 k :=
    pos_of_ne_zero (by fun_prop) (h₀ k).1 (fun s hs => (hd s hs k).1) ht
  have hF (k : Fin n) {t : ℝ} (ht : 0 ≤ t) : 0 < m.force (x t).1.2 k := by
    refine pos_of_ne_zero (f := fun s => m.force (x s).1.2 k) ?_ ?_ (fun s hs => (hd s hs k).2) ht
    · unfold Parameters.force
      fun_prop
    · rw [hforce]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hw k j) (h₀ j).2.1
  have hI (k : Fin n) (t : ℝ) (ht : t > 0) : 0 < (x t).1.2 k := by
    have hmono : StrictMonoOn (fun s => (x s).1.2 k * Real.exp (m.removal k * s)) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun s hs => ?_
      rw [interior_Ici, mem_Ioi] at hs
      rw [(hasDerivAt_mul_exp (m.removal k) (hI' k s hs)).deriv]
      refine mul_pos ?_ (Real.exp_pos _)
      rw [Parameters.slope, sub_add_cancel]
      exact mul_pos (hS k hs.le) (hF k hs.le)
    have h := hmono self_mem_Ici ht.le ht
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    exact pos_of_mul_pos_left ((h₀ k).2.1.trans_lt h) (Real.exp_pos _).le
  choose c r p hc₀ hr hIc hzI using fun k =>
    exists_asymptotics (a.first_pos k) (a.second_pos k) (hI' k) (hz' k) (hI k)
  -- The infected counts and their derivatives tend to zero.
  have hI₀ (k : Fin n) : Tendsto (fun t => (x t).1.2 k) atTop (𝓝 0) := by
    have h := (hIc k).mul (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p k) (r k) (hr k))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_mul_cancel₀ _ (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).ne'
  have hz₀ (k : Fin n) : Tendsto (fun t => m.slope (x t) k) atTop (𝓝 0) := by
    have h := (hzI k).mul (hI₀ k)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_mul_cancel₀ _ (hI k t ht).ne'
  -- The susceptible count is a quotient of quantities relative to the class's infected count.
  have hSlim (k : Fin n) : ∃ L, Tendsto (fun t => (x t).1.1 k) atTop (𝓝 L) := by
    have hterm (j : Fin n) :
        (∃ L, Tendsto (fun t => m.transmission * (m.contact k j / m.size j) *
          ((x t).1.2 j / (x t).1.2 k)) atTop (𝓝 L)) ∨
        Tendsto (fun t => m.transmission * (m.contact k j / m.size j) *
          ((x t).1.2 j / (x t).1.2 k)) atTop atTop := by
      rcases (hw k j).eq_or_lt with h | h
      · simp only [← h, zero_mul]
        exact .inl ⟨0, tendsto_const_nhds⟩
      have hq := (hIc j).div (hIc k) (hc₀ k).ne'
      have heq : (fun t => (x t).1.2 j / (t ^ p j * Real.exp (-r j * t)) /
          ((x t).1.2 k / (t ^ p k * Real.exp (-r k * t))) *
          (t ^ p j * Real.exp (-r j * t) / (t ^ p k * Real.exp (-r k * t)))) =ᶠ[atTop]
          fun t => (x t).1.2 j / (x t).1.2 k := by
        filter_upwards [eventually_gt_atTop 0] with t ht
        have h₁ := (hI k t ht).ne'
        have h₂ := (Real.rpow_pos_of_pos ht (p j)).ne'
        have h₃ := (Real.rpow_pos_of_pos ht (p k)).ne'
        field_simp
      rcases weight_ratio (p j) (p k) (r j) (r k) with ⟨L, hL⟩ | hL
      · exact .inl ⟨_, ((hq.mul hL).congr' heq).const_mul _⟩
      · exact .inr (((hq.pos_mul_atTop (div_pos (hc₀ j) (hc₀ k)) hL).congr' heq).const_mul_atTop h)
    have hterm₀ (j : Fin n) {t : ℝ} (ht : 0 < t) :
        0 ≤ m.transmission * (m.contact k j / m.size j) * ((x t).1.2 j / (x t).1.2 k) :=
      mul_nonneg (hw k j) (div_pos (hI j t ht) (hI k t ht)).le
    have hnum := (hzI k).add_const (m.removal k)
    have heq : (fun t => (m.slope (x t) k / (x t).1.2 k + m.removal k) /
        ∑ j, m.transmission * (m.contact k j / m.size j) * ((x t).1.2 j / (x t).1.2 k)) =ᶠ[atTop]
        fun t => (x t).1.1 k := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      have h₁ := (hI k t ht).ne'
      have h₂ := (hF k ht.le).ne'
      have hsum : ∑ j, m.transmission * (m.contact k j / m.size j) *
          ((x t).1.2 j / (x t).1.2 k) = m.force (x t).1.2 k / (x t).1.2 k := by
        rw [hforce, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, Parameters.slope]
      field_simp
      ring
    rcases sum_limit (fun j => (eventually_gt_atTop 0).mono fun t => hterm₀ j) hterm with
      ⟨L, hL⟩ | hL
    · have hLpos : 0 < L := by
        refine (mul_pos m.transmission_mem.1 (div_pos (hself k) (m.size_pos k))).trans_le
          (ge_of_tendsto hL ?_)
        filter_upwards [eventually_gt_atTop 0] with t ht
        have h := Finset.single_le_sum (fun j _ => hterm₀ j ht) (Finset.mem_univ k)
        rwa [div_self (hI k t ht).ne', mul_one] at h
      exact ⟨_, (hnum.div hL hLpos.ne').congr' heq⟩
    · exact ⟨0, (hnum.div_atTop hL).congr' heq⟩
  -- A linear combination of the deceased count, the infected count and its slope is conserved.
  have hDlim (k : Fin n) : ∃ L, Tendsto (fun t => (x t).2.2 k) atTop (𝓝 L) := by
    have hα := (a.first_pos k).ne'
    obtain ⟨C, hC⟩ := exists_eq_const (f := fun t => (x t).2.2 k +
        m.mortality k / a.α₁ k * (m.slope (x t) k + a.α₂ k * (x t).1.2 k)) fun t ht =>
      ((hD' k t ht).add (((hz' k t ht).add ((hI' k t ht).const_mul (a.α₂ k))).const_mul
        (m.mortality k / a.α₁ k))).congr_deriv (by field_simp; ring)
    refine ⟨_, ((((hz₀ k).add ((hI₀ k).const_mul (a.α₂ k))).const_mul
      (m.mortality k / a.α₁ k)).const_sub C).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← hC t ht]
    ring
  choose s hs using hSlim
  choose d hd' using hDlim
  -- The class totals are conserved, so the recovered counts converge as well.
  have hRlim (k : Fin n) : ∃ L, Tendsto (fun t => (x t).2.1 k) atTop (𝓝 L) := by
    obtain ⟨C, hC⟩ := exists_eq_const (f := fun t => (x t).1.1 k + (x t).1.2 k + (x t).2.1 k +
        (x t).2.2 k) fun t ht =>
      ((((hS' k t ht).add (hI' k t ht)).add (hR' k t ht)).add (hD' k t ht)).congr_deriv
        (by rw [Parameters.slope, Parameters.removal]; ring)
    refine ⟨C - s k - 0 - d k, ((((hs k).const_sub C).sub (hI₀ k)).sub (hd' k)).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← hC t ht]
    ring
  choose ρ hρ using hRlim
  exact ⟨s, ρ, d, tendsto_pi_nhds.mpr hs, tendsto_pi_nhds.mpr hρ, tendsto_pi_nhds.mpr hd'⟩

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
