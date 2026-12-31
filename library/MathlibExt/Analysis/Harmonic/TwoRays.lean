/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Analytic.RealSeriesRecentering
import MathlibExt.Analysis.Complex.RealLinesRigidity

/-!
# Harmonic functions sampled on two rays

Each sequence gives the Taylor coefficients on its own line. In degree $n>0$, the two
restrictions determine both angular coefficients exactly when $\sin(n\alpha)\ne 0$.
We compare functions only on the open disk, not on their arbitrary extensions outside it.
-/

open Set Metric Filter InnerProductSpace
open scoped Topology

namespace HarmonicRays

/-- The point $t e^{i\theta}$ on the line through zero at angle $\theta$. -/
@[expose] public noncomputable def ray (θ t : ℝ) : ℂ :=
  (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-- The coefficient of degree $n$ at zero in the Taylor series of $t\mapsto u(te^{i\theta})$. -/
@[expose] public noncomputable def coeff (u : ℂ → ℝ) (θ : ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n (fun t => u (ray θ t)) 0 / (n.factorial : ℝ)

/-- The sine coefficient of a harmonic function in positive degree $n$, read on the
line at angle $\pi/(2n)$. Only positive degrees are used. -/
@[expose] public noncomputable def sineCoeff (u : ℂ → ℝ) (n : ℕ) : ℝ :=
  coeff u (Real.pi / (2 * (n : ℝ))) n

/-- Values on the positive real axis at radii `r` and on the ray of angle `α` at radii `s`. -/
@[expose] public noncomputable def samples (u : ℂ → ℝ) (α : ℝ) (r s : ℕ → ℝ) :=
  (fun k => u (r k : ℂ), fun k => u (ray α (s k)))

/-- Positive radii strictly below `R` tending to zero. Repetitions are allowed. -/
@[expose] public def radii (R : ℝ) (r : ℕ → ℝ) : Prop :=
  (∀ k, r k ∈ Ioo 0 R) ∧ Tendsto r atTop (𝓝 0)

variable {R α : ℝ} {r s : ℕ → ℝ} {u v : ℂ → ℝ}

private lemma norm_ray (θ t : ℝ) : ‖ray θ t‖ = |t| := by
  rw [ray, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma ray_pow (θ t : ℝ) (n : ℕ) :
    ray θ t ^ n = ((t ^ n : ℝ) : ℂ) * Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
  rw [ray, mul_pow, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_assoc, Complex.exp_nat_mul]

private lemma quarter_turn {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (Real.pi / (2 * n)) = Real.pi / 2 := by
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

-- Apply the complex Taylor theorem before restricting to a line. The resulting real
-- series then converges for the entire interval |t| < R, not just near zero.
private lemma radial_expansion (hR : 0 < R) (hu : HarmonicOnNhd u (ball (0 : ℂ) R)) :
    (∀ θ, AnalyticAt ℝ (fun t => u (ray θ t)) 0) ∧
    (∀ θ n, 1 ≤ n → coeff u θ n =
      coeff u 0 n * Real.cos (n * θ) + sineCoeff u n * Real.sin (n * θ)) ∧
    (∀ θ t : ℝ, t ∈ Ico 0 R → HasSum (fun n : ℕ => t ^ n * coeff u θ n) (u (ray θ t))) := by
  obtain ⟨F, hF, hFu⟩ := hu.exists_analyticOnNhd_ball_re_eq
  let c (n : ℕ) := iteratedDeriv n F 0 / (n.factorial : ℂ)
  let d (θ : ℝ) (n : ℕ) := (c n * Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I)).re
  have series (θ t : ℝ) (ht : |t| < R) :
      HasSum (fun n : ℕ => t ^ n * d θ n) (u (ray θ t)) := by
    have hz : ray θ t ∈ ball (0 : ℂ) R := by rwa [mem_ball, dist_zero_right, norm_ray]
    rw [← hFu hz]
    have hs := Complex.hasSum_taylorSeries_on_ball hF.differentiableOn hz
    refine (Complex.hasSum_re hs).congr_fun fun n => ?_
    dsimp only [d, c]
    rw [← Complex.re_ofReal_mul, sub_zero, smul_eq_mul, smul_eq_mul, ray_pow]
    congr 1
    ring
  have partials (θ t : ℝ) (ht : |t| < R) :
      Tendsto (fun N => ∑ n ∈ Finset.range N, t ^ n • d θ n) atTop
        (𝓝 ((fun x => u (ray θ x)) (0 + t))) := by
    simpa only [smul_eq_mul, zero_add] using (series θ t ht).tendsto_sum_nat
  have hd (θ : ℝ) (n : ℕ) : coeff u θ n = d θ n := by
    rw [coeff, Real.iteratedDeriv_eq_factorial_smul_of_power_series
      (f := fun x => u (ray θ x)) (a := 0) hR (partials θ) n, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by positivity)
  refine ⟨fun θ => Real.analyticAt_of_power_series_partial_sums (a := 0) (partials θ)
    (by simpa using hR), ?_, ?_⟩
  · intro θ n hn
    rw [hd, hd, sineCoeff, hd]
    simp only [d, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      quarter_turn hn, mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    ring
  · intro θ t ht
    have ht' : |t| < R := by rw [abs_of_nonneg ht.1]; exact ht.2
    exact (series θ t ht').congr_fun fun n => by rw [hd]

private lemma coeff_zero (u : ℂ → ℝ) (θ : ℝ) : coeff u θ 0 = u 0 := by
  simp [coeff, ray]

private lemma coeff_of_samples {θ : ℝ} (hr : radii R r)
    (hu : AnalyticAt ℝ (fun t => u (ray θ t)) 0)
    (hv : AnalyticAt ℝ (fun t => v (ray θ t)) 0)
    (h : ∀ k, u (ray θ (r k)) = v (ray θ (r k))) : coeff u θ = coeff v θ := by
  have ht : Tendsto r atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr.2, Eventually.of_forall fun k => (hr.1 k).1.ne'⟩
  have he : (fun t => u (ray θ t)) =ᶠ[𝓝 0] (fun t => v (ray θ t)) :=
    (hu.frequently_eq_iff_eventually_eq hv).mp (ht.frequently (Eventually.of_forall h).frequently)
  funext n
  exact congrArg (fun x : ℝ => x / n.factorial) (he.iteratedDeriv_eq n)

/-- For real harmonic functions on the open disk of radius $R$, agreement at positive
radii tending to zero along a line determines that line's Taylor coefficients at zero.
The two lines here have angles $0$ and $\alpha$, with independent sequences of radii.
The constant coefficient is the center value. In positive degree $n$ the directional
coefficient is $a_n\cos(n\theta)+b_n\sin(n\theta)$, where $a_n$ and $b_n$ are read at
angles $0$ and $\pi/(2n)$. The resulting series represents the function at every radius
in $[0,R)$. No restriction on the angle or distinctness of the samples is needed. -/
public theorem radial_taylor_from_samples (R α : ℝ) (r s : ℕ → ℝ) (u : ℂ → ℝ)
    (hr : radii R r) (hs : radii R s) (hu : HarmonicOnNhd u (ball (0 : ℂ) R)) :
    (∀ v : ℂ → ℝ, HarmonicOnNhd v (ball (0 : ℂ) R) →
      ((∀ k, u (r k : ℂ) = v (r k : ℂ)) → coeff u 0 = coeff v 0) ∧
      ((∀ k, u (ray α (s k)) = v (ray α (s k))) → coeff u α = coeff v α)) ∧
    (∀ θ, coeff u θ 0 = u 0) ∧
    (∀ θ n, 1 ≤ n → coeff u θ n =
      coeff u 0 n * Real.cos (n * θ) + sineCoeff u n * Real.sin (n * θ)) ∧
    (∀ θ t : ℝ, t ∈ Ico 0 R → HasSum (fun n : ℕ => t ^ n * coeff u θ n) (u (ray θ t))) := by
  have hR : 0 < R := (hr.1 0).1.trans (hr.1 0).2
  obtain ⟨ha, hd, hsum⟩ := radial_expansion hR hu
  refine ⟨fun v hv => ?_, coeff_zero u, hd, hsum⟩
  have hb := (radial_expansion hR hv).1
  refine ⟨fun h => coeff_of_samples hr (ha 0) (hb 0) ?_, coeff_of_samples hs (ha α) (hb α)⟩
  simpa [ray] using h

/-- **Sampled restrictions of a harmonic function to two radii.** Let $u$ be real harmonic
on $|z|<R$ for $R>0$ and $0<\alpha\le\pi$. On the positive real axis and on the ray of angle
$\alpha$, take two possibly different sequences of distinct positive radii below $R$
tending to zero. Each sequence of values determines the respective Taylor series at zero.
Every radial series sums to $u$ on the disk. Its constant term is $u(0)$ and its coefficient
of degree $n>0$ at angle $\theta$ is $a_n\cos(n\theta)+b_n\sin(n\theta)$, with $a_n$ the
real-axis coefficient and $b_n$ the coefficient at $\pi/(2n)$.

The radii imply $R>0$. Neither the angle bounds nor distinctness within each sequence
is needed for this conclusion. The determination and coefficient formulas are derived here.

Source: [Victor Ivrii, *Partial Differential Equations* (§6.4.1, (6.4.6)–(6.4.10), printed
p. 227) (not read; unverified)][ivrii2021pde], for the cosine and sine modes only. -/
public theorem radial_taylor_from_samples_of_distinct (R α : ℝ) (r s : ℕ → ℝ) (u : ℂ → ℝ)
    (_hR : 0 < R) (_hα : 0 < α) (_hπ : α ≤ Real.pi) (hr : radii R r) (hs : radii R s)
    (_hir : Function.Injective r) (_his : Function.Injective s)
    (hu : HarmonicOnNhd u (ball (0 : ℂ) R)) :
    (∀ v : ℂ → ℝ, HarmonicOnNhd v (ball (0 : ℂ) R) →
      ((∀ k, u (r k : ℂ) = v (r k : ℂ)) → coeff u 0 = coeff v 0) ∧
      ((∀ k, u (ray α (s k)) = v (ray α (s k))) → coeff u α = coeff v α)) ∧
    (∀ θ, coeff u θ 0 = u 0) ∧
    (∀ θ n, 1 ≤ n → coeff u θ n =
      coeff u 0 n * Real.cos (n * θ) + sineCoeff u n * Real.sin (n * θ)) ∧
    (∀ θ t : ℝ, t ∈ Ico 0 R → HasSum (fun n : ℕ => t ^ n * coeff u θ n) (u (ray θ t))) :=
  radial_taylor_from_samples R α r s u hr hs hu

-- A whole radial interval is determined by the Taylor coefficients for its direction.
private lemma eq_on_ray (hR : 0 < R) (hu : HarmonicOnNhd u (ball (0 : ℂ) R))
    (hv : HarmonicOnNhd v (ball (0 : ℂ) R)) {θ t : ℝ} (ht : t ∈ Ico 0 R)
    (h : coeff u θ = coeff v θ) : u (ray θ t) = v (ray θ t) := by
  have hsum := (radial_expansion hR hu).2.2 θ t ht
  rw [h] at hsum
  exact hsum.unique ((radial_expansion hR hv).2.2 θ t ht)

private lemma samples_eq_iff (α : ℝ) (hr : radii R r) (hs : radii R s)
    (hu : HarmonicOnNhd u (ball (0 : ℂ) R)) (hv : HarmonicOnNhd v (ball (0 : ℂ) R)) :
    samples u α r s = samples v α r s ↔ coeff u 0 = coeff v 0 ∧ coeff u α = coeff v α := by
  have hR : 0 < R := (hr.1 0).1.trans (hr.1 0).2
  obtain ⟨ha, hb⟩ := (radial_taylor_from_samples R α r s u hr hs hu).1 v hv
  rw [samples, samples, Prod.mk.injEq]
  constructor
  · exact fun ⟨h, h'⟩ => ⟨ha (congrFun h), hb (congrFun h')⟩
  · rintro ⟨h, h'⟩
    constructor <;> funext k
    · simpa [ray] using eq_on_ray hR hu hv (Ioo_subset_Ico_self (hr.1 k)) h
    · exact eq_on_ray hR hu hv (Ioo_subset_Ico_self (hs.1 k)) h'

private lemma recover_sine (hR : 0 < R) (hu : HarmonicOnNhd u (ball (0 : ℂ) R))
    {n : ℕ} (hn : 1 ≤ n) (hsin : Real.sin (n * α) ≠ 0) :
    sineCoeff u n = (coeff u α n - coeff u 0 n * Real.cos (n * α)) / Real.sin (n * α) := by
  rw [(radial_expansion hR hu).2.1 α n hn, add_sub_cancel_left, mul_div_cancel_right₀ _ hsin]

-- Use the two entire-function criteria only for the arithmetic of the directions.
private lemma resonance (α : ℝ) :
    ¬ Irrational (α / Real.pi) ↔ ∃ n : ℕ, 0 < n ∧ Real.sin (n * α) = 0 := by
  have h := Complex.exists_nonconstant_entire_real_on_two_lines_iff α
  rw [Complex.exists_nonconstant_entire_real_on_lines_iff _ (by simp)] at h
  have he (n : ℕ) : (Complex.exp ((α : ℂ) * Complex.I) ^ n).im = Real.sin (n * α) := by
    rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.exp_ofReal_mul_I_im]
  simpa only [Set.forall_mem_insert, Set.forall_mem_singleton, one_pow, Complex.one_im,
    true_and, he] using h.symm

private lemma sin_eq_zero_iff_dvd {p q : ℕ} (hq : 0 < q) (hpq : p.Coprime q)
    (hα : α / Real.pi = (p : ℝ) / q) (n : ℕ) : Real.sin (n * α) = 0 ↔ q ∣ n := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have he : (n : ℝ) * (α / Real.pi) = k := by
      rw [← mul_div_assoc, div_eq_iff Real.pi_ne_zero, hk]
    rw [hα, ← mul_div_assoc, div_eq_iff hq', mul_comm (k : ℝ)] at he
    apply hpq.symm.dvd_of_dvd_mul_right
    exact Int.natCast_dvd_natCast.mp ⟨k, by exact_mod_cast he⟩
  · rintro ⟨j, rfl⟩
    refine ⟨(j * p : ℕ), ?_⟩
    symm
    rw [← div_eq_iff Real.pi_ne_zero, mul_div_assoc, hα]
    push_cast
    field_simp

private lemma invisible_power (hR : 0 < R) (r s : ℕ → ℝ) {q : ℕ} (hq : 0 < q)
    (hsin : Real.sin (q * α) = 0) :
    let v := fun z : ℂ => (z ^ q).im
    HarmonicOnNhd v (ball (0 : ℂ) R) ∧ samples v α r s = (0, 0) ∧
      ∃ z ∈ ball (0 : ℂ) R, v z ≠ 0 := by
  have him (θ t : ℝ) : (ray θ t ^ q).im = t ^ q * Real.sin (q * θ) := by
    rw [ray_pow, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  refine ⟨fun z _ => (analyticAt_id.fun_pow q).harmonicAt_im, ?_, ?_⟩
  · apply Prod.ext <;> funext k
    · exact (congrArg Complex.im (Complex.ofReal_pow (r k) q).symm).trans (Complex.ofReal_im _)
    · change (ray α (s k) ^ q).im = 0
      rw [him, hsin, mul_zero]
  · refine ⟨ray (Real.pi / (2 * q)) (R / 2), ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_ray, abs_of_pos (half_pos hR)]
      exact half_lt_self hR
    · dsimp only
      rw [him, quarter_turn hq, Real.sin_pi_div_two, mul_one]
      exact (pow_pos (half_pos hR) q).ne'

private lemma kernel_iff (hr : radii R r) (hs : radii R s)
    (hu : HarmonicOnNhd u (ball (0 : ℂ) R)) {q : ℕ}
    (hres : ∀ n : ℕ, Real.sin (n * α) = 0 ↔ q ∣ n) :
    samples u α r s = (0, 0) ↔ u 0 = 0 ∧ (∀ n ≥ 1, coeff u 0 n = 0) ∧
      ∀ n ≥ 1, ¬ q ∣ n → sineCoeff u n = 0 := by
  have hR : 0 < R := (hr.1 0).1.trans (hr.1 0).2
  have hz (θ : ℝ) : coeff (fun _ => 0) θ = 0 := by
    funext n
    simp [coeff]
  have h := samples_eq_iff α hr hs hu (harmonicOnNhd_const (0 : ℝ))
  rw [hz, hz] at h
  refine h.trans ?_
  constructor
  · rintro ⟨h₀, hα⟩
    refine ⟨(coeff_zero u 0).symm.trans (congrFun h₀ 0), fun n _ => congrFun h₀ n, ?_⟩
    intro n hn hq
    rw [recover_sine hR hu hn (mt (hres n).mp hq), h₀, hα]
    simp
  · rintro ⟨h₀, hd, hb⟩
    have haxis : coeff u 0 = 0 := by
      funext n
      cases n with
      | zero => exact (coeff_zero u 0).trans h₀
      | succ n => exact hd _ (Nat.succ_pos n)
    refine ⟨haxis, ?_⟩
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (coeff_zero u α).trans h₀
    rw [(radial_expansion hR hu).2.1 α n hn, hd n hn, zero_mul, zero_add]
    by_cases hq : q ∣ n
    · rw [(hres n).mpr hq, mul_zero]; rfl
    · rw [hb n hn hq, zero_mul]; rfl

private lemma eq_of_irrational (hr : radii R r) (hs : radii R s) (hα : Irrational (α / Real.pi))
    (hu : HarmonicOnNhd u (ball (0 : ℂ) R)) (hv : HarmonicOnNhd v (ball (0 : ℂ) R))
    (hsamp : samples u α r s = samples v α r s) : EqOn u v (ball 0 R) := by
  have hR : 0 < R := (hr.1 0).1.trans (hr.1 0).2
  obtain ⟨hd, he⟩ := (samples_eq_iff α hr hs hu hv).mp hsamp
  have hall (θ : ℝ) : coeff u θ = coeff v θ := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [coeff_zero] using congrFun hd 0
    have hsin : Real.sin (n * α) ≠ 0 := fun h => (resonance α).mpr ⟨n, hn, h⟩ hα
    rw [(radial_expansion hR hu).2.1 θ n hn, (radial_expansion hR hv).2.1 θ n hn,
      recover_sine hR hu hn hsin, recover_sine hR hv hn hsin, hd, he]
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  have h := eq_on_ray hR hu hv (show ‖z‖ ∈ Ico 0 R from ⟨norm_nonneg _, hz⟩) (hall z.arg)
  simpa only [ray, Complex.norm_mul_exp_arg_mul_I] using h

/-- For real harmonic functions on the open disk of radius $R$, samples at positive radii
below $R$ tending to zero on rays of angles $0,\alpha$ determine the function on the disk
exactly when $\alpha/\pi$ is irrational. Both constant coefficients are the center value,
and subtraction and division recover each sine coefficient with $\sin(n\alpha)\ne0$.
For $\alpha/\pi=p/q$ with coprime natural numbers and $q>0$, zero samples are equivalent to
zero constant and cosine coefficients and zero sine coefficients outside multiples of $q$.
The imaginary part of $z^q$ is harmonic, has zero samples, and is nonzero somewhere in the
disk. The two sequences may differ and may have repetitions. -/
public theorem injectivity_iff_and_rational_kernel (R α : ℝ) (r s : ℕ → ℝ)
    (hr : radii R r) (hs : radii R s) :
    ((∀ u v : ℂ → ℝ, HarmonicOnNhd u (ball (0 : ℂ) R) →
      HarmonicOnNhd v (ball (0 : ℂ) R) → samples u α r s = samples v α r s →
      EqOn u v (ball 0 R)) ↔ Irrational (α / Real.pi)) ∧
    (∀ u : ℂ → ℝ, HarmonicOnNhd u (ball (0 : ℂ) R) →
      coeff u 0 0 = u 0 ∧ coeff u α 0 = u 0 ∧
      ∀ n : ℕ, 1 ≤ n → Real.sin (n * α) ≠ 0 → sineCoeff u n =
        (coeff u α n - coeff u 0 n * Real.cos (n * α)) / Real.sin (n * α)) ∧
    (∀ p q : ℕ, 0 < q → p.Coprime q → α / Real.pi = (p : ℝ) / q →
      (∀ u : ℂ → ℝ, HarmonicOnNhd u (ball (0 : ℂ) R) →
        (samples u α r s = (0, 0) ↔ u 0 = 0 ∧ (∀ n ≥ 1, coeff u 0 n = 0) ∧
          ∀ n ≥ 1, ¬ q ∣ n → sineCoeff u n = 0)) ∧
      (let v := fun z : ℂ => (z ^ q).im
       HarmonicOnNhd v (ball (0 : ℂ) R) ∧ samples v α r s = (0, 0) ∧
         ∃ z ∈ ball (0 : ℂ) R, v z ≠ 0)) := by
  have hR : 0 < R := (hr.1 0).1.trans (hr.1 0).2
  refine ⟨⟨?_, fun hα _ _ => eq_of_irrational hr hs hα⟩, ?_, ?_⟩
  · intro hinj
    by_contra hrat
    obtain ⟨q, hq, hsin⟩ := (resonance α).mp hrat
    obtain ⟨hv, hzero, z, hz, hne⟩ := invisible_power hR r s hq hsin
    exact hne (hinj _ _ hv (harmonicOnNhd_const 0) hzero hz)
  · exact fun u hu => ⟨coeff_zero u 0, coeff_zero u α, fun _ hn => recover_sine hR hu hn⟩
  · intro p q hq hpq hα
    have hres := sin_eq_zero_iff_dvd hq hpq hα
    exact ⟨fun _ hu => kernel_iff hr hs hu hres,
      invisible_power hR r s hq ((hres q).mpr (dvd_refl q))⟩

/-- **Exact angular obstruction to two-ray harmonic recovery.** Fix $R>0$ and
$0<\alpha\le\pi$. On real harmonic functions on $|z|<R$, the two sequences of samples
at angles $0,\alpha$ determine the function on the disk if and only if $\alpha/\pi$
is irrational. Each sequence of distinct radii lies in $(0,R)$ and tends to zero.
This is uniqueness from exact data, not stability.

Write $d_n,e_n$ for the Taylor coefficients on the two lines, determined by their respective
samples. Then $d_0=e_0=u(0)$, the cosine coefficient is $d_n$, and whenever $n\ge1$ and
$\sin(n\alpha)\ne0$, the sine coefficient is $(e_n-d_n\cos(n\alpha))/\sin(n\alpha)$.
If $\alpha/\pi=p/q$ in lowest terms with $p,q>0$, the kernel consists exactly of functions
with zero constant and cosine coefficients and only sine modes of positive degrees divisible
by $q$. It is independent of both sequences and contains the nonzero function
$z\mapsto\operatorname{Im}(z^q)$.

The radii already imply $R>0$. Neither their distinctness nor the angle bounds are needed,
and the kernel formula also allows zero numerator. The disk results are derived here.

Source: [Victor Ivrii, *Partial Differential Equations* (§6.4.1, (6.4.6)–(6.4.10), printed
p. 227) (not read; unverified)][ivrii2021pde], for the angular modes only. L. Flatto,
D. J. Newman, and H. S. Shapiro, *The level curves of harmonic functions*, Trans. Amer.
Math. Soc. 123 (1966), 425–436, §III.1, pp. 425–426 (not read; unverified), for uniqueness
at irrational multiples of $\pi$ and counterexamples at rational angles for entire planar
harmonic functions on two lines. -/
public theorem injectivity_iff_and_rational_kernel_of_distinct (R α : ℝ) (r s : ℕ → ℝ)
    (_hR : 0 < R) (_hα : 0 < α) (_hπ : α ≤ Real.pi) (hr : radii R r) (hs : radii R s)
    (_hir : Function.Injective r) (_his : Function.Injective s) :
    ((∀ u v : ℂ → ℝ, HarmonicOnNhd u (ball (0 : ℂ) R) →
      HarmonicOnNhd v (ball (0 : ℂ) R) → samples u α r s = samples v α r s →
      EqOn u v (ball 0 R)) ↔ Irrational (α / Real.pi)) ∧
    (∀ u : ℂ → ℝ, HarmonicOnNhd u (ball (0 : ℂ) R) →
      coeff u 0 0 = u 0 ∧ coeff u α 0 = u 0 ∧
      ∀ n : ℕ, 1 ≤ n → Real.sin (n * α) ≠ 0 → sineCoeff u n =
        (coeff u α n - coeff u 0 n * Real.cos (n * α)) / Real.sin (n * α)) ∧
    (∀ p q : ℕ, 0 < p → 0 < q → p.Coprime q → α / Real.pi = (p : ℝ) / q →
      (∀ u : ℂ → ℝ, HarmonicOnNhd u (ball (0 : ℂ) R) →
        (samples u α r s = (0, 0) ↔ u 0 = 0 ∧ (∀ n ≥ 1, coeff u 0 n = 0) ∧
          ∀ n ≥ 1, ¬ q ∣ n → sineCoeff u n = 0)) ∧
      (let v := fun z : ℂ => (z ^ q).im
       HarmonicOnNhd v (ball (0 : ℂ) R) ∧ samples v α r s = (0, 0) ∧
         ∃ z ∈ ball (0 : ℂ) R, v z ≠ 0)) :=
  let h := injectivity_iff_and_rational_kernel R α r s hr hs
  ⟨h.1, h.2.1, fun p q _hp => h.2.2 p q⟩

end HarmonicRays
