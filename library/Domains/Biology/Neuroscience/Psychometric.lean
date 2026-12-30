/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import MathlibExt.Probability.Density.DistributionFunction

/-!
# Discrimination at a fixed performance level

The probability of choosing the target in a two-alternative comparison admits a
threshold normalization invariant under gain and noise-scale changes. The normalized
response and the transducer contribution to the Weibull slope have linear limits at
regular pedestals. As the exponent of a power-function transducer tends to zero, they tend to
those of the logarithmic transducer.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace Domains.Biology.Neuroscience.Psychometric

private theorem correct_probability {ρ : ℝ → ℝ≥0∞} (hm : Measurable ρ) (he : Function.Even ρ)
    [IsProbabilityMeasure (volume.withDensity ρ)] (z : ℝ) :
    (volume.withDensity ρ).real {w | 0 < z + w} = cdf (volume.withDensity ρ) z := by
  have h := setLIntegral_map (μ := volume) (measurableSet_Iio (a := z)) hm
    (measurable_neg : Measurable (Neg.neg : ℝ → ℝ))
  rw [Measure.map_neg_eq_self] at h
  have hs : {w | 0 < z + w} = Neg.neg ⁻¹' Iio z := by
    ext w
    change 0 < z + w ↔ -w < z
    constructor <;> intro hw <;> linarith
  rw [cdf_eq_real, ← measureReal_congr Iio_ae_eq_Iic, hs, measureReal_def, measureReal_def,
    withDensity_apply _ (measurable_neg measurableSet_Iio),
    withDensity_apply _ measurableSet_Iio, h]
  simp only [he _]

private theorem fine_threshold {f : ℝ → ℝ} {x a : ℝ} (hd : HasDerivAt f a x) (ha : 0 < a) :
    (∀ s : ℝ, Tendsto (fun t => (f (x + s * t) - f x) / (f (x + t) - f x))
      (𝓝[>] 0) (𝓝 s)) ∧
    (∀ g : ℝ → ℝ, (∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) → ContinuousAt g x →
      Tendsto (fun t => g (x + t) * t / (f (x + t) - f x)) (𝓝[>] 0) (𝓝 1)) := by
  have den : Tendsto (fun t => (f (x + t) - f x) / t) (𝓝[>] 0) (𝓝 a) := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using hd.tendsto_slope_zero_right
  constructor
  · intro s
    have inner := (((hasDerivAt_id' (0 : ℝ)).const_mul s).const_add x)
    have h := (show HasDerivAt f a (x + s * 0) by simpa using hd).comp 0 inner
    have num : Tendsto (fun t => (f (x + s * t) - f x) / t) (𝓝[>] 0) (𝓝 (a * s)) := by
      simpa only [Function.comp_apply, zero_add, add_zero, mul_zero, mul_one, div_eq_inv_mul,
        smul_eq_mul] using h.tendsto_slope_zero_right
    have lim := num.div den ha.ne'
    rw [mul_div_cancel_left₀ _ ha.ne'] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_div_div_cancel_right₀ (ne_of_gt ht) _ _
  · intro g hg hc
    have hx : Tendsto (fun t => x + t) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have H : ContinuousAt (fun t : ℝ => x + t) 0 := by fun_prop
      simpa only [add_zero] using H.continuousWithinAt (s := Ioi 0) |>.tendsto
    have lim := (hc.tendsto.comp hx).div den ha.ne'
    rw [(hg.self_of_nhds).unique hd, div_self ha.ne'] at lim
    exact lim.congr' (Eventually.of_forall fun t => div_div_eq_mul_div _ _ _)

private theorem power_examples :
    (StrictMono (fun t : ℝ => t ^ 3) ∧ HasDerivAt (fun t : ℝ => t ^ 3) 0 0 ∧
      ¬ Tendsto (fun t : ℝ => deriv (fun u => u ^ 3) t * t / t ^ 3) (𝓝[>] 0) (𝓝 1)) ∧
    (let r := fun t : ℝ => √t - √(-t)
     StrictMono r ∧ r 0 = 0 ∧ Tendsto (fun t => r t / t) (𝓝[≠] 0) atTop ∧
       ¬ Tendsto (fun t => deriv r t * t / r t) (𝓝[>] 0) (𝓝 1)) := by
  let r := fun t : ℝ => √t - √(-t)
  have hr {t : ℝ} (ht : 0 ≤ t) : r t = √t := by
    simp [r, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht)]
  have hl {t : ℝ} (ht : t ≤ 0) : r t = -√(-t) := by
    simp [r, Real.sqrt_eq_zero_of_nonpos ht]
  refine ⟨⟨Odd.strictMono_pow (show Odd 3 from ⟨1, rfl⟩),
    by simpa using hasDerivAt_pow 3 (0 : ℝ), ?_⟩, ?_, by simp, ?_, ?_⟩
  · intro h
    have he : (fun t : ℝ => deriv (fun u => u ^ 3) t * t / t ^ 3) =ᶠ[𝓝[>] 0] fun _ => 3 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [(hasDerivAt_pow 3 t).deriv]
      norm_num
      field_simp
    have := tendsto_nhds_unique (h.congr' he) tendsto_const_nhds
    norm_num at this
  · change StrictMono r
    intro a b hab
    rcases le_or_gt 0 a with ha | ha
    · rw [hr ha, hr (ha.trans hab.le)]
      exact Real.sqrt_lt_sqrt ha hab
    rcases le_or_gt b 0 with hb | hb
    · rw [hl (hab.le.trans hb), hl hb]
      exact neg_lt_neg (Real.sqrt_lt_sqrt (neg_nonneg.mpr hb) (neg_lt_neg hab))
    rw [hl ha.le, hr hb.le]
    exact lt_of_le_of_lt (neg_nonpos.mpr (Real.sqrt_nonneg _)) (Real.sqrt_pos.mpr hb)
  · have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (Real.continuous_sqrt.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with t ht using Real.sqrt_pos.2 ht
    change Tendsto (fun t => r t / t) (𝓝[≠] 0) atTop
    apply ((tendsto_inv_nhdsGT_zero.comp hs).comp tendsto_abs_nhdsNE_zero).congr'
    have hdiv {t : ℝ} (ht : 0 < t) : (√t)⁻¹ = √t / t := by
      have hp := Real.sqrt_pos.mpr ht
      field_simp
      exact (Real.sq_sqrt ht.le).symm
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply]
    rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h | h
    · rw [abs_of_neg h, hl h.le, hdiv (neg_pos.mpr h), div_neg, neg_div]
    · rw [abs_of_pos h, hr h.le, hdiv h]
  · intro h
    have he : (fun t => deriv r t * t / r t) =ᶠ[𝓝[>] 0] fun _ => 1 / 2 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      have heq : r =ᶠ[𝓝 t] Real.sqrt := by
        filter_upwards [lt_mem_nhds ht'] with u hu using hr (le_of_lt hu)
      have hp := Real.sqrt_pos.mpr ht'
      rw [heq.deriv_eq, hr ht'.le, (Real.hasDerivAt_sqrt ht'.ne').deriv]
      field_simp
      exact (Real.sq_sqrt ht'.le).symm
    have := tendsto_nhds_unique (h.congr' he) tendsto_const_nhds
    norm_num at this

/-- Let $f$ be a strictly increasing real transducer, $x$ the pedestal, $D_f(d)=f(x+d)-f(x)$,
$G$ the CDF of noise with even probability density $ρ$, and $P(d)$ the probability that
$D_f(d)$ plus the noise is positive. Then $P$ is nondecreasing, $P(0)=1/2$, and
$P(d)=G(D_f(d))$. At a positive threshold $θ$ with $P(θ)=p$, the inverse value used here
is the particular preimage $q=D_f(θ)$ of $p$, even if $G$ has a plateau. The performance
range $1/2<p<1$ specifies the task but is not needed for the identities.

For $d≥0$, $P(d)=G(q D_f(d)/D_f(θ))$. This expression is unchanged when $f$ is multiplied
by a positive gain, or when $G(z)$ becomes $G(z/k)$ and $q$ becomes $kq$ for $k>0$.
At $x=f(0)=0$ the ratio is $f(d)/f(θ)$. With $q$ fixed and $t$ tending to zero from above,
if $f'(x)>0$ exists, $D_f(st)/D_f(t)$ tends to $s$ for each $s≥0$ and the normalized
probability tends to $G(qs)$. If the derivative exists nearby and is continuous at $x$,
the Weibull transducer factor $f'(x+t)t/D_f(t)$ tends to one. At zero pedestal this last
limit fails for two strictly increasing transducers: the cube, with derivative zero, and
the odd extension of the square root, with infinite slope. The restrictions to nonnegative
increments and ratios describe the discrimination task, not a restriction of the algebra.

Source: [K. A. May and J. A. Solomon, *Four theorems on the psychometric function*
(Eqs. (3)–(6), (11), (14), (17) and
Theorems 1–3) (not read; unverified)][maySolomon2013psychometric].
-/
public theorem threshold_normalization (ρ : ℝ → ℝ≥0∞) (hm : Measurable ρ) (he : Function.Even ρ)
    [IsProbabilityMeasure (volume.withDensity ρ)] (f : ℝ → ℝ) (hf : StrictMono f) (x : ℝ) :
    let μ := volume.withDensity ρ
    let G : ℝ → ℝ := cdf μ
    let D := fun (u : ℝ → ℝ) (d : ℝ) => u (x + d) - u x
    let P := fun d => μ.real {w | 0 < D f d + w}
    let N := fun (H u : ℝ → ℝ) (q t d : ℝ) => H (q * (D u d / D u t))
    (∀ d, P d = G (D f d)) ∧ P 0 = 1 / 2 ∧ Monotone P ∧
    (∀ θ p : ℝ, 0 < θ → p ∈ Ioo (1 / 2) 1 → P θ = p →
      let q := D f θ
      G q = p ∧
      (∀ d : ℝ, 0 ≤ d → P d = N G f q θ d ∧
        (∀ k : ℝ, 0 < k → N G (fun y => k * f y) q θ d = N G f q θ d ∧
          G (k * q / k) = p ∧ N (fun z => G (z / k)) f (k * q) θ d = N G f q θ d) ∧
        (x = 0 → f 0 = 0 → P d = G (q * (f d / f θ)))) ∧
      (∀ a : ℝ, HasDerivAt f a x → 0 < a →
        (∀ s : ℝ, 0 ≤ s → Tendsto (fun t => D f (s * t) / D f t) (𝓝[>] 0) (𝓝 s) ∧
          Tendsto (fun t => N G f q t (s * t)) (𝓝[>] 0) (𝓝 (G (q * s)))) ∧
        (∀ g : ℝ → ℝ, (∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) → ContinuousAt g x →
          Tendsto (fun t => g (x + t) * t / D f t) (𝓝[>] 0) (𝓝 1)))) ∧
    (StrictMono (fun t : ℝ => t ^ 3) ∧ HasDerivAt (fun t : ℝ => t ^ 3) 0 0 ∧
      ¬ Tendsto (fun t : ℝ => deriv (fun u => u ^ 3) t * t / t ^ 3) (𝓝[>] 0) (𝓝 1)) ∧
    (let r := fun t : ℝ => √t - √(-t)
     StrictMono r ∧ r 0 = 0 ∧ Tendsto (fun t => r t / t) (𝓝[≠] 0) atTop ∧
       ¬ Tendsto (fun t => deriv r t * t / r t) (𝓝[>] 0) (𝓝 1)) := by
  intro μ G D P N
  have hP (d : ℝ) : P d = G (D f d) := correct_probability hm he _
  refine ⟨hP, ?_, ?_, ?_, power_examples⟩
  · have h := correct_probability hm he 0
    have hs : {w : ℝ | 0 < 0 + w} = (Iic (0 : ℝ))ᶜ := by ext; simp
    rw [hs, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real] at h
    rw [hP, show D f 0 = 0 by simp [D]]
    change cdf (volume.withDensity ρ) 0 = 1 / 2
    linarith
  · intro a b hab
    rw [hP, hP]
    exact (cdf μ).mono (sub_le_sub (hf.monotone (by gcongr : x + a ≤ x + b)) le_rfl)
  · intro θ p hθ _hp hθp q
    have hq : G q = p := (hP θ).symm.trans hθp
    have hpos : 0 < D f θ := sub_pos.mpr (hf (lt_add_of_pos_right x hθ))
    refine ⟨hq, ?_, ?_⟩
    · intro d _hd
      have hn : P d = N G f q θ d := by
        rw [hP]
        exact congrArg G (mul_div_cancel₀ (D f d) hpos.ne').symm
      refine ⟨hn, ?_, ?_⟩
      · intro k hk
        refine ⟨?_, by rwa [mul_div_cancel_left₀ _ hk.ne'], ?_⟩
        · simp only [N, D, ← mul_sub, mul_div_mul_left _ _ hk.ne']
        · simp only [N, mul_assoc, mul_div_cancel_left₀ _ hk.ne']
      · intro hx hf0
        rw [hn]
        simp only [N, D, hx, hf0, zero_add, sub_zero]
    · intro a hd ha
      obtain ⟨hr, hb⟩ := fine_threshold hd ha
      refine ⟨?_, hb⟩
      intro s _hs
      have hc : Continuous G := CDIS.continuous_cdf_of_measure_singleton (μ := μ)
        (fun _ => measure_singleton _)
      exact ⟨hr s, (hc.tendsto (q * s)).comp ((hr s).const_mul q)⟩

-- `(a ^ q - 1) / q` is the difference quotient at `0` of `q ↦ a ^ q`, whose derivative there is
-- `log a`.
private theorem tendsto_rpow_sub_one_div {a : ℝ} (ha : 0 < a) :
    Tendsto (fun q : ℝ => (a ^ q - 1) / q) (𝓝[≠] 0) (𝓝 (Real.log a)) := by
  have h := (Real.hasStrictDerivAt_const_rpow ha 0).hasDerivAt.tendsto_slope_zero
  simp only [zero_add, Real.rpow_zero, one_mul, smul_eq_mul] at h
  exact h.congr fun q => (div_eq_inv_mul _ _).symm

-- Dividing by `x ^ q` and by `q` turns the power-transducer ratio into a ratio of difference
-- quotients.
private theorem power_ratio_eq {x d θ q : ℝ} (hx : 0 < x) (hd : 0 ≤ d) (hθ : 0 ≤ θ) (hq : q ≠ 0) :
    ((x + d) ^ q - x ^ q) / ((x + θ) ^ q - x ^ q) =
      (((1 + d / x) ^ q - 1) / q) / (((1 + θ / x) ^ q - 1) / q) := by
  have hsplit {e : ℝ} (he : 0 ≤ e) : (x + e) ^ q = x ^ q * (1 + e / x) ^ q := by
    rw [← Real.mul_rpow hx.le (by positivity)]
    congr 1
    field_simp
  rw [hsplit hd, hsplit hθ, ← mul_sub_one, ← mul_sub_one,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hx q).ne', div_div_div_cancel_right₀ hq]

/-- **Power-function transducers approach the logarithmic transducer.** Let $\rho$ be a
measurable even probability density on $\mathbb R$, the density of the internal noise, and let
$G$ be its CDF. Let $x > 0$ be the pedestal, $\Delta x_\theta > 0$ the threshold and
$p_\theta \in (1/2, 1)$ the performance level, and let $z$ be a point with $G(z) = p_\theta$, in
place of $G^{-1}(p_\theta)$. For a transducer $f$, the threshold-normalized psychometric function
and the transducer factor of the best-fitting Weibull slope are

$$
P_f(\Delta x) = G\Big(z\,\frac{f(x + \Delta x) - f(x)}{f(x + \Delta x_\theta) - f(x)}\Big),
\qquad
\beta_f = \frac{f'(x + \Delta x_\theta)\,\Delta x_\theta}{f(x + \Delta x_\theta) - f(x)},
$$

and $W = \Delta x_\theta / x$ is the Weber fraction. Let $P_q$ and $\beta_q$ be these for the
power transducer $f(y) = y^q$, $q > 0$, and $P_{\log}$ and $\beta_{\log}$ those for $f = \log$.

1. For every $a > 0$, $(a^q - 1)/q \to \log a$ as $q \to 0$.
2. For every $\Delta x \ge 0$, $P_q(\Delta x) \to P_{\log}(\Delta x)$ as $q \to 0$, and
   $P_{\log}(\Delta x) = G\big(z \log(1 + \Delta x/x) / \log(1 + \Delta x_\theta/x)\big)$.
3. For every $q > 0$, $\beta_q = W(1 + W)^{q - 1} / \big(((1 + W)^q - 1)/q\big)$; as $q \to 0$,
   $\beta_q \to W / \big((1 + W)\log(1 + W)\big)$, and this limit is $\beta_{\log}$.

The limits in items 2 and 3 are taken over $q > 0$, where $P_q$ and $\beta_q$ are defined.

The hypotheses that $\rho$ is measurable and even, that $p_\theta \in (1/2, 1)$ and that
$G(z) = p_\theta$ are the page's; the proof does not use them, as the limits hold for every noise
law with a density and every real $z$.

Source: as stated on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`part-02/transducer-noise-models-of-the-psychometric-function/`
`power-function-transducers-approach-the-logarithmic-transducer.md`, which credits
[K. A. May and J. A. Solomon, *Four theorems on the psychometric function* (Lemma 1, Theorems
4A–4B and Eqs. (69)–(71), (86)–(92))][maySolomon2013psychometric] (not read; unverified). -/
public theorem tendsto_log_transducer (ρ : ℝ → ℝ≥0∞) (_hm : Measurable ρ)
    (_he : Function.Even ρ) [IsProbabilityMeasure (volume.withDensity ρ)] (x θ p z : ℝ)
    (hx : 0 < x) (hθ : 0 < θ) (_hp : p ∈ Ioo (1 / 2) 1)
    (_hz : cdf (volume.withDensity ρ) z = p) :
    let G : ℝ → ℝ := cdf (volume.withDensity ρ)
    let P := fun (f : ℝ → ℝ) (d : ℝ) => G (z * ((f (x + d) - f x) / (f (x + θ) - f x)))
    let β := fun f : ℝ → ℝ => deriv f (x + θ) * θ / (f (x + θ) - f x)
    let W := θ / x
    (∀ a : ℝ, 0 < a → Tendsto (fun q : ℝ => (a ^ q - 1) / q) (𝓝[≠] 0) (𝓝 (Real.log a))) ∧
    (∀ d : ℝ, 0 ≤ d →
      Tendsto (fun q : ℝ => P (fun y => y ^ q) d) (𝓝[>] 0) (𝓝 (P Real.log d)) ∧
        P Real.log d = G (z * (Real.log (1 + d / x) / Real.log (1 + θ / x)))) ∧
    (∀ q : ℝ, 0 < q →
      β (fun y => y ^ q) = W * (1 + W) ^ (q - 1) / (((1 + W) ^ q - 1) / q)) ∧
    Tendsto (fun q : ℝ => β (fun y => y ^ q)) (𝓝[>] 0)
      (𝓝 (W / ((1 + W) * Real.log (1 + W)))) ∧
    β Real.log = W / ((1 + W) * Real.log (1 + W)) := by
  intro G P β W
  have hG : Continuous G := CDIS.continuous_cdf_of_measure_singleton (fun _ => measure_singleton _)
  have hW : 0 < W := div_pos hθ hx
  have hlogW : 0 < Real.log (1 + W) := Real.log_pos (by linarith)
  have hpos : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun q (hq : 0 < q) => hq.ne'
  -- `log (x + e) - log x = log (1 + e / x)`
  have hlog {e : ℝ} (he : 0 ≤ e) : Real.log (x + e) - Real.log x = Real.log (1 + e / x) := by
    rw [← Real.log_div (by positivity) hx.ne']
    congr 1
    field_simp
  -- the power-transducer factor for `q > 0`
  have hβ (q : ℝ) (hq : 0 < q) :
      β (fun y => y ^ q) = W * (1 + W) ^ (q - 1) / (((1 + W) ^ q - 1) / q) := by
    have hxθ : x + θ = x * (1 + W) := by
      simp only [W]
      field_simp
    have hxq : x ^ q = x ^ (q - 1) * x := by
      rw [Real.rpow_sub_one hx.ne']
      field_simp
    have hWq : (1 + W) ^ q = (1 + W) ^ (q - 1) * (1 + W) := by
      rw [Real.rpow_sub_one (by positivity)]
      field_simp
    have hu : 0 < x ^ (q - 1) := Real.rpow_pos_of_pos hx _
    have hv : 0 < (1 + W) ^ (q - 1) := Real.rpow_pos_of_pos (by positivity) _
    have hA : 0 < (1 + W) ^ (q - 1) * (1 + W) - 1 := by
      rw [← hWq, sub_pos]
      exact Real.one_lt_rpow (by linarith) hq
    have hθW : θ = W * x := by
      simp only [W]
      field_simp
    simp only [β]
    rw [Real.deriv_rpow_const, hxθ, Real.mul_rpow hx.le (by positivity),
      Real.mul_rpow hx.le (by positivity), hxq, hWq, hθW]
    field_simp
  refine ⟨fun a ha => tendsto_rpow_sub_one_div ha, fun d hd => ⟨?_, ?_⟩, hβ, ?_, ?_⟩
  · -- the transducer ratio tends to the ratio of logarithms
    have hlogθ : 0 < Real.log (1 + θ / x) := hlogW
    have h1 := (tendsto_rpow_sub_one_div (a := 1 + d / x) (by positivity)).mono_left hpos
    have h2 := (tendsto_rpow_sub_one_div (a := 1 + θ / x) (by positivity)).mono_left hpos
    have hratio := (h1.div h2 hlogθ.ne').congr' (by
      filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      exact (power_ratio_eq hx hd hθ.le hq.ne').symm)
    have hP : P Real.log d = G (z * (Real.log (1 + d / x) / Real.log (1 + θ / x))) := by
      simp only [P, hlog hd, hlog hθ.le]
    rw [hP]
    exact (hG.tendsto _).comp (hratio.const_mul z)
  · simp only [P, hlog hd, hlog hθ.le]
  · -- the power-transducer factor tends to the logarithmic one
    have hnum : Tendsto (fun q : ℝ => W * (1 + W) ^ (q - 1)) (𝓝[>] 0)
        (𝓝 (W * (1 + W) ^ ((0 : ℝ) - 1))) := by
      have hc : Continuous fun q : ℝ => W * (1 + W) ^ (q - 1) :=
        continuous_const.mul ((Real.continuous_const_rpow (by positivity)).comp
          (continuous_id.sub continuous_const))
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hden := (tendsto_rpow_sub_one_div (a := 1 + W) (by positivity)).mono_left hpos
    have hlim := (hnum.div hden hlogW.ne').congr' (by
      filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      exact (hβ q hq).symm)
    rw [zero_sub, Real.rpow_neg_one] at hlim
    convert hlim using 2
    field_simp
  · -- the logarithmic transducer factor
    simp only [β]
    rw [Real.deriv_log, hlog hθ.le]
    simp only [W]
    field_simp

end Domains.Biology.Neuroscience.Psychometric
