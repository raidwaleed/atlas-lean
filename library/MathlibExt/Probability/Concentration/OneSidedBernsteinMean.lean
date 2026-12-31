/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.BennettInequality
public import MathlibExt.Probability.FiniteProbability

/-!
# A one-sided Bernstein bound for the sample mean

How far can the mean of a variable with values in $[0, 1]$ lie above the mean of $n$ independent
copies, at a width given by the true variance? Let $Y$ be a random variable with values in
$[0, 1]$, mean $\mu$ and variance $\sigma^2$, and let $Z_1, \dots, Z_n$, $n \ge 1$, be independent
random variables, each with the law of $Y$, and $\bar Z = \frac1n \sum_i Z_i$. For every $u \ge 0$
(`measureReal_integral_sub_sampleMean_gt_le`)

$$
\Pr\Big[\mu - \bar Z > \sqrt{\frac{2 \sigma^2 u}{n}} + \frac{u}{3n}\Big] \le e^{-u}.
$$

The exponential moments of $\mu - \bar Z$ are the products of those of $(\mu - Z_i)/n$, which
`integral_exp_le_of_le` bounds; Bennett's inequality (`measureReal_ge_le_bennett`) then bounds the
probability that $\mu - \bar Z \ge \varepsilon$ by $\exp(-n\sigma^2 h(\varepsilon/\sigma^2))$, with
$h(u) = (1 + u)\log(1 + u) - u$. At $\varepsilon = \sqrt{2\sigma^2 u/n} + u/(3n)$ the inversion
$h(\sqrt{2y} + y/3) \ge y$ gives $e^{-u}$. When $\sigma = 0$, $\bar Z = \mu$ almost surely.

## References

* G. Bennett, *Probability inequalities for the sum of independent random variables*, Journal of
  the American Statistical Association 57 (1962).
* A. Maurer and M. Pontil, *Empirical Bernstein bounds and sample variance penalization*,
  Conference on Learning Theory (2009).
-/

public section

open MeasureTheory Real Finset MathlibExt.Probability.FiniteProbability InformationTheory

namespace ProbabilityTheory

/-! ### Inverting Bennett's rate -/

-- Bennett's rate at `1 + 3w + 3w²/2` is at least `9w²/2`.
private theorem sq_le_klFun {w : ℝ} (hw : 0 ≤ w) :
    9 / 2 * w ^ 2 ≤ klFun (1 + (3 * w + 3 / 2 * w ^ 2)) := by
  let q : ℝ → ℝ := fun x ↦ 1 + (3 * x + 3 / 2 * x ^ 2)
  have hq : ∀ x : ℝ, 0 ≤ x → 0 < q x := fun x hx ↦ by positivity
  let F : ℝ → ℝ := fun x ↦ klFun (q x) - 9 / 2 * x ^ 2
  let G : ℝ → ℝ := fun x ↦ (3 + 3 * x) * log (q x) - 9 * x
  let H : ℝ → ℝ := fun x ↦ 3 * log (q x) + (3 + 3 * x) ^ 2 / q x - 9
  have derq : ∀ x : ℝ, HasDerivAt q (3 + 3 * x) x := fun x ↦ by
    have h := (((hasDerivAt_id' x).const_mul 3).add
      ((hasDerivAt_pow 2 x).const_mul (3 / 2))).const_add 1
    exact h.congr_deriv (by push_cast; ring)
  have derF : ∀ x : ℝ, 0 ≤ x → HasDerivAt F (G x) x := fun x hx ↦ by
    have hk := (hasDerivAt_klFun (hq x hx).ne').comp x (derq x)
    have h := hk.sub ((hasDerivAt_pow 2 x).const_mul (9 / 2))
    exact h.congr_deriv (by simp only [G]; push_cast; ring)
  have derG : ∀ x : ℝ, 0 ≤ x → HasDerivAt G (H x) x := fun x hx ↦ by
    have hl := (derq x).log (hq x hx).ne'
    have h := ((((hasDerivAt_id' x).const_mul 3).const_add 3).mul hl).sub
      ((hasDerivAt_id' x).const_mul 9)
    exact h.congr_deriv (by simp only [H]; ring)
  have Hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ H x := fun x hx ↦ by
    have hl := one_sub_inv_le_log_of_pos (hq x hx)
    have hqx := (hq x hx).ne'
    have hsplit : (3 + 3 * x) ^ 2 / q x = 6 + 3 * (q x)⁻¹ := by
      field_simp
      simp only [q]
      ring
    simp only [H, hsplit]
    linarith
  have hGm : MonotoneOn G (Set.Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x hx ↦ (derG x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (derG x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ Hnn x (interior_subset hx))
  have hG : ∀ x : ℝ, 0 ≤ x → 0 ≤ G x := fun x hx ↦
    (show 0 ≤ G 0 by simp [G, q]).trans (hGm (Set.mem_Ici.2 le_rfl) hx hx)
  have hFm : MonotoneOn F (Set.Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x hx ↦ (derF x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (derF x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hG x (interior_subset hx))
  have hF := (show 0 ≤ F 0 by simp [F, q, klFun_one]).trans (hFm (Set.mem_Ici.2 le_rfl) hw hw)
  simp only [F, q] at hF
  linarith

-- Bennett's rate at `1 + √(2y) + y/3` is at least `y`.
private theorem le_klFun {y : ℝ} (hy : 0 ≤ y) : y ≤ klFun (1 + (√(2 * y) + y / 3)) := by
  have h := sq_le_klFun (w := √(2 * y) / 3) (by positivity)
  have hs : √(2 * y) ^ 2 = 2 * y := sq_sqrt (by positivity)
  have h1 : 9 / 2 * (√(2 * y) / 3) ^ 2 = y := by rw [div_pow, hs]; ring
  have h2 : 3 * (√(2 * y) / 3) + 3 / 2 * (√(2 * y) / 3) ^ 2 = √(2 * y) + y / 3 := by
    rw [div_pow, hs]
    ring
  rwa [h1, h2] at h

/-! ### The empirical mean under the product law -/

-- The mean of a law carried by `[0, 1]` lies in `[0, 1]`.
private theorem integral_id_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) : ∫ y, y ∂μ ∈ Set.Icc (0 : ℝ) 1 := by
  have hint : Integrable (fun y : ℝ ↦ y) μ :=
    Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable hae
  refine ⟨integral_nonneg_of_ae (hae.mono fun y hy ↦ hy.1), ?_⟩
  calc ∫ y, y ∂μ ≤ ∫ _y, (1 : ℝ) ∂μ := integral_mono_ae hint (integrable_const 1)
        (hae.mono fun y hy ↦ hy.2)
    _ = 1 := by simp

-- The exponential moments of the mean minus the empirical mean.
private theorem integral_exp_mean_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {v : ℝ}
    (hv : ∫ y, (y - ∫ z, z ∂μ) ^ 2 ∂μ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, exp (t * (∫ z, z ∂μ - sampleMean x)) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      exp (v / n / (1 / n) ^ 2 * (exp (t * (1 / n)) - 1 - t * (1 / n))) := by
  set m := ∫ z, z ∂μ with hm
  have hm01 := integral_id_mem_Icc hae
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hX : MemLp (fun y : ℝ ↦ m - y) 2 μ := by
    refine MemLp.of_bound (by fun_prop : Continuous fun y : ℝ ↦ m - y).aestronglyMeasurable 1 ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hy.1, hy.2, hm01.1, hm01.2]
  have hcap : ∀ᵐ y ∂μ, m - y ≤ 1 := hae.mono fun y hy ↦ by linarith [hy.1, hm01.2]
  have hint0 : Integrable (fun y : ℝ ↦ y) μ :=
    Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable hae
  have hmean : μ[fun y ↦ m - y] ≤ 0 := by
    change ∫ y, m - y ∂μ ≤ 0
    rw [integral_sub (integrable_const m) hint0, integral_const, probReal_univ, one_smul]
    exact (sub_self m).le
  have hvar : μ[fun y ↦ (m - y) ^ 2] ≤ v := by
    calc μ[fun y ↦ (m - y) ^ 2] = ∫ y, (y - m) ^ 2 ∂μ :=
          integral_congr_ae (f := fun y ↦ (m - y) ^ 2) (g := fun y ↦ (y - m) ^ 2)
            (ae_of_all _ fun y ↦ by ring)
      _ ≤ v := hv
  have hone := integral_exp_le_of_le hX one_pos (div_nonneg ht (Nat.cast_nonneg n)) hcap hmean
    hvar
  calc ∫ x, exp (t * (m - sampleMean x)) ∂(Measure.pi fun _ : Fin n ↦ μ)
      = ∫ x, ∏ j, exp (t / n * (m - x j)) ∂(Measure.pi fun _ : Fin n ↦ μ) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only
        rw [← exp_sum]
        congr 1
        rw [sampleMean_eq_sum_div, Fintype.card_fin, ← mul_sum, sum_sub_distrib, sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ = ∏ _j : Fin n, ∫ y, exp (t / n * (m - y)) ∂μ :=
        integral_fintype_prod_eq_prod (fun _ y ↦ exp (t / n * (m - y)))
    _ ≤ ∏ _j : Fin n, exp (v / 1 ^ 2 * (exp (t / n * 1) - 1 - t / n * 1)) :=
        prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (exp_pos _).le) fun _ _ ↦ hone
    _ = exp (v / n / (1 / n) ^ 2 * (exp (t * (1 / n)) - 1 - t * (1 / n))) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul]
        congr 1
        field_simp

-- Bennett's inequality for the empirical mean, at the deviation `√(2vL/n) + L/(3n)`.
private theorem measureReal_mean_sub_ge_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {v : ℝ} (hv0 : 0 < v)
    (hv : ∫ y, (y - ∫ z, z ∂μ) ^ 2 ∂μ ≤ v) {L : ℝ} (hL : 0 ≤ L) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x | √(2 * v * L / n) + L / (3 * n) ≤ ∫ z, z ∂μ - sampleMean x} ≤ exp (-L) := by
  set m := ∫ z, z ∂μ with hm
  have hm01 := integral_id_mem_Icc hae
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set P := Measure.pi fun _ : Fin n ↦ μ with hP
  have haeP : ∀ᵐ x ∂P, ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun j ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) j).ae hae
  have hcap : ∀ᵐ x ∂P, m - sampleMean x ≤ 1 := by
    filter_upwards [haeP] with x hx
    have : 0 ≤ sampleMean x := by
      rw [sampleMean_eq_sum_div]
      exact div_nonneg (sum_nonneg fun j _ ↦ (hx j).1) (Nat.cast_nonneg _)
    linarith [hm01.2]
  have hmeas : AEMeasurable (fun x : Fin n → ℝ ↦ m - sampleMean x) P := by
    simp only [sampleMean_eq_sum_div]
    fun_prop
  set y := L / (n * v) with hy
  have hy0 : 0 ≤ y := by positivity
  set ε := √(2 * v * L / n) + L / (3 * n) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hsq : √(2 * v * L / n) = v * √(2 * y) := by
    rw [show v * √(2 * y) = √(v ^ 2 * (2 * y)) by rw [sqrt_mul (sq_nonneg v), sqrt_sq hv0.le]]
    congr 1
    rw [hy]
    field_simp
  have hratio : 1 / n * ε / (v / n) = √(2 * y) + y / 3 := by
    rw [hε, hsq, hy]
    field_simp
  have hB := (measureReal_ge_le_bennett hmeas (b := 1 / n) (v := v / n) (by positivity)
    (by positivity) hcap (fun t ht ↦ integral_exp_mean_sub_le hae hn hv ht) hε0).1
  refine hB.trans (exp_le_exp.2 ?_)
  have hk := le_klFun hy0
  rw [klFun_apply] at hk
  rw [hratio]
  have hc : v / n / (1 / n) ^ 2 = n * v := by field_simp
  rw [hc]
  have h1 : L = n * v * y := by rw [hy]; field_simp
  have h2 : n * v * y ≤ n * v * ((1 + (√(2 * y) + y / 3)) * log (1 + (√(2 * y) + y / 3)) +
      1 - (1 + (√(2 * y) + y / 3))) := mul_le_mul_of_nonneg_left hk (by positivity)
  nlinarith

-- With zero variance, the deviation of the empirical mean exceeds no positive level.
private theorem measureReal_mean_sub_gt_le_pi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x | √(2 * (∫ y, (y - ∫ z, z ∂μ) ^ 2 ∂μ) * u / n) + u / (3 * n) <
          ∫ z, z ∂μ - sampleMean x} ≤ exp (-u) := by
  set m := ∫ z, z ∂μ with hm
  set θ := ∫ y, (y - m) ^ 2 ∂μ with hθ
  have hθ0 : 0 ≤ θ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hθ0.eq_or_lt with hzero | hpos
  · -- The law is the point mass at its mean, so the empirical mean is the mean.
    have hint : Integrable (fun y : ℝ ↦ (y - m) ^ 2) μ := by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      have hm01 := integral_id_mem_Icc hae
      filter_upwards [hae] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith [hy.1, hy.2, hm01.1, hm01.2]
    have hconst : ∀ᵐ y ∂μ, y = m := by
      have h0 := (integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg (y - m)) hint).1 hzero.symm
      filter_upwards [h0] with y hy
      have : (y - m) ^ 2 = 0 := hy
      linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]
    have hall : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), ∀ j, x j = m :=
      ae_all_iff.2 fun j ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) j).ae hconst
    have hnull : (Measure.pi fun _ : Fin n ↦ μ)
        {x | √(2 * θ * u / n) + u / (3 * n) < m - sampleMean x} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hall] with x hx
      have hmean : sampleMean x = m := by
        rw [sampleMean_eq_sum_div, Fintype.card_fin, Finset.sum_congr rfl fun j _ ↦ hx j,
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      simp only [hmean, sub_self, not_lt]
      positivity
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (exp_pos _).le
  · refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_mean_sub_ge_le hae hn hpos le_rfl hu)
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le

/-! ### The bound for random variables -/

/-- **One-sided Bernstein bound for the sample mean: for random variables $Z_1, \dots, Z_n$,
$n \ge 1$, independent under a probability measure, each with the law of a random variable $Y$
under a probability measure with $Y \in [0, 1]$ almost surely, and $u \ge 0$, the empirical mean
$\bar Z$ satisfies
$\Pr[\mu - \bar Z > \sqrt{2\sigma^2 u/n} + u/(3n)] \le e^{-u}$, where $\mu$ and $\sigma^2$ are the
mean and the variance of $Y$.** The variable $Y$ may live on another probability space, and may
be $Z_1$.

Source: in substance, A. Maurer and M. Pontil, *Empirical Bernstein bounds and sample variance
penalization*, Conference on Learning Theory (2009), from Bennett's inequality (G. Bennett,
*Probability inequalities for the sum of independent random variables*, Journal of the American
Statistical Association 57 (1962)). Derived here: the case of zero variance. -/
theorem measureReal_integral_sub_sampleMean_gt_le {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → ℝ} {Y : Ω' → ℝ}
    (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) Y P P')
    (hY : ∀ᵐ ω ∂P', Y ω ∈ Set.Icc 0 1) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | √(2 * variance Y P' * u / n) + u / (3 * n) <
      P'[Y] - sampleMean (fun i ↦ Z i ω)} ≤ exp (-u) := by
  have hYm : AEMeasurable Y P' := (hid ⟨0, hn⟩).aemeasurable_snd
  have hZm : ∀ i, AEMeasurable (Z i) P := fun i ↦ (hid i).aemeasurable_fst
  set ν := P'.map Y with hν
  have hae : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1 := (ae_map_iff hYm measurableSet_Icc).2 hY
  have hmap : P.map (fun ω i ↦ Z i ω) = Measure.pi fun _ : Fin n ↦ ν := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hZm).1 hind]
    congr 1
    funext i
    exact (hid i).map_eq
  have hmean : ∫ y, y ∂ν = P'[Y] := integral_map hYm aestronglyMeasurable_id
  have hvar : ∫ y, (y - ∫ z, z ∂ν) ^ 2 ∂ν = variance Y P' := by
    rw [← variance_id_map hYm, variance_eq_integral measurable_id.aemeasurable]
    rfl
  have hS : MeasurableSet {x : Fin n → ℝ | √(2 * variance Y P' * u / n) + u / (3 * n) <
      P'[Y] - sampleMean x} := by
    refine measurableSet_lt measurable_const ?_
    simp only [sampleMean_eq_sum_div]
    fun_prop
  have h := measureReal_mean_sub_gt_le_pi hae hn hu
  rw [hvar, hmean, ← hmap, measureReal_def, Measure.map_apply_of_aemeasurable
    (AEMeasurable.of_eval hZm) hS] at h
  exact h

end ProbabilityTheory
