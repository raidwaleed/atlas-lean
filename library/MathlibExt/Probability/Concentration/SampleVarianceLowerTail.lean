/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.UStatisticHoeffding
public import MathlibExt.Probability.FiniteProbability
import MathlibExt.Analysis.ODE.TimeStepping.ThetaRule

/-!
# Lower tail of the sample standard deviation

Let $\mu$ be a probability law on $[0, 1]$ with variance $\sigma^2$, and let $x_1, \dots, x_n$,
$n \ge 2$, be independent draws from $\mu$ with unbiased sample variance
$V_n = \frac{1}{n - 1} \sum_i (x_i - \bar x)^2$. For every $L \ge 0$
(`measureReal_sqrt_variance_gt_le`)

$$
\Pr\Big[\sigma > \sqrt{V_n} + \sqrt{\tfrac{2L}{n - 1}}\Big] \le e^{-L}.
$$

The same bound holds for random variables $Z_1, \dots, Z_n$, independent and each with the law of
a random variable $Y$ with values in $[0, 1]$ and variance $\sigma^2$
(`measureReal_sqrt_variance_gt_le_of_iIndepFun`). With $L = \log(2/\delta)$ and the divide-by-$n$
variance $\hat V_n = \frac{n - 1}{n} V_n$, for $0 < \delta \le 1$, with probability at least
$1 - \delta/2$ (`one_sub_half_le_measureReal_sqrt_variance_le`)

$$
\sigma \le \sqrt{\frac{n \hat V_n}{n - 1}} + \sqrt{\frac{2 \log(2/\delta)}{n - 1}}.
$$

The sample variance is the U-statistic of the kernel $(y_0 - y_1)^2/2$, so its negative
exponential moments are at most those of the mean of $k = \lfloor n/2 \rfloor$ independent copies
of the kernel (`integral_exp_mul_uStatistic_sub_le`). Each copy lies in $[0, 1/2]$, so its second
moment is at most $\sigma^2/2$, and its negative exponential moments are controlled by
$e^{-p} \le 1 - p + p^2/2$ for $p \ge 0$ (`exp_neg_le_quadratic`); Chernoff's bound gives
$\Pr[\sigma^2 - V_n \ge t] \le e^{-k t^2/\sigma^2}$, and $\sigma^2 - V_n \ge r\sigma$ when
$\sigma - \sqrt{V_n} \ge r \ge 0$.

## References

* A. Maurer and M. Pontil, *Empirical Bernstein bounds and sample variance penalization*,
  Conference on Learning Theory (2009).
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963).
-/

public section

open MeasureTheory Real Finset MathlibExt.Probability.FiniteProbability

namespace ProbabilityTheory

/-! ### The sample variance as a U-statistic -/

-- The kernel of the sample variance.
private noncomputable def halfSq (y : Fin 2 → ℝ) : ℝ := (y 0 - y 1) ^ 2 / 2

-- Injective maps from `Fin 2` are the pairs of distinct indices.
private def embeddingFinTwoEquiv (n : ℕ) :
    (Fin 2 ↪ Fin n) ≃ {p : Fin n × Fin n // p.1 ≠ p.2} where
  toFun f := ⟨(f 0, f 1), fun h ↦ absurd (f.injective h) (by decide)⟩
  invFun p := ⟨![p.1.1, p.1.2], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab p.2
    · exact absurd hab.symm p.2
    · rfl⟩
  left_inv f := by
    ext a
    fin_cases a <;> rfl
  right_inv p := rfl

-- The sample variance is the U-statistic of the kernel `(y₀ - y₁)² / 2`.
private theorem uStatistic_halfSq {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    uStatistic halfSq x = sampleVarUnbiased x := by
  have hsum : ∑ f : Fin 2 ↪ Fin n, halfSq (x ∘ f) =
      ∑ a : Fin n, ∑ b : Fin n, (x a - x b) ^ 2 / 2 := by
    rw [← (embeddingFinTwoEquiv n).symm.sum_comp]
    simp only [halfSq, Function.comp_apply]
    change ∑ p : {p : Fin n × Fin n // p.1 ≠ p.2}, (x p.1.1 - x p.1.2) ^ 2 / 2 = _
    rw [← Finset.sum_subtype (univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
      (p := fun p : Fin n × Fin n ↦ p.1 ≠ p.2) (fun p ↦ by simp)
      (fun p : Fin n × Fin n ↦ (x p.1 - x p.2) ^ 2 / 2),
      Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdesc : (n.descFactorial 2 : ℝ) = n * (n - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  have hdouble : ∑ a : Fin n, ∑ b : Fin n, (x a - x b) ^ 2 / 2 =
      n * ∑ a : Fin n, (x a - sampleMean x) ^ 2 := by
    have hmean : ∑ a : Fin n, x a = n * sampleMean x := by
      rw [sampleMean_eq_sum_div, Fintype.card_fin]
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have h1 : ∀ a b : Fin n, (x a - x b) ^ 2 / 2 =
        ((x a - sampleMean x) ^ 2 + (x b - sampleMean x) ^ 2) / 2 -
          (x a - sampleMean x) * (x b - sampleMean x) := fun a b ↦ by ring
    have hcentred : ∑ a : Fin n, (x a - sampleMean x) = 0 := by
      rw [sum_sub_distrib, hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]
    simp only [h1, sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum, hcentred,
      mul_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]
    ring
  rw [uStatistic, hsum, hdouble, hdesc, sampleVarUnbiased_eq_sum_div, Fintype.card_fin]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-! ### The kernel under the law of two draws -/

-- A law that gives `[0, 1]` mass one is carried by `[0, 1]`.
private theorem ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 1) = 1) :
    ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff, ← Set.compl_def, prob_compl_eq_zero_iff measurableSet_Icc]
  exact hμ

-- The kernel has mean the variance.
private theorem integral_halfSq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1) = 1) :
    ∫ y, halfSq y ∂(Measure.pi fun _ : Fin 2 ↦ μ) = ∫ y, (y - ∫ z, z ∂μ) ^ 2 ∂μ := by
  set m := ∫ z, z ∂μ with hm
  have hae := ae_mem_Icc hμ
  have hint0 : Integrable (fun y : ℝ ↦ y) μ :=
    Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable hae
  have hint1 : Integrable (fun y : ℝ ↦ y - m) μ := hint0.sub (integrable_const m)
  have hc2 : Continuous fun y : ℝ ↦ (y - m) ^ 2 := by fun_prop
  have hint2 : Integrable (fun y : ℝ ↦ (y - m) ^ 2) μ := by
    refine Integrable.of_bound hc2.aestronglyMeasurable ((1 + |m|) ^ 2) ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [hy.1, le_abs_self m, abs_nonneg m])
      (by linarith [hy.2, neg_abs_le m])
  have hmean : ∫ y, (y - m) ∂μ = 0 := by
    rw [integral_sub hint0 (integrable_const m), integral_const, probReal_univ, one_smul,
      sub_self]
  have hpres := measurePreserving_finTwoArrow μ
  have hF : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) (μ.prod μ) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2).aestronglyMeasurable
  rw [show (fun y : Fin 2 → ℝ ↦ halfSq y) =
    fun y ↦ (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) (MeasurableEquiv.finTwoArrow y) from rfl,
    integral_comp_of_measurePreserving_aesm hpres hF]
  have hsplit : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) = fun p ↦
      ((p.1 - m) ^ 2 / 2 * 1 + 1 * ((p.2 - m) ^ 2 / 2)) - (p.1 - m) * (p.2 - m) := by
    funext p
    ring
  have hA : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) ^ 2 / 2 * 1) (μ.prod μ) :=
    (hint2.div_const 2).mul_prod (integrable_const (1 : ℝ))
  have hB : Integrable (fun p : ℝ × ℝ ↦ 1 * ((p.2 - m) ^ 2 / 2)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mul_prod (hint2.div_const 2)
  have hC : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) * (p.2 - m)) (μ.prod μ) :=
    hint1.mul_prod hint1
  have hAB : Integrable (fun p : ℝ × ℝ ↦ (p.1 - m) ^ 2 / 2 * 1 + 1 * ((p.2 - m) ^ 2 / 2))
      (μ.prod μ) := hA.add hB
  rw [hsplit, integral_sub hAB hC, integral_add hA hB,
    integral_prod_mul (fun x ↦ (x - m) ^ 2 / 2) (fun _ ↦ (1 : ℝ)),
    integral_prod_mul (fun _ ↦ (1 : ℝ)) (fun y ↦ (y - m) ^ 2 / 2),
    integral_prod_mul (fun x ↦ x - m) (fun y ↦ y - m), hmean, integral_const, probReal_univ,
    one_smul, integral_div]
  ring

-- The negative exponential moments of the kernel.
private theorem integral_exp_neg_halfSq_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1) = 1) {l : ℝ} (hl : 0 ≤ l) :
    ∫ z, exp (-l * (halfSq z - ∫ y, (y - ∫ w, w ∂μ) ^ 2 ∂μ)) ∂(Measure.pi fun _ : Fin 2 ↦ μ) ≤
      exp (l ^ 2 * (∫ y, (y - ∫ w, w ∂μ) ^ 2 ∂μ) / 4) := by
  set θ := ∫ y, (y - ∫ w, w ∂μ) ^ 2 ∂μ with hθ
  set Q := Measure.pi fun _ : Fin 2 ↦ μ with hQ
  have hae := ae_mem_Icc hμ
  have hae2 : ∀ᵐ z ∂Q, halfSq z ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).ae hae,
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 ↦ μ) 1).ae hae] with z h0 h1
    simp only [Function.eval] at h0 h1
    refine ⟨by unfold halfSq; positivity, ?_⟩
    unfold halfSq
    have : (z 0 - z 1) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
    linarith
  have hmeas : Measurable halfSq := by unfold halfSq; fun_prop
  have hint : Integrable halfSq Q := Integrable.of_mem_Icc 0 (1 / 2) hmeas.aemeasurable hae2
  have hmean : ∫ z, halfSq z ∂Q = θ := integral_halfSq hμ
  have hθ0 : 0 ≤ θ := hmean ▸ integral_nonneg fun z ↦ by unfold halfSq; positivity
  have hpt : ∀ᵐ z ∂Q, exp (-l * (halfSq z - θ)) ≤
      exp (l * θ) * (1 - l * halfSq z + l ^ 2 * halfSq z / 4) := by
    filter_upwards [hae2] with z hz
    have hy : 0 ≤ l * halfSq z := mul_nonneg hl hz.1
    have h1 := MathlibExt.Analysis.ODE.TimeStepping.ThetaRule.exp_neg_le_quadratic hy
    have h2 : (l * halfSq z) ^ 2 / 2 ≤ l ^ 2 * halfSq z / 4 := by
      have : halfSq z ^ 2 ≤ halfSq z / 2 := by nlinarith [hz.1, hz.2]
      nlinarith [sq_nonneg l]
    rw [show -l * (halfSq z - θ) = l * θ + -(l * halfSq z) by ring, exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have hi1 : Integrable (fun z ↦ 1 - l * halfSq z) Q := (integrable_const 1).sub (hint.const_mul l)
  have hi2 : Integrable (fun z ↦ l ^ 2 * halfSq z / 4) Q := (hint.const_mul (l ^ 2)).div_const 4
  have hi12 : Integrable (fun z ↦ 1 - l * halfSq z + l ^ 2 * halfSq z / 4) Q := hi1.add hi2
  have hintR : Integrable (fun z ↦ exp (l * θ) * (1 - l * halfSq z + l ^ 2 * halfSq z / 4)) Q :=
    hi12.const_mul _
  have hmL : Measurable fun z ↦ exp (-l * (halfSq z - θ)) := by fun_prop
  have hintL : Integrable (fun z ↦ exp (-l * (halfSq z - θ))) Q := by
    refine Integrable.of_bound hmL.aestronglyMeasurable (exp (l * θ)) ?_
    filter_upwards [hae2] with z hz
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.2 (by nlinarith [mul_nonneg hl hz.1])
  calc ∫ z, exp (-l * (halfSq z - θ)) ∂Q
      ≤ ∫ z, exp (l * θ) * (1 - l * halfSq z + l ^ 2 * halfSq z / 4) ∂Q :=
        integral_mono_ae hintL hintR hpt
    _ = exp (l * θ) * (1 - l * θ + l ^ 2 * θ / 4) := by
        rw [integral_const_mul, integral_add hi1 hi2, integral_sub (integrable_const 1)
          (hint.const_mul l), integral_div, integral_const_mul, integral_const_mul, hmean,
          integral_const, probReal_univ, one_smul]
    _ ≤ exp (l * θ) * exp (-(l * θ) + l ^ 2 * θ / 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        linarith [add_one_le_exp (-(l * θ) + l ^ 2 * θ / 4)]
    _ = exp (l ^ 2 * θ / 4) := by rw [← exp_add]; ring_nf

/-! ### The lower tail -/

-- The kernel is nonnegative.
private theorem halfSq_nonneg (y : Fin 2 → ℝ) : 0 ≤ halfSq y := by
  unfold halfSq
  positivity

-- The negative exponential moments of the unbiased sample variance.
private theorem integral_exp_neg_sampleVar_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1) = 1) {θ : ℝ} (hθ : ∫ y, (y - ∫ w, w ∂μ) ^ 2 ∂μ = θ) {n : ℕ}
    (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, exp (-s * (sampleVarUnbiased x - θ)) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      exp (s ^ 2 * θ / (4 * (n / 2 : ℕ))) := by
  have hk : (0 : ℝ) < (n / 2 : ℕ) := by exact_mod_cast Nat.div_pos hn (by norm_num)
  have hmeas : Measurable halfSq := by unfold halfSq; fun_prop
  have hblock := integral_exp_neg_halfSq_le hμ (div_nonneg hs hk.le)
  rw [hθ] at hblock
  calc ∫ x, exp (-s * (sampleVarUnbiased x - θ)) ∂(Measure.pi fun _ : Fin n ↦ μ)
      = ∫ x, exp (-s * (uStatistic halfSq x - θ)) ∂(Measure.pi fun _ : Fin n ↦ μ) := by
        simp only [uStatistic_halfSq hn]
    _ ≤ (∫ z, exp (-s / (n / 2 : ℕ) * (halfSq z - θ)) ∂(Measure.pi fun _ : Fin 2 ↦ μ)) ^
          (n / 2) :=
        integral_exp_mul_uStatistic_sub_le μ hmeas (by norm_num) hn θ (-s) (B := 0)
          fun y ↦ by nlinarith [halfSq_nonneg y]
    _ ≤ exp ((s / (n / 2 : ℕ)) ^ 2 * θ / 4) ^ (n / 2) := by
        refine pow_le_pow_left₀ (integral_nonneg fun _ ↦ (exp_pos _).le) ?_ _
        rw [neg_div]
        exact hblock
    _ = exp (s ^ 2 * θ / (4 * (n / 2 : ℕ))) := by
        rw [← exp_nat_mul]
        congr 1
        field_simp

/-- **For a probability law $\mu$ on $\mathbb{R}$ with $\mu([0, 1]) = 1$ and variance
$\sigma^2$, a sample of $n \ge 2$ independent draws from $\mu$ with unbiased sample variance
$V_n$, and every $L \ge 0$, $\Pr[\sqrt{V_n} + \sqrt{2L/(n - 1)} < \sigma] \le e^{-L}$.** Here
$V_n = \frac{1}{n - 1} \sum_i (x_i - \bar x)^2$ and
$\sigma^2 = \int (y - \int z \, d\mu(z))^2 \, d\mu(y)$.

Source: in substance, A. Maurer and M. Pontil, *Empirical Bernstein bounds and sample variance
penalization*, Conference on Learning Theory (2009). -/
theorem measureReal_sqrt_variance_gt_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1) = 1) {n : ℕ} (hn : 2 ≤ n) {L : ℝ} (hL : 0 ≤ L) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x | √(sampleVarUnbiased x) + √(2 * L / (n - 1)) < √(∫ y, (y - ∫ z, z ∂μ) ^ 2 ∂μ)} ≤
      exp (-L) := by
  set θ := ∫ y, (y - ∫ z, z ∂μ) ^ 2 ∂μ with hθ
  set P := Measure.pi fun _ : Fin n ↦ μ with hP
  set k := n / 2 with hkdef
  set r := √(2 * L / (n - 1)) with hr
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.div_pos hn (by norm_num)
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2k : (n : ℝ) - 1 ≤ 2 * k := by
    have : n ≤ 2 * k + 1 := by omega
    have : (n : ℝ) ≤ 2 * k + 1 := by exact_mod_cast this
    linarith
  have hV : ∀ x : Fin n → ℝ, 0 ≤ sampleVarUnbiased x := fun x ↦ by
    rw [sampleVarUnbiased_eq_sum_div, Fintype.card_fin]
    exact div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) hn1.le
  have hmV : Measurable fun x : Fin n → ℝ ↦ sampleVarUnbiased x := by
    simp only [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div]
    fun_prop
  have hθ0 : 0 ≤ θ := integral_nonneg fun _ ↦ sq_nonneg _
  have hr0 : 0 ≤ r := sqrt_nonneg _
  rcases hθ0.eq_or_lt with hzero | hpos
  · -- With no variance the event is empty.
    have hempty : {x : Fin n → ℝ | √(sampleVarUnbiased x) + r < √θ} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [← hzero, sqrt_zero]
      positivity
    rw [hempty, measureReal_empty]
    exact (exp_pos _).le
  · set t := r * √θ with ht
    have hsub : {x : Fin n → ℝ | √(sampleVarUnbiased x) + r < √θ} ⊆
        {x | t ≤ θ - sampleVarUnbiased x} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have h1 : θ - sampleVarUnbiased x = (√θ - √(sampleVarUnbiased x)) *
          (√θ + √(sampleVarUnbiased x)) := by
        rw [← sq_sqrt hθ0, ← sq_sqrt (hV x)]
        simp only [sqrt_sq (sqrt_nonneg _)]
        ring
      rw [h1, ht]
      have h2 : r ≤ √θ - √(sampleVarUnbiased x) := by linarith
      calc r * √θ ≤ r * (√θ + √(sampleVarUnbiased x)) :=
            mul_le_mul_of_nonneg_left (by linarith [sqrt_nonneg (sampleVarUnbiased x)]) hr0
        _ ≤ (√θ - √(sampleVarUnbiased x)) * (√θ + √(sampleVarUnbiased x)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
    set s := 2 * k * t / θ with hs
    have hs0 : 0 ≤ s := by positivity
    have hint : Integrable (fun x ↦ exp (s * (θ - sampleVarUnbiased x))) P := by
      have hm : Measurable fun x : Fin n → ℝ ↦ exp (s * (θ - sampleVarUnbiased x)) := by
        fun_prop
      refine Integrable.of_bound hm.aestronglyMeasurable (exp (s * θ)) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 (by nlinarith [hV x])
    have hmgf : mgf (fun x ↦ θ - sampleVarUnbiased x) P s ≤ exp (s ^ 2 * θ / (4 * k)) := by
      calc mgf (fun x ↦ θ - sampleVarUnbiased x) P s
          = ∫ x, exp (-s * (sampleVarUnbiased x - θ)) ∂P := by
            simp only [mgf]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only; ring_nf)
        _ ≤ exp (s ^ 2 * θ / (4 * k)) := integral_exp_neg_sampleVar_le hμ hθ.symm hn hs0
    have hr2 : r ^ 2 = 2 * L / (n - 1) := sq_sqrt (div_nonneg (by positivity) hn1.le)
    have ht2 : t ^ 2 = r ^ 2 * θ := by rw [ht, mul_pow, sq_sqrt hθ0]
    calc P.real {x | √(sampleVarUnbiased x) + r < √θ}
        ≤ P.real {x | t ≤ θ - sampleVarUnbiased x} := measureReal_mono hsub
      _ ≤ exp (-s * t) * mgf (fun x ↦ θ - sampleVarUnbiased x) P s :=
          measure_ge_le_exp_mul_mgf t hs0 hint
      _ ≤ exp (-s * t) * exp (s ^ 2 * θ / (4 * k)) :=
          mul_le_mul_of_nonneg_left hmgf (exp_pos _).le
      _ = exp (-(k * r ^ 2)) := by
          rw [← exp_add]
          congr 1
          rw [hs]
          field_simp
          rw [ht2]
          ring
      _ ≤ exp (-L) := by
          refine exp_le_exp.2 (neg_le_neg ?_)
          rw [hr2, mul_div_assoc', le_div_iff₀ hn1]
          nlinarith

/-! ### Random variables -/

/-- **Lower tail of the sample standard deviation for random variables: for random variables
$Z_1, \dots, Z_n$, $n \ge 2$, independent under a probability measure, each with the law of a
random variable $Y$ under a probability measure with $Y \in [0, 1]$ almost surely, and $L \ge 0$,
$\Pr[\sqrt{V_n} + \sqrt{2L/(n - 1)} < \sigma] \le e^{-L}$, where
$V_n = \frac{1}{n - 1} \sum_i (Z_i - \bar Z)^2$ is the unbiased sample variance and $\sigma^2$ the
variance of $Y$.** The variable $Y$ may live on another probability space.

Source: in substance, A. Maurer and M. Pontil, *Empirical Bernstein bounds and sample variance
penalization*, Conference on Learning Theory (2009). -/
theorem measureReal_sqrt_variance_gt_le_of_iIndepFun {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {n : ℕ} (hn : 2 ≤ n) {Z : Fin n → Ω → ℝ} {Y : Ω' → ℝ}
    (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) Y P P')
    (hY : ∀ᵐ ω ∂P', Y ω ∈ Set.Icc 0 1) {L : ℝ} (hL : 0 ≤ L) :
    P.real {ω | √(sampleVarUnbiased (fun i ↦ Z i ω)) + √(2 * L / (n - 1)) <
      √(variance Y P')} ≤ exp (-L) := by
  have hYm : AEMeasurable Y P' := (hid ⟨0, by omega⟩).aemeasurable_snd
  have hZm : ∀ i, AEMeasurable (Z i) P := fun i ↦ (hid i).aemeasurable_fst
  set ν := P'.map Y with hν
  have hae : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1 := (ae_map_iff hYm measurableSet_Icc).2 hY
  have hν01 : ν (Set.Icc 0 1) = 1 := by
    rw [← prob_compl_eq_zero_iff measurableSet_Icc]
    exact ae_iff.1 hae
  have hmap : P.map (fun ω i ↦ Z i ω) = Measure.pi fun _ : Fin n ↦ ν := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hZm).1 hind]
    congr 1
    funext i
    exact (hid i).map_eq
  have hvar : ∫ y, (y - ∫ z, z ∂ν) ^ 2 ∂ν = variance Y P' := by
    rw [← variance_id_map hYm, variance_eq_integral measurable_id.aemeasurable]
    rfl
  have hS : MeasurableSet {x : Fin n → ℝ | √(sampleVarUnbiased x) + √(2 * L / (n - 1)) <
      √(variance Y P')} := by
    refine measurableSet_lt ?_ measurable_const
    simp only [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div]
    fun_prop
  have h := measureReal_sqrt_variance_gt_le ν hν01 hn hL
  rw [hvar, ← hmap, measureReal_def, Measure.map_apply_of_aemeasurable
    (AEMeasurable.of_eval hZm) hS] at h
  exact h

/-- **Upper confidence bound for the standard deviation: for random variables $Z_1, \dots, Z_n$,
$n \ge 2$, independent under a probability measure, each with the law of a random variable $Y$
under a probability measure with $Y \in [0, 1]$ almost surely, and $0 < \delta \le 1$, with
probability at least $1 - \delta/2$,
$\sigma \le \sqrt{n \hat V_n/(n - 1)} + \sqrt{2 \log(2/\delta)/(n - 1)}$, where
$\hat V_n = \frac1n \sum_i (Z_i - \bar Z)^2$ is the divide-by-$n$ sample variance and $\sigma^2$
the variance of $Y$.** The logarithm is the natural one, and $Y$ may live on another probability
space.

Source: in substance, A. Maurer and M. Pontil, *Empirical Bernstein bounds and sample variance
penalization*, Conference on Learning Theory (2009). -/
theorem one_sub_half_le_measureReal_sqrt_variance_le {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {n : ℕ} (hn : 2 ≤ n) {Z : Fin n → Ω → ℝ} {Y : Ω' → ℝ}
    (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) Y P P')
    (hY : ∀ᵐ ω ∂P', Y ω ∈ Set.Icc 0 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ / 2 ≤ P.real {ω | √(variance Y P') ≤
      √(n * sampleVar (fun i ↦ Z i ω) / (n - 1)) + √(2 * log (2 / δ) / (n - 1))} := by
  set L := log (2 / δ) with hL
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hexpL : exp (-L) = δ / 2 := by
    rw [exp_neg, hL, exp_log (by positivity)]
    field_simp
  have hbad := measureReal_sqrt_variance_gt_le_of_iIndepFun hn hind hid hY hL0
  have hconv : ∀ ω, sampleVarUnbiased (fun i ↦ Z i ω) = n * sampleVar (fun i ↦ Z i ω) / (n - 1) :=
    fun ω ↦ by
      rw [sampleVarUnbiased_eq_mul_sampleVar, Fintype.card_fin]
      ring
  simp only [hconv] at hbad
  have huniv : Set.univ ⊆ {ω | √(variance Y P') ≤
      √(n * sampleVar (fun i ↦ Z i ω) / (n - 1)) + √(2 * L / (n - 1))} ∪
      {ω | √(n * sampleVar (fun i ↦ Z i ω) / (n - 1)) + √(2 * L / (n - 1)) <
        √(variance Y P')} := fun ω _ ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact le_or_gt _ _
  have h1 := (measureReal_mono huniv (measure_ne_top P _)).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h1
  linarith

end ProbabilityTheory
