/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.AdaptiveSupermartingale
public import MathlibExt.Probability.ProbabilityMassFunction.ExpectationBind
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Azuma–Hoeffding inequality along an adaptive discrete process

Let $(X_k)_{k \le n}$ be a supermartingale along a step kernel $K$ on a set $\alpha$, and let
$c_0, \dots, c_{n-1}$ be such that at every history $h$ of length $k < n$ of positive probability,
the values $X_{k+1}(h, x)$ for $x$ in the support of $K_k(h)$ lie in an interval of length at most
$c_k$, which may depend on $h$. With $C = \sum_{k < n} c_k^2$, for every $s \ge 0$
(`expectENN_exp_sub_le`)

$$
\mathbb{E}\big[e^{s (X_n - X_0)}\big] \le e^{s^2 C / 8},
$$

and for every $\varepsilon \ge 0$ (`toOuterMeasure_ge_le`)

$$
\Pr\big[X_n \ge X_0 + \varepsilon\big] \le e^{-2 \varepsilon^2 / C},
$$

the bound being $1$ when $C = 0$. A submartingale has the same bound on its lower tail
(`toOuterMeasure_le_sub_le`), and a martingale twice the bound on both tails
(`toOuterMeasure_abs_ge_le`). Probabilities and means are taken in $[0, \infty]$, as
`PMF.toOuterMeasure` and `PMF.expectENN`.

The one-step factor is Hoeffding's lemma for a discrete law, Mathlib's
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` applied to the law as a measure.

## References

* K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku Mathematical Journal 19
  (1967).
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963).
-/

public section

open Real Finset
open scoped ENNReal

namespace ProbabilityTheory.AdaptiveCount

variable {α : Type*} {n : ℕ}

/-! ### Hoeffding's lemma for a discrete law -/

-- A function bounded on the support of a discrete law is summable against it.
private theorem summable_mul_of_bounded (p : PMF α) (f : α → ℝ) {M : ℝ}
    (hf : ∀ x, p x ≠ 0 → |f x| ≤ M) : Summable fun x ↦ (p x).toReal * f x := by
  refine Summable.of_norm_bounded
    ((ENNReal.summable_toReal (p.tsum_coe ▸ ENNReal.one_ne_top)).mul_right M) fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  by_cases hx : p x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (hf x hx) ENNReal.toReal_nonneg

-- Hoeffding's lemma for a discrete law, centred at any level above the mean: Mathlib's
-- `hasSubgaussianMGF_of_mem_Icc` for the law as a measure on the discrete σ-algebra.
private theorem expectENN_exp_le_of_mem_Icc (p : PMF α) (Y : α → ℝ) {a b m s : ℝ}
    (hY : ∀ x, p x ≠ 0 → Y x ∈ Set.Icc a b) (hs : 0 ≤ s)
    (hm : ∑' x, (p x).toReal * Y x ≤ m) :
    p.expectENN (fun x ↦ ENNReal.ofReal (exp (s * (Y x - m)))) ≤
      ENNReal.ofReal (exp (s ^ 2 * (b - a) ^ 2 / 8)) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hae : ∀ᵐ x ∂p.toMeasure, Y x ∈ Set.Icc a b := by
    rw [MeasureTheory.ae_iff, p.toMeasure_apply_eq_zero_iff .of_discrete]
    exact Set.disjoint_left.2 fun x hx hx' ↦ hx' (hY x ((p.mem_support_iff x).1 hx))
  have hint : ∀ {f : α → ℝ} (C : ℝ), (∀ᵐ x ∂p.toMeasure, ‖f x‖ ≤ C) →
      MeasureTheory.Integrable f p.toMeasure := fun C hC ↦
    .of_bound Measurable.of_discrete.aestronglyMeasurable C hC
  have hYi : MeasureTheory.Integrable Y p.toMeasure :=
    hint (|a| + |b|) (hae.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith [hx.1, hx.2])
  set μ := ∫ x, Y x ∂p.toMeasure with hμ
  have hμm : μ ≤ m := by
    rw [hμ, PMF.integral_eq_tsum p Y hYi]
    simpa only [smul_eq_mul] using hm
  -- the exponential moment about the mean is a sum over the law
  set g : α → ℝ := fun x ↦ exp (s * (Y x - μ)) with hg
  have hgb : ∀ x, p x ≠ 0 → |g x| ≤ exp (s * (b - μ)) := fun x hx ↦ by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [(hY x hx).2]) hs)
  have hgi : MeasureTheory.Integrable g p.toMeasure :=
    hint (exp (s * (b - μ))) (hae.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hs))
  have hmgf : ∫ x, g x ∂p.toMeasure ≤ exp (((‖b - a‖₊ / 2) ^ 2 : NNReal) * s ^ 2 / 2) :=
    (hasSubgaussianMGF_of_mem_Icc Measurable.of_discrete.aemeasurable hae).mgf_le s
  rw [PMF.integral_eq_tsum _ _ hgi] at hmgf
  calc p.expectENN (fun x ↦ ENNReal.ofReal (exp (s * (Y x - m))))
      ≤ p.expectENN (fun x ↦ ENNReal.ofReal (g x)) := PMF.expectENN_mono fun x _ ↦
        ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hs))
    _ = ENNReal.ofReal (∑' x, (p x).toReal * g x) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg ENNReal.toReal_nonneg
          (exp_pos _).le) (summable_mul_of_bounded p g hgb)]
        refine tsum_congr fun x ↦ ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top x)]
    _ ≤ ENNReal.ofReal (exp (s ^ 2 * (b - a) ^ 2 / 8)) := by
        refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (hmgf.trans_eq ?_))
        · simp only [smul_eq_mul]
        · congr 1
          push_cast
          rw [Real.norm_eq_abs, div_pow, sq_abs]
          ring

/-! ### The exponential moment and the tails -/

-- The exponential moment up to time `m`.
private theorem expectENN_exp_sub_le_aux (K : (t : Fin n) → (Fin t → α) → PMF α)
    {X : (k : ℕ) → (Fin k → α) → ℝ} (hX : IsSupermartingale K X) (c : ℕ → ℝ)
    (hrange : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      ∃ a b, b - a ≤ c k ∧ ∀ x, K ⟨k, hk⟩ h x ≠ 0 → X (k + 1) (Fin.snoc h x) ∈ Set.Icc a b)
    {s : ℝ} (hs : 0 ≤ s) (m : ℕ) (hm : m ≤ n) :
    PMF.expectENN (historyLaw K m hm)
        (fun h ↦ ENNReal.ofReal (exp (s * (X m h - X 0 Fin.elim0)))) ≤
      ENNReal.ofReal (exp (s ^ 2 * (∑ k ∈ range m, c k ^ 2) / 8)) := by
  induction m with
  | zero =>
    rw [historyLaw, PMF.expectENN_pure, sub_self, mul_zero, range_zero, sum_empty]
    simp
  | succ m ih =>
    have hmn : m < n := by omega
    rw [historyLaw, PMF.expectENN_bind]
    have hstep : ∀ h ∈ (historyLaw K m hmn.le).support,
        PMF.expectENN ((K ⟨m, hmn⟩ h).map (Fin.snoc h))
            (fun h' ↦ ENNReal.ofReal (exp (s * (X (m + 1) h' - X 0 Fin.elim0)))) ≤
          ENNReal.ofReal (exp (s * (X m h - X 0 Fin.elim0))) *
            ENNReal.ofReal (exp (s ^ 2 * c m ^ 2 / 8)) := fun h hh ↦ by
      obtain ⟨a, b, hab, hmem⟩ := hrange m hmn h hh
      obtain ⟨-, hle⟩ := hX m hmn h hh
      rw [PMF.expectENN_map]
      have hsplit : ∀ x, ENNReal.ofReal (exp (s * (X (m + 1) (Fin.snoc h x) - X 0 Fin.elim0))) =
          ENNReal.ofReal (exp (s * (X m h - X 0 Fin.elim0))) *
            ENNReal.ofReal (exp (s * (X (m + 1) (Fin.snoc h x) - X m h))) := fun x ↦ by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        congr 2
        ring
      simp only [Function.comp_def, hsplit]
      rw [show PMF.expectENN (K ⟨m, hmn⟩ h) (fun x ↦
          ENNReal.ofReal (exp (s * (X m h - X 0 Fin.elim0))) *
            ENNReal.ofReal (exp (s * (X (m + 1) (Fin.snoc h x) - X m h)))) =
          ENNReal.ofReal (exp (s * (X m h - X 0 Fin.elim0))) * PMF.expectENN (K ⟨m, hmn⟩ h)
            (fun x ↦ ENNReal.ofReal (exp (s * (X (m + 1) (Fin.snoc h x) - X m h)))) by
        unfold PMF.expectENN
        simp_rw [mul_left_comm]
        exact ENNReal.tsum_mul_left]
      have hba : 0 ≤ b - a := by
        obtain ⟨x₀, hx₀⟩ := (K ⟨m, hmn⟩ h).support_nonempty
        linarith [(hmem x₀ hx₀).1, (hmem x₀ hx₀).2]
      have hsq : (b - a) ^ 2 ≤ c m ^ 2 := pow_le_pow_left₀ hba hab 2
      have hexp : s ^ 2 * (b - a) ^ 2 / 8 ≤ s ^ 2 * c m ^ 2 / 8 := by
        have := mul_le_mul_of_nonneg_left hsq (sq_nonneg s)
        linarith
      have hone := (expectENN_exp_le_of_mem_Icc _ (fun x ↦ X (m + 1) (Fin.snoc h x))
        hmem hs hle).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 hexp))
      gcongr
    calc PMF.expectENN (historyLaw K m hmn.le) (fun h ↦ PMF.expectENN
          ((K ⟨m, hmn⟩ h).map (Fin.snoc h))
            (fun h' ↦ ENNReal.ofReal (exp (s * (X (m + 1) h' - X 0 Fin.elim0)))))
        ≤ PMF.expectENN (historyLaw K m hmn.le) (fun h ↦
            ENNReal.ofReal (exp (s * (X m h - X 0 Fin.elim0))) *
              ENNReal.ofReal (exp (s ^ 2 * c m ^ 2 / 8))) := PMF.expectENN_mono hstep
      _ = PMF.expectENN (historyLaw K m hmn.le)
            (fun h ↦ ENNReal.ofReal (exp (s * (X m h - X 0 Fin.elim0)))) *
              ENNReal.ofReal (exp (s ^ 2 * c m ^ 2 / 8)) := by
          unfold PMF.expectENN
          simp_rw [← mul_assoc]
          exact ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal (exp (s ^ 2 * (∑ k ∈ range m, c k ^ 2) / 8)) *
            ENNReal.ofReal (exp (s ^ 2 * c m ^ 2 / 8)) :=
          by gcongr; exact ih hmn.le
      _ = ENNReal.ofReal (exp (s ^ 2 * (∑ k ∈ range (m + 1), c k ^ 2) / 8)) := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, sum_range_succ]
          congr 2
          ring

/-- **Azuma–Hoeffding exponential moment: for a step kernel $K$ on a set $\alpha$ with horizon $n$,
which gives a discrete law $K_k(h)$ on $\alpha$ for each $k < n$ and each history $h$ of length $k$,
a supermartingale $X$ along $K$, and reals $c_k$ such that at every history $h$ of length $k < n$ of
positive probability the next values $X_{k+1}(h, x)$, $x$ in the support of $K_k(h)$, lie in an
interval of length at most $c_k$, and $s \ge 0$, $\mathbb{E}[e^{s(X_n - X_0)}] \le e^{s^2 C/8}$,
where $C = \sum_{k<n} c_k^2$.** The interval may depend on the history. The mean is over the
histories of length $n$, each new coordinate drawn from $K$ given the earlier ones, and is taken in
$[0, \infty]$.

Source: in substance, K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku
Mathematical Journal 19 (1967); W. Hoeffding, *Probability inequalities for sums of bounded
random variables*, Journal of the American Statistical Association 58 (1963). -/
theorem expectENN_exp_sub_le (K : (t : Fin n) → (Fin t → α) → PMF α)
    {X : (k : ℕ) → (Fin k → α) → ℝ} (hX : IsSupermartingale K X) (c : ℕ → ℝ)
    (hrange : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      ∃ a b, b - a ≤ c k ∧ ∀ x, K ⟨k, hk⟩ h x ≠ 0 → X (k + 1) (Fin.snoc h x) ∈ Set.Icc a b)
    {s : ℝ} (hs : 0 ≤ s) :
    PMF.expectENN (historyLaw K n le_rfl)
        (fun h ↦ ENNReal.ofReal (exp (s * (X n h - X 0 Fin.elim0)))) ≤
      ENNReal.ofReal (exp (s ^ 2 * (∑ k ∈ range n, c k ^ 2) / 8)) :=
  expectENN_exp_sub_le_aux K hX c hrange hs n le_rfl

-- Chernoff's bound for a discrete law.
private theorem toOuterMeasure_le_exp_mul {β : Type*} (p : PMF β) (f : β → ℝ) (θ ε : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    p.toOuterMeasure {x | θ + ε ≤ f x} ≤
      ENNReal.ofReal (exp (-(s * ε))) *
        p.expectENN (fun x ↦ ENNReal.ofReal (exp (s * (f x - θ)))) := by
  rw [PMF.toOuterMeasure_apply]
  unfold PMF.expectENN
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ {x | θ + ε ≤ f x}
  · rw [Set.indicator_of_mem hx]
    have hone : 1 ≤ ENNReal.ofReal (exp (-(s * ε))) * ENNReal.ofReal (exp (s * (f x - θ))) := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ENNReal.one_le_ofReal, one_le_exp_iff]
      have : 0 ≤ s * (f x - θ - ε) :=
        mul_nonneg hs (by simp only [Set.mem_ofPred_eq] at hx; linarith)
      linarith
    calc p x = p x * 1 := (mul_one _).symm
      _ ≤ p x * (ENNReal.ofReal (exp (-(s * ε))) * ENNReal.ofReal (exp (s * (f x - θ)))) := by
          gcongr
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hx]
    simp

-- The tail bound from the exponential moment.
private theorem toOuterMeasure_le_of_expectENN {β : Type*} (p : PMF β) (f : β → ℝ) (θ : ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hmgf : ∀ s, 0 ≤ s → p.expectENN (fun x ↦ ENNReal.ofReal (exp (s * (f x - θ)))) ≤
      ENNReal.ofReal (exp (s ^ 2 * C / 8))) {ε : ℝ} (hε : 0 ≤ ε) :
    p.toOuterMeasure {x | θ + ε ≤ f x} ≤ ENNReal.ofReal (exp (-2 * ε ^ 2 / C)) := by
  rcases hC.eq_or_lt with rfl | hCpos
  · rw [div_zero, exp_zero, ENNReal.ofReal_one]
    calc p.toOuterMeasure {x | θ + ε ≤ f x} ≤ p.toOuterMeasure Set.univ :=
          p.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := p.toOuterMeasure_apply_eq_one_iff _ |>.2 (Set.subset_univ _)
  · have hs : 0 ≤ 4 * ε / C := div_nonneg (by linarith) hCpos.le
    refine (toOuterMeasure_le_exp_mul p f θ ε hs).trans ?_
    calc ENNReal.ofReal (exp (-(4 * ε / C * ε))) *
          p.expectENN (fun x ↦ ENNReal.ofReal (exp (4 * ε / C * (f x - θ))))
        ≤ ENNReal.ofReal (exp (-(4 * ε / C * ε))) *
            ENNReal.ofReal (exp ((4 * ε / C) ^ 2 * C / 8)) := by
          gcongr
          exact hmgf _ hs
      _ = ENNReal.ofReal (exp (-2 * ε ^ 2 / C)) := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
          congr 2
          field_simp
          ring

/-- **Azuma–Hoeffding inequality: for a step kernel $K$ on a set $\alpha$ with horizon $n$, which
gives a discrete law $K_k(h)$ on $\alpha$ for each $k < n$ and each history $h$ of length $k$, a
supermartingale $X$ along $K$, and reals $c_k$ such that at every history $h$ of length $k < n$ of
positive probability the next values $X_{k+1}(h, x)$, $x$ in the support of $K_k(h)$, lie in an
interval of length at most $c_k$, and $\varepsilon \ge 0$,
$\Pr[X_n \ge X_0 + \varepsilon] \le e^{-2\varepsilon^2/C}$, where $C = \sum_{k<n} c_k^2$.** The
interval may depend on the history. The probability is over the histories of length $n$, each new
coordinate drawn from $K$ given the earlier ones, and the bound is $1$ when $C = 0$.

Source: in substance, K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku
Mathematical Journal 19 (1967); W. Hoeffding, *Probability inequalities for sums of bounded
random variables*, Journal of the American Statistical Association 58 (1963). -/
theorem toOuterMeasure_ge_le (K : (t : Fin n) → (Fin t → α) → PMF α)
    {X : (k : ℕ) → (Fin k → α) → ℝ} (hX : IsSupermartingale K X) (c : ℕ → ℝ)
    (hrange : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      ∃ a b, b - a ≤ c k ∧ ∀ x, K ⟨k, hk⟩ h x ≠ 0 → X (k + 1) (Fin.snoc h x) ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (historyLaw K n le_rfl).toOuterMeasure {h | X 0 Fin.elim0 + ε ≤ X n h} ≤
      ENNReal.ofReal (exp (-2 * ε ^ 2 / ∑ k ∈ range n, c k ^ 2)) :=
  toOuterMeasure_le_of_expectENN _ (X n) _ (sum_nonneg fun k _ ↦ sq_nonneg (c k))
    (fun _ hs ↦ expectENN_exp_sub_le K hX c hrange hs) hε

/-- **Azuma–Hoeffding inequality for the lower tail: for a step kernel $K$ on a set $\alpha$ with
horizon $n$, which gives a discrete law $K_k(h)$ on $\alpha$ for each $k < n$ and each history $h$
of length $k$, a submartingale $X$ along $K$, and reals $c_k$ such that at every history $h$ of
length $k < n$ of positive probability the next values $X_{k+1}(h, x)$, $x$ in the support of
$K_k(h)$, lie in an interval of length at most $c_k$, and $\varepsilon \ge 0$,
$\Pr[X_n \le X_0 - \varepsilon] \le e^{-2\varepsilon^2/C}$, where $C = \sum_{k<n} c_k^2$.** The
probability is over the histories of length $n$, each new coordinate drawn from $K$ given the
earlier ones, and the bound is $1$ when $C = 0$.

Source: in substance, K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku
Mathematical Journal 19 (1967). -/
theorem toOuterMeasure_le_sub_le (K : (t : Fin n) → (Fin t → α) → PMF α)
    {X : (k : ℕ) → (Fin k → α) → ℝ} (hX : IsSubmartingale K X) (c : ℕ → ℝ)
    (hrange : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      ∃ a b, b - a ≤ c k ∧ ∀ x, K ⟨k, hk⟩ h x ≠ 0 → X (k + 1) (Fin.snoc h x) ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (historyLaw K n le_rfl).toOuterMeasure {h | X n h ≤ X 0 Fin.elim0 - ε} ≤
      ENNReal.ofReal (exp (-2 * ε ^ 2 / ∑ k ∈ range n, c k ^ 2)) := by
  have hneg := (isSubmartingale_neg_iff K X).1 hX
  have hrange' : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      ∃ a b, b - a ≤ c k ∧ ∀ x, K ⟨k, hk⟩ h x ≠ 0 → -X (k + 1) (Fin.snoc h x) ∈ Set.Icc a b :=
    fun k hk h hh ↦ by
      obtain ⟨a, b, hab, hmem⟩ := hrange k hk h hh
      exact ⟨-b, -a, by linarith, fun x hx ↦ ⟨neg_le_neg (hmem x hx).2, neg_le_neg (hmem x hx).1⟩⟩
  have h := toOuterMeasure_ge_le K hneg c hrange' hε
  have hset : {h : Fin n → α | X n h ≤ X 0 Fin.elim0 - ε} =
      {h | -X 0 Fin.elim0 + ε ≤ -X n h} := by
    ext h
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h' <;> linarith
  rwa [hset]

/-- **Azuma–Hoeffding inequality for both tails: for a step kernel $K$ on a set $\alpha$ with
horizon $n$, which gives a discrete law $K_k(h)$ on $\alpha$ for each $k < n$ and each history $h$
of length $k$, a martingale $X$ along $K$, and reals $c_k$ such that at every history $h$ of length
$k < n$ of positive probability the next values $X_{k+1}(h, x)$, $x$ in the support of $K_k(h)$, lie
in an interval of length at most $c_k$, and $\varepsilon \ge 0$,
$\Pr[|X_n - X_0| \ge \varepsilon] \le 2 e^{-2\varepsilon^2/C}$, where $C = \sum_{k<n} c_k^2$.** The
probability is over the histories of length $n$, each new coordinate drawn from $K$ given the
earlier ones, and the bound is $2$ when $C = 0$.

Source: in substance, K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku
Mathematical Journal 19 (1967). -/
theorem toOuterMeasure_abs_ge_le (K : (t : Fin n) → (Fin t → α) → PMF α)
    {X : (k : ℕ) → (Fin k → α) → ℝ} (hX : IsMartingale K X) (c : ℕ → ℝ)
    (hrange : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      ∃ a b, b - a ≤ c k ∧ ∀ x, K ⟨k, hk⟩ h x ≠ 0 → X (k + 1) (Fin.snoc h x) ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (historyLaw K n le_rfl).toOuterMeasure {h | ε ≤ |X n h - X 0 Fin.elim0|} ≤
      2 * ENNReal.ofReal (exp (-2 * ε ^ 2 / ∑ k ∈ range n, c k ^ 2)) := by
  have hsub : {h : Fin n → α | ε ≤ |X n h - X 0 Fin.elim0|} ⊆
      {h | X 0 Fin.elim0 + ε ≤ X n h} ∪ {h | X n h ≤ X 0 Fin.elim0 - ε} := fun h hh ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hh ⊢
    rcases le_abs'.1 hh with h1 | h1
    · right
      linarith
    · left
      linarith
  calc (historyLaw K n le_rfl).toOuterMeasure {h | ε ≤ |X n h - X 0 Fin.elim0|}
      ≤ (historyLaw K n le_rfl).toOuterMeasure
          ({h | X 0 Fin.elim0 + ε ≤ X n h} ∪ {h | X n h ≤ X 0 Fin.elim0 - ε}) :=
        (historyLaw K n le_rfl).toOuterMeasure.mono hsub
    _ ≤ (historyLaw K n le_rfl).toOuterMeasure {h | X 0 Fin.elim0 + ε ≤ X n h} +
          (historyLaw K n le_rfl).toOuterMeasure {h | X n h ≤ X 0 Fin.elim0 - ε} :=
        MeasureTheory.measure_union_le _ _
    _ ≤ ENNReal.ofReal (exp (-2 * ε ^ 2 / ∑ k ∈ range n, c k ^ 2)) +
          ENNReal.ofReal (exp (-2 * ε ^ 2 / ∑ k ∈ range n, c k ^ 2)) :=
        add_le_add (toOuterMeasure_ge_le K hX.1 c hrange hε)
          (toOuterMeasure_le_sub_le K hX.2 c hrange hε)
    _ = _ := by rw [two_mul]

end ProbabilityTheory.AdaptiveCount
