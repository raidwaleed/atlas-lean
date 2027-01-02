/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.Exp3PPotential
public import CSLibExt.MachineLearning.Bandit.ImportanceEstimateConfidence

/-!
# High-probability weak regret of Exp3.P

Run Exp3.P on a reward table with rewards in $[0, 1]$, with $K \ge 2$ arms, the horizon $T \ge 1$,
$\delta \in (0, 1)$, $\gamma = \min\{3/5, 2 \sqrt{(3/5) K \ln K / T}\}$ and
$\alpha = 2 \sqrt{\ln(KT/\delta)}$. Then with probability at least $1 - \delta$ the weak regret
$G_{\max} - G_{\mathrm{Exp3.P}}$ against the best arm is at most
$4 \sqrt{KT \ln(KT/\delta)} + 4 \sqrt{(5/3) KT \ln K} + 8 \ln(KT/\delta)$. The statement bounds the
probability of the complementary event by $\delta$.

* `toOuterMeasure_exists_three_mul_exp3PScore_lt`: the scores are upper confidence bounds.
* `exp3P_high_probability`: the regret bound.

Three times the final score of arm $j$ is
$\hat U_j = \alpha \sqrt{kT} + \sum_t (\hat x_t(j) + \alpha / (p_t(j) \sqrt{kT}))$, so
`toOuterMeasure_exists_le_sum_sub_importanceEstimate` with $s = \alpha / (2\sqrt{kT})$ and
$c = \alpha \sqrt{kT}$ bounds the probability that some $\hat U_j$ falls below $G_j$ by
$k e^{-\alpha^2/2} \le \delta$. Outside this event, `exp3P_return_ge` bounds
$G_{\max} - G_{\mathrm{Exp3.P}}$ by
$(5\gamma/3) T + 3 K \ln K / \gamma + 2 \alpha \sqrt{KT} + 2\alpha^2/3$, and the choice of $\gamma$
makes the first two terms at most $4 \sqrt{(5/3) KT \ln K}$. When $\gamma = 3/5$ or
$\alpha > 2 \sqrt{KT}$, the bound exceeds the horizon $T$, and the event is empty.

## References

* P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 6, Lemma 6.1 and Theorem 6.3.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {k : ℕ} (T : ℕ+) (α : Set.Ioi (0 : ℝ)) (γ : Set.Ioc (0 : ℝ) 1)

-- three times the score is `α √(kT)` plus the sum of the estimates and of the bonuses
private theorem three_mul_exp3PScore [NeZero k] :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ) (a : Fin n → Fin k) (j : Fin k),
      3 * exp3PScore T α γ n (history x a) j = α.val * Real.sqrt ((k : ℝ) * (T : ℕ)) +
        ∑ t : Fin n, (importanceEstimate j (x t)
            (fun i ↦ (exp3P T α γ t (Fin.take t t.isLt.le (history x a)) i).toReal) (a t) +
          α.val / ((exp3P T α γ t (Fin.take t t.isLt.le (history x a)) j).toReal *
            Real.sqrt ((k : ℝ) * (T : ℕ))))
  | 0, x, a, j => by
    rw [exp3PScore_zero_eq, Finset.univ_eq_empty, Finset.sum_empty]
    ring
  | n + 1, x, a, j => by
    have IH := three_mul_exp3PScore (Fin.init x) (Fin.init a) j
    have hh : history x a = Fin.snoc (history (Fin.init x) (Fin.init a))
        (a (Fin.last n), x (Fin.last n) (a (Fin.last n))) := by
      conv_lhs => rw [← Fin.snoc_init_self a]
      rw [history_snoc]
    have hp : (fun i ↦ (exp3P T α γ n (history (Fin.init x) (Fin.init a)) i).toReal) =
        exp3Prob γ (exp3PScore T α γ n (history (Fin.init x) (Fin.init a))) :=
      funext (exp3P_apply_toReal T α γ n _)
    rw [Fin.sum_univ_castSucc]
    have hlast : (exp3P T α γ (Fin.last n : ℕ)
        (Fin.take (Fin.last n : ℕ) (Fin.last n).isLt.le (history x a)) j).toReal =
        (exp3P T α γ n (history (Fin.init x) (Fin.init a)) j).toReal := rfl
    have hlast' : (fun i ↦ (exp3P T α γ (Fin.last n : ℕ)
        (Fin.take (Fin.last n : ℕ) (Fin.last n).isLt.le (history x a)) i).toReal) =
        (fun i ↦ (exp3P T α γ n (history (Fin.init x) (Fin.init a)) i).toReal) := rfl
    rw [hlast, hlast', hp, show (exp3P T α γ n (history (Fin.init x) (Fin.init a)) j).toReal =
      exp3Prob γ (exp3PScore T α γ n (history (Fin.init x) (Fin.init a))) j from congrFun hp j]
    conv_lhs => rw [hh, exp3PScore_snoc]
    simp only
    rw [mul_add, IH]
    have hie : importanceEstimate j (fun _ ↦ x (Fin.last n) (a (Fin.last n)))
        (exp3Prob γ (exp3PScore T α γ n (history (Fin.init x) (Fin.init a)))) (a (Fin.last n)) =
        importanceEstimate j (x (Fin.last n))
        (exp3Prob γ (exp3PScore T α γ n (history (Fin.init x) (Fin.init a)))) (a (Fin.last n)) :=
      rfl
    rw [hie]
    have hs : ∑ t : Fin n, (importanceEstimate j (x t.castSucc)
          (fun i ↦ (exp3P T α γ t.castSucc
            (Fin.take t.castSucc t.castSucc.isLt.le (history x a)) i).toReal) (a t.castSucc) +
        α.val / ((exp3P T α γ t.castSucc
            (Fin.take t.castSucc t.castSucc.isLt.le (history x a)) j).toReal *
          Real.sqrt ((k : ℝ) * (T : ℕ)))) =
        ∑ t : Fin n, (importanceEstimate j (Fin.init x t)
          (fun i ↦ (exp3P T α γ t
            (Fin.take t t.isLt.le (history (Fin.init x) (Fin.init a))) i).toReal) (Fin.init a t) +
        α.val / ((exp3P T α γ t
            (Fin.take t t.isLt.le (history (Fin.init x) (Fin.init a))) j).toReal *
          Real.sqrt ((k : ℝ) * (T : ℕ)))) := rfl
    rw [hs]
    ring

/-- **Confidence of the scores of Exp3.P. For $k \ge 1$ arms, $T \ge 1$, $\alpha > 0$ with
$\alpha \le 2 \sqrt{kT}$, $\gamma \in (0, 1]$ and a reward table with rewards in $[0, 1]$ over $n$
rounds, with $S_n(j)$ the score of arm $j$ after $n$ rounds (its weight is $e^{\gamma S_n(j) / k}$):
the probability that some arm $j$ has $\hat U_j = 3 S_n(j)$ below its return $G_j = \sum_t x_t(j)$
is at most $k e^{-\alpha^2/2}$.**

Source: P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 6, Lemma 6.1, in substance; the
bound $k e^{-\alpha^2/2}$ is derived here. -/
theorem toOuterMeasure_exists_three_mul_exp3PScore_lt [NeZero k]
    (hα : α.val ≤ 2 * Real.sqrt ((k : ℝ) * (T : ℕ))) {n : ℕ} (x : Fin n → Fin k → ℝ)
    (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    (actionLaw (exp3P T α γ) x).toOuterMeasure
        {a | ∃ j, 3 * exp3PScore T α γ n (history x a) j < ∑ t, x t j} ≤
      ENNReal.ofReal (k * Real.exp (-(α.val ^ 2 / 2))) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  have hT : (0 : ℝ) < (T : ℕ) := Nat.cast_pos.2 T.pos
  have hα0 : (0 : ℝ) < α.val := α.2
  set R := Real.sqrt ((k : ℝ) * (T : ℕ)) with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 (mul_pos hk hT)
  have hπ : ∀ t h i, 0 < (exp3P T α γ t h i).toReal := fun t h i ↦
    (div_pos γ.2.1 hk).trans_le (exp3P_prob_ge T α γ t h i)
  set s := α.val / (2 * R) with hs
  have hs0 : 0 < s := div_pos hα0 (by positivity)
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; exact hα
  have hsc : s * (α.val * R) = α.val ^ 2 / 2 := by rw [hs]; field_simp
  have key := toOuterMeasure_exists_le_sum_sub_importanceEstimate (exp3P T α γ) hπ hs0 hs1 x hx
    (α.val * R)
  rw [hsc] at key
  refine le_trans (MeasureTheory.measure_mono ?_) key
  rintro a ⟨j, hj⟩
  simp only [Set.mem_ofPred_eq]
  refine ⟨j, ?_⟩
  rw [three_mul_exp3PScore] at hj
  have hle : ∀ t : Fin n, s / (exp3P T α γ t (Fin.take t t.isLt.le (history x a)) j).toReal ≤
      α.val / ((exp3P T α γ t (Fin.take t t.isLt.le (history x a)) j).toReal * R) := by
    intro t
    have hp := hπ t (Fin.take t t.isLt.le (history x a)) j
    rw [hs, div_div, div_le_div_iff_of_pos_left hα0 (by positivity) (by positivity)]
    nlinarith
  have h1 := Finset.sum_le_sum fun t (_ : t ∈ univ) ↦ hle t
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_add_distrib] at hj
  linarith

-- the tuned terms: for `γ = 2 √((3/5) k ln k / T) < 3/5`,
-- `(5γ/3) T + 3 k ln k / γ ≤ 4 √((5/3) k T ln k)`
private theorem tuned_terms_le {k n : ℝ} (hk : 2 ≤ k) (hn : 0 < n) :
    5 * (2 * Real.sqrt (3 / 5 * (k * Real.log k / n))) / 3 * n +
        3 * k * Real.log k / (2 * Real.sqrt (3 / 5 * (k * Real.log k / n))) ≤
      4 * Real.sqrt (5 / 3 * (k * n * Real.log k)) := by
  have hk0 : 0 < k := by linarith
  have hlogk : 0 < Real.log k := Real.log_pos (by linarith)
  set c := k * Real.log k with hc
  have hc0 : 0 < c := mul_pos hk0 hlogk
  set u := Real.sqrt (3 / 5 * (c / n)) with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 (by positivity)
  have huu : u ^ 2 = 3 / 5 * (c / n) := Real.sq_sqrt (by positivity)
  have hcu : c = 5 / 3 * n * u ^ 2 := by rw [huu]; field_simp
  have hs : Real.sqrt (5 / 3 * (k * n * Real.log k)) = 5 / 3 * n * u := by
    rw [show 5 / 3 * (k * n * Real.log k) = (5 / 3 * n * u) ^ 2 by
      rw [show k * n * Real.log k = c * n by rw [hc]; ring, hcu]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hs, show 3 * k * Real.log k = 3 * c by rw [hc]; ring, hcu]
  field_simp
  nlinarith [mul_pos hu0 hn]

-- the failure probability: `k exp (-α² / 2) ≤ δ` for `α = 2 √(ln (kT/δ))`
private theorem mul_exp_neg_le {k n δ : ℝ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    k * Real.exp (-((2 * Real.sqrt (Real.log (k * n / δ))) ^ 2 / 2)) ≤ δ := by
  have hL0 : 0 < Real.log (k * n / δ) :=
    Real.log_pos (by rw [lt_div_iff₀ hδ0]; nlinarith)
  have hexp : Real.exp (-((2 * Real.sqrt (Real.log (k * n / δ))) ^ 2 / 2)) =
      (δ / (k * n)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hL0.le,
      show -(2 ^ 2 * Real.log (k * n / δ) / 2) =
        -Real.log (k * n / δ) + -Real.log (k * n / δ) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  rw [hexp]
  have hkn2 : 1 ≤ k * n ^ 2 := by nlinarith
  calc k * (δ / (k * n)) ^ 2 = δ ^ 2 / (k * n ^ 2) := by field_simp
    _ ≤ δ ^ 2 := div_le_self (sq_nonneg δ) hkn2
    _ ≤ δ := by nlinarith

/-- **High-probability weak regret of Exp3.P. For $K \ge 2$ arms, a horizon $T \ge 1$,
$\delta \in (0, 1)$, the parameters $\gamma = \min\{3/5, 2 \sqrt{(3/5) K \ln K / T}\}$ and
$\alpha = 2 \sqrt{\ln(KT/\delta)}$, and a reward table with rewards in $[0, 1]$: with
$G_{\max} = \max_i \sum_t x_t(i)$ and $G_{\mathrm{Exp3.P}} = \sum_t x_t(A_t)$, where $A_t$ is the
arm that Exp3.P plays in round $t$, the probability that $G_{\max} - G_{\mathrm{Exp3.P}}$ exceeds
$4 \sqrt{KT \ln(KT/\delta)} + 4 \sqrt{(5/3) KT \ln K} + 8 \ln(KT/\delta)$ is at most $\delta$:**
$$
\Pr\Big[G_{\max} - G_{\mathrm{Exp3.P}} > 4 \sqrt{KT \ln \frac{KT}{\delta}} +
4 \sqrt{\frac{5}{3} KT \ln K} + 8 \ln \frac{KT}{\delta}\Big] \le \delta.
$$

Source: P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 6, Theorem 6.3, in substance. -/
theorem exp3P_high_probability [NeZero k] (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hγ : γ.val = min (3 / 5) (2 * Real.sqrt (3 / 5 * (k * Real.log k / (T : ℕ)))))
    (hα : α.val = 2 * Real.sqrt (Real.log (k * (T : ℕ) / δ)))
    (x : Fin (T : ℕ) → Fin k → ℝ) (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) :
    (actionLaw (exp3P T α γ) x).toOuterMeasure
        {a | 4 * Real.sqrt (k * (T : ℕ) * Real.log (k * (T : ℕ) / δ)) +
            4 * Real.sqrt (5 / 3 * (k * (T : ℕ) * Real.log k)) +
            8 * Real.log (k * (T : ℕ) / δ) <
          univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) - ∑ t, x t (a t)} ≤
      ENNReal.ofReal δ := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hT1 : (1 : ℝ) ≤ (T : ℕ) := Nat.one_le_cast.2 T.pos
  have hT0 : (0 : ℝ) < (T : ℕ) := by linarith
  set n : ℝ := ((T : ℕ) : ℝ) with hn
  set L := Real.log (k * n / δ) with hL
  have hL0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hδ0]; nlinarith)
  have hlogk : 0 < Real.log k := Real.log_pos (by linarith)
  -- the return of the policy is between `0` and the horizon
  have hG0 : ∀ a : Fin (T : ℕ) → Fin k, 0 ≤ ∑ t, x t (a t) :=
    fun a ↦ Finset.sum_nonneg fun t _ ↦ (hx t (a t)).1
  have hGmax : univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) ≤ n :=
    sup'_le _ _ fun i _ ↦ (Finset.sum_le_sum fun t _ ↦ (hx t i).2).trans (by simp [hn])
  set RHS := 4 * Real.sqrt (k * n * L) + 4 * Real.sqrt (5 / 3 * (k * n * Real.log k)) + 8 * L
    with hRHS
  have hr1 : 0 ≤ 4 * Real.sqrt (k * n * L) := by positivity
  have hr2 : 0 ≤ 4 * Real.sqrt (5 / 3 * (k * n * Real.log k)) := by positivity
  -- when the right-hand side is at least the horizon, the event is empty
  have hempty : n ≤ RHS → (actionLaw (exp3P T α γ) x).toOuterMeasure
      {a | RHS < univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) - ∑ t, x t (a t)} ≤
        ENNReal.ofReal δ := by
    intro hnR
    have : {a : Fin (T : ℕ) → Fin k |
        RHS < univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) - ∑ t, x t (a t)} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      linarith [hG0 a]
    rw [this, MeasureTheory.measure_empty]
    exact bot_le
  by_cases hLk : k * n < L
  · -- `α > 2 √(kT)`: the first term exceeds the horizon
    refine hempty ?_
    have : n ≤ Real.sqrt (k * n * L) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have h1 : n ≤ k * n := by nlinarith
      have h2 : n * n ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) hT0.le
      have h3 : n * L ≤ k * n * L := by nlinarith
      nlinarith
    linarith
  push Not at hLk
  set u := Real.sqrt (3 / 5 * (k * Real.log k / n)) with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 (by positivity)
  by_cases hγ3 : 3 / 5 ≤ 2 * u
  · -- `γ = 3/5`: the second term exceeds the horizon
    refine hempty ?_
    have huu : u ^ 2 = 3 / 5 * (k * Real.log k / n) := Real.sq_sqrt (by positivity)
    have h1 : n ≤ 20 / 3 * (k * Real.log k) := by
      have : (3 / 5 : ℝ) ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ (by norm_num) hγ3 2
      rw [mul_pow, huu] at this
      have h3 : 9 / 25 * n ≤ 12 / 5 * (k * Real.log k) := by
        have := mul_le_mul_of_nonneg_right this hT0.le
        field_simp at this
        nlinarith
      nlinarith
    have : n ≤ 4 * Real.sqrt (5 / 3 * (k * n * Real.log k)) := by
      have h2 : n ^ 2 ≤ (4 * Real.sqrt (5 / 3 * (k * n * Real.log k))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2
    linarith
  push Not at hγ3
  -- otherwise the event lies in the event of a failed confidence bound
  have hγv : γ.val = 2 * u := by rw [hγ, hu]; exact min_eq_right hγ3.le
  have hαv : α.val ≤ 2 * Real.sqrt ((k : ℝ) * (T : ℕ)) := by
    rw [hα]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLk) (by norm_num)
  have hA := tuned_terms_le hk2 hT0
  rw [← hu, ← hγv] at hA
  have hB : 2 * α.val * Real.sqrt ((k : ℝ) * (T : ℕ)) = 4 * Real.sqrt (k * n * L) := by
    rw [hα, show k * n * L = L * (k * n) by ring, Real.sqrt_mul hL0.le]
    ring
  have hC : 2 * α.val ^ 2 / 3 ≤ 8 * L := by
    rw [hα, mul_pow, Real.sq_sqrt hL0.le]
    linarith
  have hsub : {a : Fin (T : ℕ) → Fin k |
      RHS < univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) - ∑ t, x t (a t)} ⊆
      {a | ∃ j, 3 * exp3PScore T α γ T (history x a) j < ∑ t, x t j} := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    by_contra hno
    push Not at hno
    have hdet := exp3P_return_ge T α γ hαv x hx a
    set M := univ.sup' univ_nonempty (exp3PScore T α γ T (history x a)) with hM
    obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_sup' univ_nonempty (fun i ↦ ∑ t, x t i)
    have hMG : univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) ≤ 3 * M := by
      rw [hi₀]
      exact (hno i₀).trans (by
        have := le_sup' (exp3PScore T α γ T (history x a)) (mem_univ i₀)
        linarith)
    have h5 : 0 ≤ 1 - 5 * γ.val / 3 := by rw [hγv]; linarith
    have h7 := mul_le_mul_of_nonneg_left hMG h5
    have h6 : 5 * γ.val / 3 * univ.sup' univ_nonempty (fun i ↦ ∑ t, x t i) ≤
        5 * γ.val / 3 * n := mul_le_mul_of_nonneg_left hGmax (by have := γ.2.1; positivity)
    linarith
  refine (MeasureTheory.measure_mono hsub).trans
    ((toOuterMeasure_exists_three_mul_exp3PScore_lt T α γ hαv x hx).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hα]
  exact mul_exp_neg_le (by linarith) hT1 hδ0 hδ1

end Cslib.MachineLearning.Bandit.Adversarial
