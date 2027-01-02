/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.Exp4SecondMoment
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.Analysis.SpecialFunctions.Exp.QuadraticUpperBound

/-!
# Expected regret of Exp4 against the best expert

Exp4 plays a $K$-armed oblivious adversarial bandit with the advice of $N$ experts, each
recommending a probability vector $\xi^i(t)$ on the arms in every round. Suppose that one expert is
uniform, $\xi^i_j(t) = 1/K$, or, more generally, that a convex combination of the experts, the same
in every round, is uniform, and that the rewards $x_j(t)$ lie in $[0, 1]$. Let
$\tilde G_{\max} = \max_i \sum_t \xi^i(t) \cdot x(t)$ be the best expert's expected return. Then
Exp4 with $\gamma \in (0, 1]$ has expected return at least
$\tilde G_{\max} - (e - 1) \gamma \tilde G_{\max} - K \ln N / \gamma$.

* `expect_exp4Est`: the experts' estimates are unbiased.
* `exp4_step`: one round of the potential argument.
* `sup_sub_expect_exp4_le_of_sum_eq`, `sup_sub_expect_exp4_le`: the regret bound, when a convex
  combination of the experts is uniform and when one expert is.

Along each arm sequence, $1 - \gamma$ times the growth of the logarithm of the total weight is at
most $\gamma / K$ times the reward collected plus $(e - 2) (\gamma / K)^2$ times the sum of the
importance-weighted estimates of all arms, from $e^y \le 1 + y + (e - 2) y^2$ on $[0, 1]$,
$\ln y \le y - 1$, $(1 - \gamma) \sum_i q_i \xi^i_a \le p_a$ for the normalized weights $q_i$, and
the second moment $x^2 / p_a \le x / p_a$ of `sum_mul_importanceEstimate_sq_le`. The logarithm of
the total weight is at least the weight of the best expert; in expectation the estimates are
unbiased, the summed arm estimates have expectation $\sum_t \sum_j x_j(t)$, which is $K$ times the
convex combination of the experts' returns, at most $K \tilde G_{\max}$.

## References

* P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 7, Theorem 7.1.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {K N : ℕ}

-- the sum over the rounds of a history of the observed reward divided by the probability of the
-- arm played: the sum of the importance-weighted estimates of all arms
private noncomputable def exp4ArmEst (γ : ℝ) (ξ : ℕ → Fin N → PMF (Fin K)) :
    (t : ℕ) → (Fin t → Fin K × ℝ) → ℝ
  | 0, _ => 0
  | t + 1, h => exp4ArmEst γ ξ t (Fin.init h) +
      (h (Fin.last t)).2 / exp4Prob γ (ξ t) (exp4Est γ ξ t (Fin.init h)) (h (Fin.last t)).1

/-- **Unbiasedness of the Exp4 estimates. For $K \ge 1$ arms, $N \ge 1$ experts with advice $\xi$,
$\gamma \in (0, 1]$ and a reward table $x$ over $T$ rounds: under the action law of Exp4 on $x$, the
estimated cumulative reward of each expert $i$ has expectation $\sum_{t < T} \xi^i(t) \cdot x(t)$,
its expected return.**

Source: P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 7, proof of Theorem 7.1, in
substance. -/
theorem expect_exp4Est [NeZero K] [NeZero N] (γ : Set.Ioc (0 : ℝ) 1)
    (ξ : ℕ → Fin N → PMF (Fin K)) :
    ∀ {T : ℕ} (x : Fin T → Fin K → ℝ) (i : Fin N),
      (actionLaw (exp4 γ ξ) x).expect (fun a ↦ exp4Est γ ξ T (history x a) i) =
        ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j
  | 0, x, i => by simp [exp4Est, PMF.expect_const]
  | T + 1, x, i => by
    rw [expect_actionLaw_succ]
    have inner : ∀ a' : Fin T → Fin K,
        (exp4 γ ξ T (history (Fin.init x) a')).expect
            (fun j ↦ exp4Est γ ξ (T + 1) (history x (Fin.snoc a' j)) i) =
          exp4Est γ ξ T (history (Fin.init x) a') i +
            ∑ j, (ξ T i j).toReal * x (Fin.last T) j := by
      intro a'
      rw [PMF.expect_eq_sum]
      simp_rw [history_snoc, exp4Est_snoc, exp4_apply_toReal]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_exp4Prob, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp := exp4Prob_pos γ.2.1 γ.2.2 (ξ T) (exp4Est γ ξ T (history (Fin.init x) a')) j
      field_simp
    simp_rw [inner]
    refine (PMF.expect_add (f := fun a' ↦ exp4Est γ ξ T (history (Fin.init x) a') i)
      (g := fun _ ↦ ∑ j, (ξ T i j).toReal * x (Fin.last T) j)).trans ?_
    rw [PMF.expect_const, expect_exp4Est γ ξ (Fin.init x) i, Fin.sum_univ_castSucc]
    rfl

-- unbiasedness of the summed arm estimates: their expectation is the sum of all rewards
private theorem expect_exp4ArmEst [NeZero K] [NeZero N] (γ : Set.Ioc (0 : ℝ) 1)
    (ξ : ℕ → Fin N → PMF (Fin K)) :
    ∀ {T : ℕ} (x : Fin T → Fin K → ℝ),
      (actionLaw (exp4 γ ξ) x).expect (fun a ↦ exp4ArmEst γ ξ T (history x a)) =
        ∑ t, ∑ j, x t j
  | 0, x => by simp [exp4ArmEst, PMF.expect_const]
  | T + 1, x => by
    rw [expect_actionLaw_succ]
    have inner : ∀ a' : Fin T → Fin K,
        (exp4 γ ξ T (history (Fin.init x) a')).expect
            (fun j ↦ exp4ArmEst γ ξ (T + 1) (history x (Fin.snoc a' j))) =
          exp4ArmEst γ ξ T (history (Fin.init x) a') + ∑ j, x (Fin.last T) j := by
      intro a'
      rw [PMF.expect_eq_sum]
      have e : ∀ j, exp4ArmEst γ ξ (T + 1) (history x (Fin.snoc a' j)) =
          exp4ArmEst γ ξ T (history (Fin.init x) a') + x (Fin.last T) j /
            exp4Prob γ (ξ T) (exp4Est γ ξ T (history (Fin.init x) a')) j := by
        intro j
        rw [history_snoc]
        simp only [exp4ArmEst, Fin.init_snoc, Fin.snoc_last]
      simp_rw [e, exp4_apply_toReal]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_exp4Prob, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp := exp4Prob_pos γ.2.1 γ.2.2 (ξ T) (exp4Est γ ξ T (history (Fin.init x) a')) j
      field_simp
    simp_rw [inner]
    refine (PMF.expect_add (f := fun a' ↦ exp4ArmEst γ ξ T (history (Fin.init x) a'))
      (g := fun _ ↦ ∑ j, x (Fin.last T) j)).trans ?_
    rw [PMF.expect_const, expect_exp4ArmEst γ ξ (Fin.init x), Fin.sum_univ_castSucc]
    rfl

/-- **One round of the potential argument for Exp4. For $K \ge 1$ arms, $N \ge 1$ experts,
$\gamma \in (0, 1]$, the advice $\zeta$ of the round, estimated cumulative rewards $S_i$ of the
experts, the arm $a$ played and its reward $r \in [0, 1]$: with the weights
$w_i = e^{\gamma S_i / K}$, the probability
$p_a = (1 - \gamma) \sum_i w_i \zeta^i_a / \sum_l w_l + \gamma / K$ that Exp4 plays $a$ and the
updated weights $w'_i = e^{\gamma (S_i + \zeta^i_a r / p_a) / K}$, the factor $1 - \gamma$ times
$\ln \sum_i w'_i - \ln \sum_i w_i$ is at most $\gamma r / K + (e - 2) (\gamma / K)^2 r / p_a$.**

Source: P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 7, proof of Theorem 7.1, in
substance. -/
theorem exp4_step [NeZero K] [NeZero N] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ζ : Fin N → PMF (Fin K)) (S : Fin N → ℝ) (a : Fin K) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - γ) * (Real.log (∑ i, Real.exp (γ / K * (S i +
        (ζ i a).toReal * (r / exp4Prob γ ζ S a)))) -
      Real.log (∑ i, Real.exp (γ / K * S i))) ≤
      γ / K * r + (Real.exp 1 - 2) * (γ / K) ^ 2 * (r / exp4Prob γ ζ S a) := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  set η := γ / K with hη
  have hη0 : 0 < η := div_pos hγ0 hK
  set p := exp4Prob γ ζ S a with hp
  have hpη : η ≤ p := exp4Prob_ge hγ1 ζ S a
  have hp0 : 0 < p := hη0.trans_le hpη
  set g := r / p with hg
  have hg0 : 0 ≤ g := div_nonneg hr0 hp0.le
  have hηg1 : η * g ≤ 1 := by
    rw [hg, ← mul_div_assoc, div_le_one hp0]
    nlinarith
  set W := ∑ i, Real.exp (η * S i) with hW
  have hW0 : 0 < W := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) univ_nonempty
  set c : Fin N → ℝ := fun i ↦ (ζ i a).toReal with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i ↦ ENNReal.toReal_nonneg
  have hc1 : ∀ i, c i ≤ 1 := fun i ↦ by
    have := PMF.coe_le_one (ζ i) a
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  set q : Fin N → ℝ := fun i ↦ Real.exp (η * S i) / W with hq
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ div_nonneg (Real.exp_pos _).le hW0.le
  have hpq : (1 - γ) * ∑ i, q i * c i ≤ p := by
    have : p = (1 - γ) * ∑ i, q i * c i + η := rfl
    linarith
  -- each weight grows by at most `1 + η c_i g + (e - 2) (η c_i g)²`
  have hexp : ∀ i, Real.exp (η * (S i + c i * g)) ≤
      Real.exp (η * S i) * (1 + η * (c i * g) + (Real.exp 1 - 2) * (η * (c i * g)) ^ 2) := by
    intro i
    rw [mul_add, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h0 : 0 ≤ η * (c i * g) := mul_nonneg hη0.le (mul_nonneg (hc0 i) hg0)
    have h1 : η * (c i * g) ≤ 1 := by nlinarith [hc0 i, hc1 i]
    simpa using Real.exp_le_one_add_add_exp_one_sub_two_mul_sq h0 h1
  have hsum : ∑ i, Real.exp (η * (S i + c i * g)) ≤
      W * (1 + ∑ i, q i * (η * (c i * g) + (Real.exp 1 - 2) * (η * (c i * g)) ^ 2)) := by
    refine (Finset.sum_le_sum fun i _ ↦ hexp i).trans (le_of_eq ?_)
    have hWq : ∀ i, W * (q i * (η * (c i * g) + (Real.exp 1 - 2) * (η * (c i * g)) ^ 2)) =
        Real.exp (η * S i) * (η * (c i * g) + (Real.exp 1 - 2) * (η * (c i * g)) ^ 2) := by
      intro i
      simp only [hq]
      field_simp
    rw [mul_add, mul_one, Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hWq i, hW,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpos : 0 < ∑ i, Real.exp (η * (S i + c i * g)) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) univ_nonempty
  set D := ∑ i, q i * (η * (c i * g) + (Real.exp 1 - 2) * (η * (c i * g)) ^ 2) with hD
  have hlog : Real.log (∑ i, Real.exp (η * (S i + c i * g))) - Real.log W ≤ D := by
    rw [← Real.log_div hpos.ne' hW0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hpos hW0)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hW0]
    linarith
  -- the two terms of `D`
  have he2 : 0 ≤ Real.exp 1 - 2 := by linarith [Real.exp_one_gt_two]
  have hD1 : (1 - γ) * ∑ i, q i * (η * (c i * g)) ≤ η * r := by
    have e : ∑ i, q i * (η * (c i * g)) = η * g * ∑ i, q i * c i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e]
    have : (1 - γ) * (η * g * ∑ i, q i * c i) = η * g * ((1 - γ) * ∑ i, q i * c i) := by ring
    rw [this]
    calc η * g * ((1 - γ) * ∑ i, q i * c i) ≤ η * g * p :=
          mul_le_mul_of_nonneg_left hpq (mul_nonneg hη0.le hg0)
      _ = η * r := by rw [hg]; field_simp
  have hD2 : (1 - γ) * ∑ i, q i * ((Real.exp 1 - 2) * (η * (c i * g)) ^ 2) ≤
      (Real.exp 1 - 2) * η ^ 2 * g := by
    have hle : ∀ i, q i * ((Real.exp 1 - 2) * (η * (c i * g)) ^ 2) ≤
        (Real.exp 1 - 2) * η ^ 2 * g ^ 2 * (q i * c i) := by
      intro i
      have : c i ^ 2 ≤ c i := by nlinarith [hc0 i, hc1 i]
      have h3 : 0 ≤ (Real.exp 1 - 2) * η ^ 2 * g ^ 2 * q i := by
        have := hq0 i
        positivity
      nlinarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ univ) ↦ hle i
    rw [← Finset.mul_sum] at hs
    have h4 : (1 - γ) * ((Real.exp 1 - 2) * η ^ 2 * g ^ 2 * ∑ i, q i * c i) ≤
        (Real.exp 1 - 2) * η ^ 2 * g ^ 2 * p := by
      have : 0 ≤ (Real.exp 1 - 2) * η ^ 2 * g ^ 2 := by positivity
      nlinarith
    have h5 : (Real.exp 1 - 2) * η ^ 2 * g ^ 2 * p ≤ (Real.exp 1 - 2) * η ^ 2 * g := by
      have hgp : g ^ 2 * p = r * g := by rw [hg]; field_simp
      have : r * g ≤ g := by nlinarith
      have h6 : 0 ≤ (Real.exp 1 - 2) * η ^ 2 := by positivity
      calc (Real.exp 1 - 2) * η ^ 2 * g ^ 2 * p = (Real.exp 1 - 2) * η ^ 2 * (r * g) := by
            rw [← hgp]; ring
        _ ≤ (Real.exp 1 - 2) * η ^ 2 * g := mul_le_mul_of_nonneg_left this h6
    have h7 : 0 ≤ 1 - γ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hs h7]
  have hDs : D = ∑ i, q i * (η * (c i * g)) +
      ∑ i, q i * ((Real.exp 1 - 2) * (η * (c i * g)) ^ 2) := by
    rw [hD, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  calc (1 - γ) * (Real.log (∑ i, Real.exp (η * (S i + c i * g))) - Real.log W)
      ≤ (1 - γ) * D := mul_le_mul_of_nonneg_left hlog (by linarith)
    _ ≤ η * r + (Real.exp 1 - 2) * η ^ 2 * g := by rw [hDs, mul_add]; linarith

-- the potential bound along one arm sequence: `(1 - γ)` times the growth of the logarithm of the
-- total weight is at most `γ / K` times the reward collected plus `(e - 2) (γ / K)²` times the
-- summed arm estimates
private theorem exp4_potential [NeZero K] [NeZero N] (γ : Set.Ioc (0 : ℝ) 1)
    (ξ : ℕ → Fin N → PMF (Fin K)) :
    ∀ {T : ℕ} (x : Fin T → Fin K → ℝ), (∀ t j, x t j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ a : Fin T → Fin K,
        (1 - (γ : ℝ)) * (Real.log (∑ i, Real.exp (γ / K * exp4Est γ ξ T (history x a) i)) -
          Real.log N) ≤
        γ / K * ∑ t, x t (a t) + (Real.exp 1 - 2) * (γ / K) ^ 2 * exp4ArmEst γ ξ T (history x a)
  | 0, x, _, a => by simp [exp4Est, exp4ArmEst]
  | T + 1, x, hx, a => by
    have IH := exp4_potential γ ξ (Fin.init x) (fun t j ↦ hx _ _) (Fin.init a)
    set S := exp4Est γ ξ T (history (Fin.init x) (Fin.init a)) with hS
    have step := exp4_step γ.2.1 γ.2.2 (ξ T) S (a (Fin.last T))
      (hx (Fin.last T) (a (Fin.last T))).1 (hx (Fin.last T) (a (Fin.last T))).2
    have hh : history x a = Fin.snoc (history (Fin.init x) (Fin.init a))
        (a (Fin.last T), x (Fin.last T) (a (Fin.last T))) := by
      conv_lhs => rw [← Fin.snoc_init_self a]
      rw [history_snoc]
    have hest : exp4Est γ ξ (T + 1) (history x a) = fun i ↦ S i +
        (ξ T i (a (Fin.last T))).toReal *
          (x (Fin.last T) (a (Fin.last T)) / exp4Prob γ (ξ T) S (a (Fin.last T))) := by
      rw [hh, exp4Est_snoc]
    have harm : exp4ArmEst γ ξ (T + 1) (history x a) =
        exp4ArmEst γ ξ T (history (Fin.init x) (Fin.init a)) +
          x (Fin.last T) (a (Fin.last T)) / exp4Prob γ (ξ T) S (a (Fin.last T)) := by
      rw [hh]
      simp only [exp4ArmEst, Fin.init_snoc, Fin.snoc_last]
      rfl
    have hT : ∑ t : Fin (T + 1), x t (a t) =
        ∑ t : Fin T, Fin.init x t (Fin.init a t) + x (Fin.last T) (a (Fin.last T)) :=
      Fin.sum_univ_castSucc _
    rw [hest, harm, hT]
    linarith

/-- **Expected regret of Exp4 when a convex combination of the experts is uniform. For $K \ge 1$
arms, $N \ge 1$ experts with advice $\xi$, numbers $\alpha_i \ge 0$ with $\sum_i \alpha_i = 1$ such
that $\sum_i \alpha_i \xi^i_j(t) = 1/K$ for every round $t$ and every arm $j$, $\gamma \in (0, 1]$
and a reward table with rewards in $[0, 1]$ over $T$ rounds: with $\tilde G_{\max}$ the best
expert's expected return and $G_{\mathrm{Exp4}}$ the return of Exp4, the regret
$R = \tilde G_{\max} - \mathbb{E}[G_{\mathrm{Exp4}}]$ satisfies
$R \le (e - 1) \gamma \tilde G_{\max} + K \ln N / \gamma$.**

Source: P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 7, Theorem 7.1 and the remark on
its hypothesis, stated there without proof, in substance. -/
theorem sup_sub_expect_exp4_le_of_sum_eq [NeZero K] [NeZero N] (γ : Set.Ioc (0 : ℝ) 1)
    (ξ : ℕ → Fin N → PMF (Fin K)) {α : Fin N → ℝ} (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (hunif : ∀ t j, ∑ i, α i * (ξ t i j).toReal = 1 / K) {T : ℕ}
    (x : Fin T → Fin K → ℝ) (hx : ∀ t j, x t j ∈ Set.Icc (0 : ℝ) 1) :
    univ.sup' univ_nonempty (fun i ↦ ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j) -
        (actionLaw (exp4 γ ξ) x).expect (fun a ↦ ∑ t, x t (a t)) ≤
      (Real.exp 1 - 1) * γ *
          univ.sup' univ_nonempty (fun i ↦ ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j) +
        K * Real.log N / γ := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hγ0 : (0 : ℝ) < γ := γ.2.1
  have hγ1 : (γ : ℝ) ≤ 1 := γ.2.2
  set η : ℝ := γ / K with hη
  have hη0 : 0 < η := div_pos hγ0 hK
  set G := univ.sup' univ_nonempty (fun i ↦ ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j) with hG
  obtain ⟨b, -, hb⟩ :=
    exists_mem_eq_sup' univ_nonempty (fun i ↦ ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j)
  set P := actionLaw (exp4 γ ξ) x with hP
  set E := P.expect (fun a ↦ ∑ t, x t (a t)) with hE
  -- the pointwise bound, with the logarithm of the total weight bounded below by expert `b`
  have hpt : ∀ a : Fin T → Fin K,
      (1 - (γ : ℝ)) * η * exp4Est γ ξ T (history x a) b + (-(1 - (γ : ℝ)) * Real.log N) ≤
        η * ∑ t, x t (a t) + (Real.exp 1 - 2) * η ^ 2 * exp4ArmEst γ ξ T (history x a) := by
    intro a
    have hpot := exp4_potential γ ξ x hx a
    have hlog : η * exp4Est γ ξ T (history x a) b ≤
        Real.log (∑ i, Real.exp (η * exp4Est γ ξ T (history x a) i)) := by
      rw [← Real.log_exp (η * _)]
      exact Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (f := fun i ↦ Real.exp (η * exp4Est γ ξ T (history x a) i))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ b))
    have : (1 - (γ : ℝ)) * (η * exp4Est γ ξ T (history x a) b - Real.log N) ≤
        (1 - (γ : ℝ)) * (Real.log (∑ i, Real.exp (η * exp4Est γ ξ T (history x a) i)) -
          Real.log N) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  -- take expectations
  have hexp := PMF.expect_le_expect (p := P) hpt
  have hl : P.expect (fun a ↦ (1 - (γ : ℝ)) * η * exp4Est γ ξ T (history x a) b +
      (-(1 - (γ : ℝ)) * Real.log N)) = (1 - (γ : ℝ)) * η * G + (-(1 - (γ : ℝ)) * Real.log N) := by
    refine (PMF.expect_add (f := fun a ↦ (1 - (γ : ℝ)) * η * exp4Est γ ξ T (history x a) b)
      (g := fun _ ↦ -(1 - (γ : ℝ)) * Real.log N)).trans ?_
    rw [PMF.expect_const, PMF.expect_const_mul, expect_exp4Est, ← hb]
  have hr : P.expect (fun a ↦ η * ∑ t, x t (a t) +
      (Real.exp 1 - 2) * η ^ 2 * exp4ArmEst γ ξ T (history x a)) =
      η * E + (Real.exp 1 - 2) * η ^ 2 * ∑ t, ∑ j, x t j := by
    have : (fun a : Fin T → Fin K ↦ η * ∑ t, x t (a t) +
        (Real.exp 1 - 2) * η ^ 2 * exp4ArmEst γ ξ T (history x a)) =
        (fun a ↦ η * ∑ t, x t (a t)) +
          fun a ↦ (Real.exp 1 - 2) * η ^ 2 * exp4ArmEst γ ξ T (history x a) := rfl
    rw [this, PMF.expect_add, PMF.expect_const_mul, PMF.expect_const_mul, expect_exp4ArmEst]
  rw [hl, hr] at hexp
  -- the sum of all rewards is `K` times the convex combination of the returns, at most `K G`
  have hsumG : ∑ t, ∑ j, x t j ≤ K * G := by
    have e : ∑ t, ∑ j, x t j = K * ∑ i, α i * ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j := by
      have e1 : ∑ i, α i * ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j =
          ∑ t : Fin T, ∑ j, (∑ i, α i * (ξ t i j).toReal) * x t j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [e1]
      simp only [hunif, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    calc ∑ i, α i * ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j ≤ ∑ i, α i * G :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (le_sup' (fun i ↦ ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j) (Finset.mem_univ i))
            (hα0 i)
      _ = G := by rw [← Finset.sum_mul, hα1, one_mul]
  have he2 : 0 ≤ Real.exp 1 - 2 := by linarith [Real.exp_one_gt_two]
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h2 : (Real.exp 1 - 2) * η ^ 2 * ∑ t, ∑ j, x t j ≤ (Real.exp 1 - 2) * η ^ 2 * (K * G) :=
    mul_le_mul_of_nonneg_left hsumG (by positivity)
  -- multiply by `K / γ`
  have key : (1 - (γ : ℝ)) * G - (1 - (γ : ℝ)) * (K * Real.log N / γ) ≤
      E + (Real.exp 1 - 2) * γ * G := by
    have h3 : (1 - (γ : ℝ)) * η * G + (-(1 - (γ : ℝ)) * Real.log N) ≤
        η * E + (Real.exp 1 - 2) * η ^ 2 * (K * G) := hexp.trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (div_pos hK hγ0).le
    rw [hη] at h4
    have e1 : (K : ℝ) / γ * ((1 - (γ : ℝ)) * (γ / K) * G + (-(1 - (γ : ℝ)) * Real.log N)) =
        (1 - (γ : ℝ)) * G - (1 - (γ : ℝ)) * (K * Real.log N / γ) := by
      field_simp
      ring
    have e2 : (K : ℝ) / γ * (γ / K * E + (Real.exp 1 - 2) * (γ / K) ^ 2 * (K * G)) =
        E + (Real.exp 1 - 2) * γ * G := by
      field_simp
    rw [e1, e2] at h4
    exact h4
  have hc : 0 ≤ K * Real.log N / γ := div_nonneg (mul_nonneg hK.le hlogN) hγ0.le
  nlinarith

/-- **Expected regret of Exp4 against the best expert. For $K \ge 1$ arms, $N \ge 1$ experts whose
advice includes the uniform expert, $\gamma \in (0, 1]$ and a reward table with rewards in $[0, 1]$
over $T$ rounds: with $\tilde G_{\max}$ the best expert's expected return and $G_{\mathrm{Exp4}}$
the return of Exp4, the regret $R = \tilde G_{\max} - \mathbb{E}[G_{\mathrm{Exp4}}]$ satisfies
$R \le (e - 1) \gamma \tilde G_{\max} + K \ln N / \gamma$:**
$$
\tilde G_{\max} - \mathbb{E}[G_{\mathrm{Exp4}}]
\le (e - 1) \gamma \, \tilde G_{\max} + \frac{K \ln N}{\gamma},
\qquad \tilde G_{\max} = \max_i \sum_{t < T} \xi^i(t) \cdot x(t).
$$

Source: derived here, from the bound for a convex combination of the experts that is uniform
(sup_sub_expect_exp4_le_of_sum_eq). In substance P. Auer, N. Cesa-Bianchi, Y. Freund and
R. E. Schapire, *The Nonstochastic Multiarmed Bandit Problem*, SIAM Journal on Computing 32(1)
(2002), 48–77, Section 7, Theorem 7.1. -/
theorem sup_sub_expect_exp4_le [NeZero K] [NeZero N] (γ : Set.Ioc (0 : ℝ) 1)
    (ξ : ℕ → Fin N → PMF (Fin K)) (hunif : ∃ i₀, ∀ t j, (ξ t i₀ j).toReal = 1 / K) {T : ℕ}
    (x : Fin T → Fin K → ℝ) (hx : ∀ t j, x t j ∈ Set.Icc (0 : ℝ) 1) :
    univ.sup' univ_nonempty (fun i ↦ ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j) -
        (actionLaw (exp4 γ ξ) x).expect (fun a ↦ ∑ t, x t (a t)) ≤
      (Real.exp 1 - 1) * γ *
          univ.sup' univ_nonempty (fun i ↦ ∑ t : Fin T, ∑ j, (ξ t i j).toReal * x t j) +
        K * Real.log N / γ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hunif
  refine sup_sub_expect_exp4_le_of_sum_eq γ ξ (α := fun i ↦ if i = i₀ then 1 else 0)
    (fun i ↦ by split_ifs <;> norm_num) (by simp) (fun t j ↦ ?_) x hx
  simp [hi₀ t j]

end Cslib.MachineLearning.Bandit.Adversarial
