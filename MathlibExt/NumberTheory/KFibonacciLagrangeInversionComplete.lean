/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Binomial
public import MathlibExt.NumberTheory.FibonacciBinomialSum
public import MathlibExt.NumberTheory.KFibonacciAlternatingBinomial
public import MathlibExt.NumberTheory.KFibonacciBinomialTruncation
public import MathlibExt.NumberTheory.KFibonacciTruncatedRecurrence
public import MathlibExt.NumberTheory.GoldenRatioBinomialSeries
public import MathlibExt.NumberTheory.KFibonacciLagrangeInversionHasSumChooseDivTwoPowKFibonacciRoot
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Lagrange inversion and the `k`-Fibonacci numbers

Statements from Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1
(arXiv `2307.14763`).

For `k ≥ 2` the `k`-Fibonacci sequence `F` has `F 0 = ⋯ = F (k - 2) = 0`, `F (k - 1) = 1`
and `F (n + k) = F n + ⋯ + F (n + k - 1)`; it is characterized here by these hypotheses.
The dominant root `ρ_k` of `x ^ k = x ^ (k - 1) + ⋯ + 1` is the unique positive real root
of that equation; it is characterized here by `0 < α` and `α ^ k = ∑ i < k, α ^ i`.

The paper's binomial coefficient `binom(a, b)` (`a, b ∈ ℤ`) is the falling-factorial
quotient for `b ≥ 0`, which is `Ring.choose` over `ℤ`. Negative lower indices only occur as
`binom(a, -1)` in the first term of a sum; in every statement below that term is `0` under
the stated hypotheses, and it is written as `0` (an `if` on the summation index).
-/

namespace MetaMathlibExt

open scoped Real Topology

section LagrangeInversionHelpers

/-- The circle integral of the derivative of a function that is complex-differentiable
with continuous derivative on the circle vanishes. -/
private lemma circleIntegral_deriv_eq_zero {c : ℂ} {r : ℝ} {F F' : ℂ → ℂ}
    (hF : ∀ z ∈ Metric.sphere c |r|, HasDerivAt F (F' z) z)
    (hcont : ContinuousOn F' (Metric.sphere c |r|)) :
    ∮ z in C(c, r), F' z = 0 := by
  unfold circleIntegral
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => F (circleMap c r t))
        (deriv (circleMap c r) θ • F' (circleMap c r θ)) θ := by
    intro θ _
    have hm : circleMap c r θ ∈ Metric.sphere c |r| := circleMap_mem_sphere' c r θ
    have h1 : HasDerivAt (fun t : ℝ => F (circleMap c r t))
        (F' (circleMap c r θ) * (circleMap 0 r θ * Complex.I)) θ :=
      (hF _ hm).comp θ (hasDerivAt_circleMap c r θ)
    refine h1.congr_deriv ?_
    rw [deriv_circleMap, smul_eq_mul, mul_comm]
  have hint : IntervalIntegrable
      (fun θ : ℝ => deriv (circleMap c r) θ • F' (circleMap c r θ))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    apply ContinuousOn.intervalIntegrable
    have hcm : ContinuousOn (circleMap c r) (Set.uIcc 0 (2 * Real.pi)) :=
      (continuous_circleMap c r).continuousOn
    have hmaps : Set.MapsTo (circleMap c r) (Set.uIcc 0 (2 * Real.pi)) (Metric.sphere c |r|) :=
      fun θ _ => circleMap_mem_sphere' c r θ
    have hcd : ContinuousOn (deriv (circleMap c r)) (Set.uIcc 0 (2 * Real.pi)) := by
      have : deriv (circleMap c r) = fun θ => circleMap 0 r θ * Complex.I := by
        funext θ; exact deriv_circleMap c r θ
      rw [this]
      fun_prop
    exact hcd.smul (hcont.comp hcm hmaps)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [circleMap, Complex.exp_two_pi_mul_I]

/-- On a closed ball where `f` is analytic, there exist uniform bounds on `‖f z‖` and
`‖deriv f z‖`. -/
private lemma exists_closedBall_bounds {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) :
    ∃ r > 0, AnalyticOnNhd ℂ f (Metric.closedBall z₀ r) ∧
      ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
        (∀ z ∈ Metric.closedBall z₀ r, ‖f z‖ ≤ M) ∧
        (∀ z ∈ Metric.closedBall z₀ r, ‖deriv f z‖ ≤ L) := by
  have hev := hf.eventually_analyticAt
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r₁, hr₁, hfa⟩ := hev
  refine ⟨r₁ / 2, by positivity, ?_, ?_⟩
  · intro z hz
    apply hfa
    have hle : dist z z₀ ≤ r₁ / 2 := Metric.mem_closedBall.mp hz
    linarith
  · have hana : AnalyticOnNhd ℂ f (Metric.closedBall z₀ (r₁ / 2)) := fun z hz =>
      hfa (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith))
    have hcomp : IsCompact (Metric.closedBall z₀ (r₁ / 2)) := isCompact_closedBall z₀ (r₁ / 2)
    obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hana.continuousOn
    obtain ⟨L₀, hL₀⟩ := hcomp.exists_bound_of_continuousOn hana.deriv.continuousOn
    refine ⟨max M₀ 0, max L₀ 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
    · intro z hz; exact (hM₀ z hz).trans (le_max_left _ _)
    · intro z hz; exact (hL₀ z hz).trans (le_max_left _ _)

/-- A complex-differentiable function on `closedBall z₀ r` with `‖deriv f z‖ ≤ L` is
`L`-Lipschitz on `closedBall z₀ r`. -/
private lemma norm_sub_le_of_closedBall_deriv_le {z₀ : ℂ} {r L : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hb : ∀ z ∈ Metric.closedBall z₀ r, ‖deriv f z‖ ≤ L)
    {x y : ℂ} (hx : x ∈ Metric.closedBall z₀ r) (hy : y ∈ Metric.closedBall z₀ r) :
    ‖f x - f y‖ ≤ L * ‖x - y‖ :=
  (convex_closedBall z₀ r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hf z hz).differentiableAt) hb hy hx

end LagrangeInversionHelpers

section KFibonacciHelpers

/-- Falling factorial identity for `Ring.choose` over `ℝ`. -/
private lemma ring_choose_mul_factorial_real (a : ℤ) (j : ℕ) :
    ((Ring.choose a j : ℤ) : ℝ) * (j.factorial : ℝ) =
      ∏ i ∈ Finset.range j, ((a : ℝ) - (i : ℝ)) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose a j
  rw [← Polynomial.eval_eq_smeval, descPochhammer_eval_eq_prod_range, nsmul_eq_mul] at h
  have hR : (∏ i ∈ Finset.range j, ((a : ℝ) - (i : ℝ))) =
      (j.factorial : ℝ) * ((Ring.choose a j : ℤ) : ℝ) := by
    exact_mod_cast h
  linarith

/-- Key polynomial identity `(α - 1) * α ^ k = α ^ k - 1` for the `k`-Fibonacci root `α`. -/
private lemma kFibonacci_root_poly {k : ℕ} {α : ℝ}
    (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    α ^ (k + 1) - 2 * α ^ k + 1 = 0 := by
  have hgeom := mul_geom_sum α k
  rw [← hroot] at hgeom
  rw [pow_succ]
  linarith

/-- For `k ≥ 2`, the positive `k`-Fibonacci root satisfies `1 < α < 2`. -/
private lemma kFibonacci_root_bounds {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 0 < α)
    (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    1 < α ∧ α < 2 := by
  have hpoly := kFibonacci_root_poly hroot
  have hgt1 : 1 < α := by
    by_contra hle
    push Not at hle
    have hpow_le : α ^ k ≤ 1 := pow_le_one₀ hα.le hle
    have hsum_ge : 1 + α ≤ ∑ i ∈ Finset.range k, α ^ i := by
      have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range k := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle' := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => pow_nonneg hα.le i)
      simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hle'
      exact hle'
    linarith
  have hlt2 : α < 2 := by
    have hpos : 0 < α ^ k := pow_pos hα k
    rw [pow_succ] at hpoly
    nlinarith
  exact ⟨hgt1, hlt2⟩

/-- Denominator nonvanishing: `(k + 1) * α - 2 * k ≠ 0` for `k ≥ 2` and the positive
`k`-Fibonacci root `α`. -/
private lemma kFibonacci_denom_ne_zero {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 0 < α)
    (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    ((k : ℝ) + 1) * α - 2 * (k : ℝ) ≠ 0 := by
  have ⟨hgt1, _⟩ := kFibonacci_root_bounds hk hα hroot
  have hpoly := kFibonacci_root_poly hroot
  -- Prove directly by induction that `(k + 1) ^ (k + 1) < 2 * (2 * k) ^ k` for `k ≥ 2`,
  -- so `α = 2k / (k + 1)` cannot satisfy `α ^ k * (2 - α) = 1`.
  have hkey : ((k : ℝ) + 1) ^ (k + 1) < 2 * (2 * (k : ℝ)) ^ k := by
    have hk_nat : (k + 1) ^ (k + 1) < 2 * (2 * k) ^ k := by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h3 : ∀ t : ℕ, (t + 2) * 2 ^ t < 3 ^ (t + 1) := by
          intro t
          induction t with
          | zero => norm_num
          | succ t iht =>
            have hle : (t + 3) * 2 ≤ 3 * (t + 2) := by omega
            have h1 := Nat.mul_le_mul_right (2 ^ t) hle
            have h2 := Nat.mul_lt_mul_of_pos_left iht (by decide : 0 < 3)
            rw [pow_succ, pow_succ]
            nlinarith
        have h3m := h3 m
        have h4 : 3 * (m + 2) ≤ 4 * (m + 1) := by omega
        have hpow4 : (3 * (m + 2)) ^ (m + 1) ≤ (4 * (m + 1)) ^ (m + 1) := Nat.pow_le_pow_left h4 _
        rw [mul_pow, show 4 * (m + 1) = 2 * (2 * (m + 1)) by ring, mul_pow] at hpow4
        have h1 : (m + 2) * 3 ^ (m + 1) * (m + 2) ^ (m + 1) ≤
            (m + 2) * 2 ^ (m + 1) * (2 * (m + 1)) ^ (m + 1) := by
          have := Nat.mul_le_mul_left (m + 2) hpow4
          nlinarith
        have h2 : (m + 2) * 2 ^ (m + 1) < 2 * 3 ^ (m + 1) := by
          rw [pow_succ]
          nlinarith
        have hpos : 0 < (2 * (m + 1)) ^ (m + 1) := by positivity
        have h3' : (m + 2) * 2 ^ (m + 1) * (2 * (m + 1)) ^ (m + 1) <
            2 * 3 ^ (m + 1) * (2 * (m + 1)) ^ (m + 1) :=
          Nat.mul_lt_mul_of_pos_right h2 hpos
        have hfinal : 3 ^ (m + 1) * (m + 2) ^ (m + 2) <
            3 ^ (m + 1) * (2 * (2 * (m + 1)) ^ (m + 1)) := by
          rw [show (m + 2) ^ (m + 2) = (m + 2) * (m + 2) ^ (m + 1) by rw [pow_succ']]
          nlinarith
        exact Nat.lt_of_mul_lt_mul_left hfinal
    exact_mod_cast hk_nat
  intro hzero
  have hαeq : α = 2 * (k : ℝ) / ((k : ℝ) + 1) := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
    linarith
  have hmul : α ^ k * (2 - α) = 1 := by
    rw [pow_succ] at hpoly
    linarith
  rw [hαeq] at hmul
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2sub : 2 - 2 * (k : ℝ) / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) := by
    field_simp [hk1]
    ring
  rw [h2sub, div_pow, div_mul_div_comm, ← pow_succ, div_eq_iff (pow_ne_zero (k + 1) hk1)] at hmul
  linarith

/-- Binomial identity relating the Lagrange term `1 / (ℓ + 1) * binom(k(ℓ + 1) + ℓ - n, ℓ)`
to `binom((k + 1)(ℓ + 1) - n - 1, ℓ + 1)` and `binom((k + 1)(ℓ + 1) - n, ℓ + 1)`. -/
private lemma kFibonacci_choose_lagrange_identity (k n ℓ : ℕ) :
    ((-(n : ℝ)) / (ℓ + 1 : ℝ)) *
        ((Ring.choose ((k * (ℓ + 1) + ℓ : ℕ) - (n : ℤ)) ℓ : ℤ) : ℝ) =
      ((k : ℝ) + 1) *
          ((Ring.choose (((k + 1) * (ℓ + 1) : ℕ) + (-(n : ℤ) - 1)) (ℓ + 1) : ℤ) : ℝ) -
        (k : ℝ) *
          ((Ring.choose (((k + 1) * (ℓ + 1) : ℕ) + -(n : ℤ)) (ℓ + 1) : ℤ) : ℝ) := by
  set x : ℤ := ((k + 1) * (ℓ + 1) : ℕ) + -(n : ℤ)
  have hx_sub : ((k * (ℓ + 1) + ℓ : ℕ) - (n : ℤ)) = x - 1 := by
    dsimp [x]; ring
  have hx_pred : ((k + 1) * (ℓ + 1) : ℕ) + (-(n : ℤ) - 1) = x - 1 := by
    dsimp [x]; ring
  rw [hx_sub, hx_pred]
  have hfac : ((ℓ + 1).factorial : ℝ) ≠ 0 := by positivity
  have hl1 : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
  -- Multiply both sides by `(ℓ + 1)!` and use `ring_choose_mul_factorial_real` + Pascal!
  have hpas : Ring.choose x (ℓ + 1) = Ring.choose (x - 1) (ℓ + 1) + Ring.choose (x - 1) ℓ := by
    have h := Ring.choose_succ_succ (x - 1) ℓ
    rw [sub_add_cancel] at h
    simpa only [add_comm] using h
  have hpasR : ((Ring.choose x (ℓ + 1) : ℤ) : ℝ) =
      ((Ring.choose (x - 1) (ℓ + 1) : ℤ) : ℝ) + ((Ring.choose (x - 1) ℓ : ℤ) : ℝ) := by
    exact_mod_cast hpas
  -- Falling factorial ratio: `(ℓ + 1) * choose (x - 1) (ℓ + 1) = (x - 1 - ℓ) * choose (x - 1) ℓ`.
  have hstep : ((ℓ : ℝ) + 1) * ((Ring.choose (x - 1) (ℓ + 1) : ℤ) : ℝ) =
      (((x - 1 : ℤ) : ℝ) - (ℓ : ℝ)) * ((Ring.choose (x - 1) ℓ : ℤ) : ℝ) := by
    have h1 := ring_choose_mul_factorial_real (x - 1) (ℓ + 1)
    have h2 := ring_choose_mul_factorial_real (x - 1) ℓ
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul] at h1
    have hlf : (ℓ.factorial : ℝ) ≠ 0 := by positivity
    rw [← h2] at h1
    apply mul_right_cancel₀ hlf
    push_cast at h1 ⊢
    linarith
  have hxval : (((x - 1 : ℤ) : ℝ) - (ℓ : ℝ)) =
      ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) - (n : ℝ) - (ℓ : ℝ) - 1 := by
    dsimp [x]; push_cast; ring
  have hstep' : ((ℓ : ℝ) + 1) * ((Ring.choose (x - 1) (ℓ + 1) : ℤ) : ℝ) =
      (((k : ℝ) + 1) * ((ℓ : ℝ) + 1) - (n : ℝ) - (ℓ : ℝ) - 1) *
        ((Ring.choose (x - 1) ℓ : ℤ) : ℝ) := by
    rw [hstep, hxval]
  rw [hpasR]
  field_simp [hl1]
  linarith [hstep']

end KFibonacciHelpers

@[expose] public section

/-- **Lagrange inversion formula.** Let $f, g : \mathbb{C} \to \mathbb{C}$ be analytic at $z_0$.
There are $\varepsilon > 0$ and $\delta > 0$ such that for every $\alpha \in \mathbb{C}$ with
$|\alpha| < \delta$ the equation $w = z_0 + \alpha f(w)$ has exactly one solution $w$ with
$|w - z_0| < \varepsilon$, and for this solution the series
$\sum_{n \ge 1} \frac{\alpha^n}{n!} \frac{d^{n-1}}{dz^{n-1}} \bigl(f(z)^n g'(z)\bigr)\big|_{z=z_0}$
converges absolutely to $g(w) - g(z_0)$.

Source: Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1, Theorem 1
(`jis-2024-24.1.1-thm-1`). -/
public theorem lagrange_inversion_formula_analytic (z₀ : ℂ) (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) :
    ∃ ε > 0, ∃ δ > 0, ∀ α : ℂ, ‖α‖ < δ →
      (∃! w, w ∈ Metric.ball z₀ ε ∧ w = z₀ + α * f w) ∧
      ∀ w ∈ Metric.ball z₀ ε, w = z₀ + α * f w →
        HasSum (fun m : ℕ => α ^ (m + 1) / ((m + 1).factorial : ℂ) *
            iteratedDeriv m (fun z => f z ^ (m + 1) * deriv g z) z₀)
          (g w - g z₀) := by
  obtain ⟨rf, hrf, hfa, M, L, hM, hL, hf_bound, hdf_bound⟩ := exists_closedBall_bounds hf
  obtain ⟨rg, hrg, hga, _, _, _, _⟩ := exists_closedBall_bounds hg
  set r : ℝ := min rf rg
  have hr : 0 < r := lt_min hrf hrg
  have hsub_f : Metric.closedBall z₀ r ⊆ Metric.closedBall z₀ rf :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hsub_g : Metric.closedBall z₀ r ⊆ Metric.closedBall z₀ rg :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  have hfa_r : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r) := hfa.mono hsub_f
  have hga_r : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r) := hga.mono hsub_g
  set ε : ℝ := r / 2
  have hε : 0 < ε := by positivity
  have hεr : r = 2 * ε := by dsimp [ε]; ring
  set δ : ℝ := min (ε / (2 * (M + 1))) (1 / (2 * (L + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨ε, hε, δ, hδ, fun α hα => ?_⟩
  have hαM : ‖α‖ * M < ε / 2 := by
    have h1 : ‖α‖ < ε / (2 * (M + 1)) := lt_of_lt_of_le hα (min_le_left _ _)
    have h2 : ‖α‖ * (2 * (M + 1)) < ε := (lt_div_iff₀ (by positivity)).mp h1
    nlinarith [norm_nonneg α]
  have hαL : ‖α‖ * L < 1 / 2 := by
    have h1 : ‖α‖ < 1 / (2 * (L + 1)) := lt_of_lt_of_le hα (min_le_right _ _)
    have h2 : ‖α‖ * (2 * (L + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp h1
    nlinarith [norm_nonneg α]
  have hlip : ∀ x ∈ Metric.closedBall z₀ r, ∀ y ∈ Metric.closedBall z₀ r,
      ‖f x - f y‖ ≤ L * ‖x - y‖ := fun x hx y hy =>
    norm_sub_le_of_closedBall_deriv_le hfa_r (fun z hz => hdf_bound z (hsub_f hz)) hx hy
  have hball_sub : Metric.closedBall z₀ ε ⊆ Metric.closedBall z₀ r :=
    Metric.closedBall_subset_closedBall (by linarith)
  constructor
  · -- Existence and uniqueness via Banach fixed-point theorem on `closedBall z₀ ε`.
    let T : Metric.closedBall z₀ ε → Metric.closedBall z₀ ε := fun x =>
      ⟨z₀ + α * f x.1, by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul]
        have hf_le := hf_bound x.1 (hsub_f (hball_sub x.2))
        have := mul_le_mul_of_nonneg_left hf_le (norm_nonneg α)
        linarith⟩
    have hcontr : ContractingWith (1 / 2 : NNReal) T := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      change dist (z₀ + α * f x.1) (z₀ + α * f y.1) ≤ (1 / 2 : ℝ) * dist x.1 y.1
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : z₀ + α * f x.1 - (z₀ + α * f y.1) = α * (f x.1 - f y.1) := by ring
      rw [hsub, norm_mul]
      have hl := hlip x.1 (hball_sub x.2) y.1 (hball_sub y.2)
      have h1 := mul_le_mul_of_nonneg_left hl (norm_nonneg α)
      nlinarith [norm_nonneg (x.1 - y.1)]
    have : CompleteSpace (Metric.closedBall z₀ ε) :=
      (Metric.isClosed_closedBall (x := z₀) (ε := ε)).completeSpace_coe
    let x₀ : Metric.closedBall z₀ ε := ⟨z₀, Metric.mem_closedBall_self hε.le⟩
    obtain ⟨w, hfix, _, _⟩ := hcontr.exists_fixedPoint x₀ (by simp only [edist_dist, ne_eq,
      ENNReal.ofReal_ne_top, not_false_eq_true])
    refine ⟨w.1, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hweq : w.1 = z₀ + α * f w.1 := (congrArg Subtype.val hfix).symm
      rw [hweq, add_sub_cancel_left, norm_mul]
      have hf_le := hf_bound w.1 (hsub_f (hball_sub w.2))
      have := mul_le_mul_of_nonneg_left hf_le (norm_nonneg α)
      linarith
    · exact (congrArg Subtype.val hfix).symm
    · rintro y ⟨hy_ball, hy_eq⟩
      have hweq : w.1 = z₀ + α * f w.1 := (congrArg Subtype.val hfix).symm
      have hy_cl : y ∈ Metric.closedBall z₀ r := hball_sub (Metric.ball_subset_closedBall hy_ball)
      have hw_cl : w.1 ∈ Metric.closedBall z₀ r := hball_sub w.2
      have hdiff : y - w.1 = α * (f y - f w.1) := by
        calc
          y - w.1 = (z₀ + α * f y) - (z₀ + α * f w.1) := by rw [← hy_eq, ← hweq]
          _ = α * (f y - f w.1) := by ring
      have hn : ‖y - w.1‖ ≤ (1 / 2) * ‖y - w.1‖ := by
        have hl := hlip y hy_cl w.1 hw_cl
        calc
          ‖y - w.1‖ = ‖α‖ * ‖f y - f w.1‖ := by rw [hdiff, norm_mul]
          _ ≤ ‖α‖ * (L * ‖y - w.1‖) := mul_le_mul_of_nonneg_left hl (norm_nonneg α)
          _ = (‖α‖ * L) * ‖y - w.1‖ := by ring
          _ ≤ (1 / 2) * ‖y - w.1‖ := mul_le_mul_of_nonneg_right hαL.le (norm_nonneg _)
      have h0 : ‖y - w.1‖ = 0 := by linarith [norm_nonneg (y - w.1)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · -- Series expansion via Cauchy integral formula on `C(z₀, r)`.
    intro w hw_ball hw_eq
    have hw_r : w ∈ Metric.ball z₀ r :=
      Metric.ball_subset_ball (by linarith) hw_ball
    have hw_cl : w ∈ Metric.closedBall z₀ r := Metric.ball_subset_closedBall hw_r
    let h : ℂ → ℂ := fun z => z - z₀ - α * f z
    have hha : AnalyticOnNhd ℂ h (Metric.closedBall z₀ r) := by
      intro z hz
      exact ((analyticAt_id.sub analyticAt_const).sub
        (analyticAt_const.mul (hfa_r z hz)))
    have hhw : h w = 0 := by dsimp [h]; linear_combination hw_eq
    let q : ℂ → ℂ := dslope h w
    have hqa : AnalyticOnNhd ℂ q (Metric.closedBall z₀ r) := hha.dslope w
    have hq_fac : ∀ z, h z = (z - w) * q z := fun z => by
      have := sub_smul_dslope h w z
      rw [hhw, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hq_ne : ∀ z ∈ Metric.closedBall z₀ r, q z ≠ 0 := by
      intro z hz
      by_cases hzw : z = w
      · subst hzw
        rw [show q z = deriv h z from dslope_same h z]
        have hdh : deriv h z = 1 - α * deriv f z := by
          have hd1 : HasDerivAt (fun t => t - z₀ - α * f t) (1 - α * deriv f z) z := by
            have := ((hasDerivAt_id z).sub_const z₀).sub
              (((hfa_r z hz).differentiableAt.hasDerivAt).const_mul α)
            convert this using 1
            funext t
            simp
          exact hd1.deriv
        rw [hdh]
        intro h0
        have h1 : α * deriv f z = 1 := sub_eq_zero.mp h0 |>.symm
        have hnorm : ‖α * deriv f z‖ = 1 := by rw [h1, norm_one]
        rw [norm_mul] at hnorm
        have hle := hdf_bound z (hsub_f hz)
        have := mul_le_mul_of_nonneg_left hle (norm_nonneg α)
        linarith
      · rw [show q z = (z - w)⁻¹ • (h z - h w) from dslope_of_ne h hzw]
        rw [hhw, sub_zero, smul_eq_mul]
        apply mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hzw))
        intro h0
        have heq : z - w = α * (f z - f w) := by
          have : h z - h w = 0 := by rw [h0, hhw, sub_zero]
          dsimp [h] at this
          linear_combination this
        have hnorm : ‖z - w‖ ≤ (1 / 2) * ‖z - w‖ := by
          have hl := hlip z hz w hw_cl
          calc
            ‖z - w‖ = ‖α‖ * ‖f z - f w‖ := by rw [heq, norm_mul]
            _ ≤ ‖α‖ * (L * ‖z - w‖) := mul_le_mul_of_nonneg_left hl (norm_nonneg α)
            _ = (‖α‖ * L) * ‖z - w‖ := by ring
            _ ≤ (1 / 2) * ‖z - w‖ := mul_le_mul_of_nonneg_right hαL.le (norm_nonneg _)
        have hpos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
        linarith
    have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp [this, Complex.I_ne_zero]
    -- Step 1: Express `(2πi) • (g w - g z₀)` as a circle integral.
    have hgw : ∮ z in C(z₀, r), (z - w)⁻¹ • g z = (2 * Real.pi * Complex.I) • g w :=
      hga_r.differentiableOn.circleIntegral_sub_inv_smul hw_r
    have hgz0 : ∮ z in C(z₀, r), (z - z₀)⁻¹ • g z = (2 * Real.pi * Complex.I) • g z₀ :=
      hga_r.differentiableOn.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)
    have hq_int0 : ∮ z in C(z₀, r), g z * (deriv q z / q z) = 0 := by
      have hdiff_q : DifferentiableOn ℂ (fun z => g z * (deriv q z / q z))
          (Metric.closedBall z₀ r) := by
        intro z hz
        exact ((hga_r z hz).differentiableAt.mul
          ((hqa.deriv z hz).differentiableAt.div (hqa z hz).differentiableAt
            (hq_ne z hz))).differentiableWithinAt
      exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
        Set.countable_empty hdiff_q.continuousOn
        (fun z hz => (hdiff_q.differentiableAt
          (Metric.closedBall_mem_nhds_of_mem hz.1)))
    have hsph_sub : Metric.sphere z₀ r ⊆ Metric.closedBall z₀ r := Metric.sphere_subset_closedBall
    have hsph_abs : Metric.sphere z₀ |r| = Metric.sphere z₀ r := by rw [abs_of_pos hr]
    have hci_diff : ∮ z in C(z₀, r), (g z * (deriv h z / h z) - g z / (z - z₀)) =
        (2 * Real.pi * Complex.I) • (g w - g z₀) := by
      have hcongr : Set.EqOn (fun z => g z * (deriv h z / h z) - g z / (z - z₀))
          (fun z => ((z - w)⁻¹ • g z - (z - z₀)⁻¹ • g z) + g z * (deriv q z / q z))
          (Metric.sphere z₀ r) := by
        intro z hz
        have hz_cl : z ∈ Metric.closedBall z₀ r := hsph_sub hz
        have hzw : z - w ≠ 0 := by
          intro h0
          have h1 : z = w := sub_eq_zero.mp h0
          rw [h1, Metric.mem_sphere] at hz
          have h2 := Metric.mem_ball.mp hw_r
          linarith
        have hqz : q z ≠ 0 := hq_ne z hz_cl
        have hdh : deriv h z = q z + (z - w) * deriv q z := by
          have hd : HasDerivAt (fun t => (t - w) * q t) (1 * q z + (z - w) * deriv q z) z :=
            ((hasDerivAt_id z).sub_const w).mul (hqa z hz_cl).differentiableAt.hasDerivAt
          have hfun : h = fun t => (t - w) * q t := funext hq_fac
          rw [hfun, hd.deriv, one_mul]
        dsimp only
        rw [hq_fac z, hdh]
        simp only [smul_eq_mul]
        field_simp [hzw, hqz]
        ring
      rw [circleIntegral.integral_congr hr.le hcongr]
      have hi1 : CircleIntegrable (fun z => (z - w)⁻¹ • g z) z₀ r := by
        apply ContinuousOn.circleIntegrable hr.le
        simp only [smul_eq_mul]
        refine ContinuousOn.mul ?_ (hga_r.continuousOn.mono hsph_sub)
        refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_
        intro z hz h0
        have h1 : z = w := sub_eq_zero.mp h0
        rw [h1, Metric.mem_sphere] at hz
        linarith [Metric.mem_ball.mp hw_r]
      have hi2 : CircleIntegrable (fun z => (z - z₀)⁻¹ • g z) z₀ r := by
        apply ContinuousOn.circleIntegrable hr.le
        simp only [smul_eq_mul]
        refine ContinuousOn.mul ?_ (hga_r.continuousOn.mono hsph_sub)
        refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_
        intro z hz h0
        have h1 : z = z₀ := sub_eq_zero.mp h0
        rw [h1, Metric.mem_sphere, dist_self] at hz
        linarith
      have hi3 : CircleIntegrable (fun z => g z * (deriv q z / q z)) z₀ r := by
        apply ContinuousOn.circleIntegrable hr.le
        exact (hga_r.continuousOn.mono hsph_sub).mul
          ((hqa.deriv.continuousOn.mono hsph_sub).div (hqa.continuousOn.mono hsph_sub)
            (fun z hz => hq_ne z (hsph_sub hz)))
      have hadd_ci := circleIntegral.integral_add (hi1.sub hi2) hi3
      have hsub_ci := circleIntegral.integral_sub hi1 hi2
      simp only [Pi.sub_apply] at hadd_ci
      rw [hadd_ci, hsub_ci, hgw, hgz0, hq_int0, add_zero, smul_sub]
    -- Step 2: Expand integrand as geometric series in `u z = α * f z / (z - z₀)` on `C(z₀, r)`.
    let u : ℂ → ℂ := fun z => α * f z / (z - z₀)
    have hu_norm : ∀ z ∈ Metric.sphere z₀ r, ‖u z‖ ≤ 1 / 4 := by
      intro z hz
      have hzr : ‖z - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      dsimp [u]
      rw [norm_div, norm_mul, hzr]
      have hf_le := hf_bound z (hsub_f (hsph_sub hz))
      have h1 := mul_le_mul_of_nonneg_left hf_le (norm_nonneg α)
      rw [div_le_iff₀ hr]
      linarith
    have hu_deriv : ∀ z ∈ Metric.sphere z₀ r,
        HasDerivAt u ((α * deriv f z * (z - z₀) - α * f z) / (z - z₀) ^ 2) z := by
      intro z hz
      have hzz : z - z₀ ≠ 0 := by
        have : ‖z - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        intro h0; rw [h0, norm_zero] at this; linarith
      have hd1 : HasDerivAt (fun t => α * f t) (α * deriv f z) z :=
        ((hfa_r z (hsph_sub hz)).differentiableAt.hasDerivAt).const_mul α
      have hd2 : HasDerivAt (fun t => t - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
      have hdiv := hd1.div hd2 hzz
      convert hdiv using 1
      ring
    have hu_cont : ContinuousOn u (Metric.sphere z₀ r) := by
      refine (continuousOn_const.mul (hfa_r.continuousOn.mono hsph_sub)).div
        (continuousOn_id.sub continuousOn_const) ?_
      intro z hz h0
      have : ‖z - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [h0, norm_zero] at this; linarith
    have hdu_cont : ContinuousOn (deriv u) (Metric.sphere z₀ r) := by
      have heq : Set.EqOn (deriv u)
          (fun z => (α * deriv f z * (z - z₀) - α * f z) / (z - z₀) ^ 2)
          (Metric.sphere z₀ r) := fun z hz => (hu_deriv z hz).deriv
      refine ContinuousOn.congr ?_ heq
      refine (((continuousOn_const.mul (hfa_r.deriv.continuousOn.mono hsph_sub)).mul
        (continuousOn_id.sub continuousOn_const)).sub
        (continuousOn_const.mul (hfa_r.continuousOn.mono hsph_sub))).div
        ((continuousOn_id.sub continuousOn_const).pow 2) ?_
      intro z hz h0
      have h1 : z - z₀ = 0 := by simpa [sq] using h0
      have : ‖z - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [h1, norm_zero] at this; linarith
    have hpointwise : ∀ z ∈ Metric.sphere z₀ r,
        HasSum (fun m : ℕ => -g z * u z ^ m * deriv u z)
          (g z * (deriv h z / h z) - g z / (z - z₀)) := by
      intro z hz
      have hzz : z - z₀ ≠ 0 := by
        have : ‖z - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        intro h0; rw [h0, norm_zero] at this; linarith
      have hu_lt : ‖u z‖ < 1 := lt_of_le_of_lt (hu_norm z hz) (by norm_num)
      have h1u : 1 - u z ≠ 0 := by
        intro h0
        have : u z = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one] at hu_lt; linarith
      have hgeom := hasSum_geometric_of_norm_lt_one hu_lt
      have hmul := (hgeom.mul_left (-g z)).mul_right (deriv u z)
      have hhz : h z = (z - z₀) * (1 - u z) := by
        dsimp [h, u]; field_simp [hzz]
      have hdh : deriv h z = (1 - u z) - (z - z₀) * deriv u z := by
        have hd_h : HasDerivAt (fun t => t - z₀ - α * f t) (1 - α * deriv f z) z := by
          have := ((hasDerivAt_id z).sub_const z₀).sub
            (((hfa_r z (hsph_sub hz)).differentiableAt.hasDerivAt).const_mul α)
          convert this using 1
          funext t
          simp
        rw [show deriv h z = 1 - α * deriv f z from hd_h.deriv, (hu_deriv z hz).deriv]
        dsimp [u]
        field_simp [hzz]
        ring
      have hval : (-g z) * (1 - u z)⁻¹ * deriv u z =
          g z * (deriv h z / h z) - g z / (z - z₀) := by
        rw [hhz, hdh]
        field_simp [hzz, h1u]
        ring
      simpa only [hval, mul_assoc] using hmul
    -- Step 3: Interchange sum and circle integral via dominated convergence.
    have hcomp_sph : IsCompact (Metric.sphere z₀ r) := isCompact_sphere z₀ r
    obtain ⟨Cg, hCg⟩ := hcomp_sph.exists_bound_of_continuousOn
      (hga_r.continuousOn.mono hsph_sub)
    obtain ⟨Cu, hCu⟩ := hcomp_sph.exists_bound_of_continuousOn hdu_cont
    set C : ℝ := r * max Cg 0 * max Cu 0
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    have hhasSum_ci : HasSum
        (fun m : ℕ => ∮ z in C(z₀, r), (-g z * u z ^ m * deriv u z))
        (∮ z in C(z₀, r), (g z * (deriv h z / h z) - g z / (z - z₀))) := by
      unfold circleIntegral
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun m _ => C * (1 / 4 : ℝ) ^ m) ?_ ?_ ?_ ?_ ?_
      · intro m
        apply ContinuousOn.aestronglyMeasurable
        · have hcm : ContinuousOn (circleMap z₀ r) (Set.uIoc 0 (2 * Real.pi)) :=
            (continuous_circleMap z₀ r).continuousOn
          have hmaps : Set.MapsTo (circleMap z₀ r) (Set.uIoc 0 (2 * Real.pi))
              (Metric.sphere z₀ r) := fun θ _ => by
            rw [← hsph_abs]; exact circleMap_mem_sphere' z₀ r θ
          have hcd : ContinuousOn (deriv (circleMap z₀ r)) (Set.uIoc 0 (2 * Real.pi)) := by
            have : deriv (circleMap z₀ r) = fun θ => circleMap 0 r θ * Complex.I := by
              funext θ; exact deriv_circleMap z₀ r θ
            rw [this]; fun_prop
          have hf_m : ContinuousOn (fun z => -g z * u z ^ m * deriv u z) (Metric.sphere z₀ r) :=
            (((hga_r.continuousOn.mono hsph_sub).neg).mul (hu_cont.pow m)).mul hdu_cont
          exact hcd.smul (hf_m.comp hcm hmaps)
        · exact measurableSet_uIoc
      · intro m
        filter_upwards with θ _
        have hmem : circleMap z₀ r θ ∈ Metric.sphere z₀ r := by
          rw [← hsph_abs]; exact circleMap_mem_sphere' z₀ r θ
        rw [deriv_circleMap, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          norm_circleMap_zero, abs_of_pos hr, Complex.norm_I, mul_one, norm_neg, norm_pow]
        have hg1 : ‖g (circleMap z₀ r θ)‖ ≤ max Cg 0 := (hCg _ hmem).trans (le_max_left _ _)
        have hu1 : ‖u (circleMap z₀ r θ)‖ ^ m ≤ (1 / 4 : ℝ) ^ m :=
          pow_le_pow_left₀ (norm_nonneg _) (hu_norm _ hmem) m
        have hdu1 : ‖deriv u (circleMap z₀ r θ)‖ ≤ max Cu 0 := (hCu _ hmem).trans (le_max_left _ _)
        have hprod1 : ‖g (circleMap z₀ r θ)‖ * ‖u (circleMap z₀ r θ)‖ ^ m ≤
            max Cg 0 * (1 / 4 : ℝ) ^ m :=
          mul_le_mul hg1 hu1 (pow_nonneg (norm_nonneg _) _) (le_max_right _ _)
        have hprod2 : ‖g (circleMap z₀ r θ)‖ * ‖u (circleMap z₀ r θ)‖ ^ m *
            ‖deriv u (circleMap z₀ r θ)‖ ≤ max Cg 0 * (1 / 4 : ℝ) ^ m * max Cu 0 :=
          mul_le_mul hprod1 hdu1 (norm_nonneg _) (by positivity)
        have hprod3 := mul_le_mul_of_nonneg_left hprod2 hr.le
        calc
          r * (‖g (circleMap z₀ r θ)‖ * ‖u (circleMap z₀ r θ)‖ ^ m *
              ‖deriv u (circleMap z₀ r θ)‖) ≤
            r * (max Cg 0 * (1 / 4 : ℝ) ^ m * max Cu 0) := hprod3
          _ = C * (1 / 4 : ℝ) ^ m := by dsimp [C]; ring
      · filter_upwards with _ _
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
      · exact intervalIntegrable_const
      · filter_upwards with θ _
        have hmem : circleMap z₀ r θ ∈ Metric.sphere z₀ r := by
          rw [← hsph_abs]; exact circleMap_mem_sphere' z₀ r θ
        exact (hpointwise _ hmem).const_smul (deriv (circleMap z₀ r) θ)
    rw [hci_diff] at hhasSum_ci
    -- Step 4: Evaluate each circle integral via FTC and Cauchy's formula for `iteratedDeriv`.
    have hterm : ∀ m : ℕ,
        (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(z₀, r), (-g z * u z ^ m * deriv u z) =
          α ^ (m + 1) / ((m + 1).factorial : ℂ) *
            iteratedDeriv m (fun z => f z ^ (m + 1) * deriv g z) z₀ := by
      intro m
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      -- FTC on `F_m(z) = g z * u z ^ (m + 1) / (m + 1)`.
      have hftc : ∮ z in C(z₀, r),
          (deriv g z * u z ^ (m + 1) / ((m + 1 : ℕ) : ℂ) + g z * u z ^ m * deriv u z) = 0 := by
        apply circleIntegral_deriv_eq_zero
        · intro z hz
          rw [hsph_abs] at hz
          have hdg : HasDerivAt g (deriv g z) z :=
            (hga_r z (hsph_sub hz)).differentiableAt.hasDerivAt
          have hdu' : HasDerivAt u (deriv u z) z := by
            have := hu_deriv z hz
            rwa [← this.deriv] at this
          have hpow : HasDerivAt (fun t => u t ^ (m + 1))
              (((m + 1 : ℕ) : ℂ) * u z ^ m * deriv u z) z := by
            convert hdu'.pow (m + 1) using 1
            simp only [Nat.add_sub_cancel]
          have hmul := (hdg.mul hpow).div_const ((m + 1 : ℕ) : ℂ)
          convert hmul using 1
          field_simp [hm1]
        · rw [hsph_abs]
          have hc1 := ((hga_r.deriv.continuousOn.mono hsph_sub).mul
            (hu_cont.pow (m + 1))).div_const ((m + 1 : ℕ) : ℂ)
          exact hc1.add (((hga_r.continuousOn.mono hsph_sub).mul (hu_cont.pow m)).mul hdu_cont)
      have hi_a : CircleIntegrable
          (fun z => deriv g z * u z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) z₀ r := by
        apply ContinuousOn.circleIntegrable hr.le
        exact ((hga_r.deriv.continuousOn.mono hsph_sub).mul (hu_cont.pow (m + 1))).div_const _
      have hi_b : CircleIntegrable (fun z => g z * u z ^ m * deriv u z) z₀ r := by
        apply ContinuousOn.circleIntegrable hr.le
        exact ((hga_r.continuousOn.mono hsph_sub).mul (hu_cont.pow m)).mul hdu_cont
      have hneg_eq : ∮ z in C(z₀, r), (-g z * u z ^ m * deriv u z) =
          ∮ z in C(z₀, r), (deriv g z * u z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
        have h1 : (∮ z in C(z₀, r),
            (deriv g z * u z ^ (m + 1) / ((m + 1 : ℕ) : ℂ))) +
            (∮ z in C(z₀, r), (g z * u z ^ m * deriv u z)) = 0 := by
          rw [← circleIntegral.integral_add hi_a hi_b, hftc]
        have h2 : (fun z => -g z * u z ^ m * deriv u z) =
            fun z => (-1 : ℂ) • (g z * u z ^ m * deriv u z) := by
          funext z; simp only [smul_eq_mul]; ring
        rw [h2, circleIntegral.integral_smul]
        simp only [smul_eq_mul]
        linear_combination -h1
      rw [hneg_eq]
      have hfactor : (fun z => deriv g z * u z ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) =
          fun z => (α ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) •
            ((1 / (z - z₀) ^ (m + 1)) • (f z ^ (m + 1) * deriv g z)) := by
        funext z
        dsimp [u]
        simp only [div_pow, mul_pow]
        ring
      rw [hfactor, circleIntegral.integral_smul]
      have hdiff_F : DifferentiableOn ℂ (fun z => f z ^ (m + 1) * deriv g z)
          (Metric.closedBall z₀ r) :=
        ((hfa_r.differentiableOn).pow (m + 1)).mul (hga_r.deriv.differentiableOn)
      rw [hdiff_F.circleIntegral_one_div_sub_center_pow_smul hr m]
      simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
      field_simp [h2piI_ne, hm1]
    have hfinal := hhasSum_ci.const_smul (2 * Real.pi * Complex.I)⁻¹
    rw [inv_smul_smul₀ h2piI_ne] at hfinal
    convert hfinal using 1
    funext m
    exact (hterm m).symm

/-- **Binomial series for the powers of the dominant $k$-Fibonacci root.** Let $k \ge 2$ and let
$\rho_k > 0$ be a real number with $\rho_k^k = 1 + \rho_k + \dots + \rho_k^{k-1}$. For integers $a$
and $j \ge 0$ write $\binom{a}{j} = a(a-1)\cdots(a-j+1)/j!$. Then for every $n \ge 1$ the series
$S = \sum_{\ell \ge 0} \frac{1}{\ell+1} \binom{k(\ell+1)+\ell-n}{\ell} 2^{-(k+1)\ell}$ converges
absolutely and $\rho_k^n = 2^n - n\, 2^{n-k-1} S$.

For $n = 1$ this is the paper's series for $\rho_k$ itself.

Source: Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1, Theorem 3
(`jis-2024-24.1.1-thm-3`). -/
public theorem kFibonacci_root_pow_eq_binomial_series (k n : ℕ) (hk : 2 ≤ k)
    (hn : 1 ≤ n) (α : ℝ) (hα : 0 < α) (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    ∃ S : ℝ, HasSum (fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1) *
        ((Ring.choose ((k * (ℓ + 1) + ℓ : ℕ) - (n : ℤ)) ℓ : ℤ) : ℝ) / 2 ^ ((k + 1) * ℓ)) S ∧
      α ^ n = 2 ^ n - n * (2 : ℝ) ^ ((n : ℤ) - k - 1) * S := by
  have h1 := hasSum_choose_div_two_pow_kFibonacci_root k hk (-(n : ℤ) - 1) α hα hroot
  have h2 := hasSum_choose_div_two_pow_kFibonacci_root k hk (-(n : ℤ)) α hα hroot
  have hcomb := (h1.mul_left ((k : ℝ) + 1)).sub (h2.mul_left (k : ℝ))
  have hden : ((k : ℝ) + 1) * α - 2 * (k : ℝ) ≠ 0 := kFibonacci_denom_ne_zero hk hα hroot
  have hsum_val :
      ((k : ℝ) + 1) * ((2 : ℝ) ^ (-(n : ℤ) - 1 + 1) * α ^ (-(-(n : ℤ) - 1)) /
          (((k : ℝ) + 1) * α - 2 * (k : ℝ))) -
        (k : ℝ) * ((2 : ℝ) ^ (-(n : ℤ) + 1) * α ^ (-(-(n : ℤ))) /
          (((k : ℝ) + 1) * α - 2 * (k : ℝ))) = (α / 2) ^ n := by
    have he1 : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
    have he2 : -(-(n : ℤ) - 1) = (n : ℤ) + 1 := by omega
    have he3 : -(-(n : ℤ)) = (n : ℤ) := by omega
    rw [he1, he2, he3, zpow_add₀ hα.ne', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_one, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hden]
    field_simp [h2n]
  rw [hsum_val] at hcomb
  -- Drop the `m = 0` term (which equals `(k + 1) * 1 - k * 1 = 1`).
  have htail := (hasSum_nat_add_iff' 1).2 hcomb
  have hterm0 :
      ((k : ℝ) + 1) * (((Ring.choose (((k + 1) * 0 : ℕ) + (-(n : ℤ) - 1)) 0 : ℤ) : ℝ) /
          2 ^ ((k + 1) * 0)) -
        (k : ℝ) * (((Ring.choose (((k + 1) * 0 : ℕ) + -(n : ℤ)) 0 : ℤ) : ℝ) /
          2 ^ ((k + 1) * 0)) = 1 := by
    simp
  simp only [Finset.sum_range_one] at htail
  rw [hterm0] at htail
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set c : ℝ := -(2 : ℝ) ^ (k + 1) / (n : ℝ)
  have hscaled := htail.mul_left c
  refine ⟨c * ((α / 2) ^ n - 1), ?_, ?_⟩
  · convert hscaled using 1
    funext ℓ
    have hid := kFibonacci_choose_lagrange_identity k n ℓ
    have hpow : (2 : ℝ) ^ ((k + 1) * (ℓ + 1)) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ ((k + 1) * ℓ) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    have h2p : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have h2l : (2 : ℝ) ^ ((k + 1) * ℓ) ≠ 0 := by positivity
    have hl1 : (ℓ : ℝ) + 1 ≠ 0 := by positivity
    dsimp [c]
    rw [hpow]
    have hfac :
        ((k : ℝ) + 1) *
            (((Ring.choose (((k + 1) * (ℓ + 1) : ℕ) + (-(n : ℤ) - 1)) (ℓ + 1) : ℤ) : ℝ) /
              ((2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ ((k + 1) * ℓ))) -
          (k : ℝ) *
            (((Ring.choose (((k + 1) * (ℓ + 1) : ℕ) + -(n : ℤ)) (ℓ + 1) : ℤ) : ℝ) /
              ((2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ ((k + 1) * ℓ))) =
          (((k : ℝ) + 1) *
              ((Ring.choose (((k + 1) * (ℓ + 1) : ℕ) + (-(n : ℤ) - 1)) (ℓ + 1) : ℤ) : ℝ) -
            (k : ℝ) *
              ((Ring.choose (((k + 1) * (ℓ + 1) : ℕ) + -(n : ℤ)) (ℓ + 1) : ℤ) : ℝ)) /
            ((2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ ((k + 1) * ℓ)) := by
      ring
    have hcast1 : ((k : ℤ) + 1) * ((ℓ : ℤ) + 1) = (((k + 1) * (ℓ + 1) : ℕ) : ℤ) := by
      push_cast; ring
    have hcast2 : (k : ℤ) * ((ℓ : ℤ) + 1) + (ℓ : ℤ) = ((k * (ℓ + 1) + ℓ : ℕ) : ℤ) := by
      push_cast; ring
    rw [hcast1, hcast2, hfac, ← hid]
    field_simp [hn0, h2p, h2l, hl1]
  · dsimp [c]
    have hexp : (n : ℤ) - (k : ℤ) - 1 = (n : ℤ) + -((k + 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, zpow_natCast, div_pow]
    have h2k : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hn0, h2k, h2n]
    ring

/-- **Difference binomial series at the $k$-Fibonacci root.** Let $k \ge 2$ be a natural number
and $\rho > 0$ a real number with $\rho^k = 1 + \rho + \cdots + \rho^{k-1}$, and for an integer
$x$ and a natural number $j$ let $\binom{x}{j} = x(x-1)\cdots(x-j+1)/j!$. For every natural number
$n \ne 1$ the series below converges absolutely and
$$
2^{n-2} \sum_{\ell \ge 0} \left(\binom{(k+1)\ell - n}{\ell} - \binom{(k+1)\ell - n}{\ell - 1}\right)
2^{-(k+1)\ell} = \frac{\rho - 1}{(k+1)\rho - 2k} \rho^{n-1},
$$
where the term $\binom{(k+1)\ell - n}{\ell - 1}$ is taken to be $0$ for $\ell = 0$.

Source: Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1, Theorem 8
(`jis-2024-24.1.1-thm-8`), with `As_n^{(k)}` from equation (8). -/
public theorem hasSum_binomial_series_kFibonacci_asymptotic (k n : ℕ) (hk : 2 ≤ k)
    (hn : n ≠ 1) (α : ℝ) (hα : 0 < α) (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    HasSum (fun ℓ : ℕ => (2 : ℝ) ^ ((n : ℤ) - 2) *
        ((Ring.choose (((k + 1) * ℓ : ℕ) - (n : ℤ)) ℓ -
          (if ℓ = 0 then 0 else Ring.choose (((k + 1) * ℓ : ℕ) - (n : ℤ)) (ℓ - 1)) : ℤ) : ℝ) /
        2 ^ ((k + 1) * ℓ))
      ((α - 1) / ((k + 1) * α - 2 * k) * α ^ ((n : ℤ) - 1)) := by
  have _ := hn
  have h1 := hasSum_choose_div_two_pow_kFibonacci_root k hk (-(n : ℤ)) α hα hroot
  have h2_raw := hasSum_choose_div_two_pow_kFibonacci_root k hk ((k + 1 : ℤ) - (n : ℤ)) α hα hroot
  have h2_scaled := h2_raw.div_const ((2 : ℝ) ^ (k + 1))
  have h2_shift : HasSum
      (fun ℓ : ℕ =>
        (((if ℓ = 0 then (0 : ℤ) else Ring.choose (((k + 1) * ℓ : ℕ) - (n : ℤ)) (ℓ - 1)) : ℤ) : ℝ) /
          2 ^ ((k + 1) * ℓ))
      (((2 : ℝ) ^ (((k + 1 : ℤ) - (n : ℤ)) + 1) * α ^ (-((k + 1 : ℤ) - (n : ℤ))) /
          (((k : ℝ) + 1) * α - 2 * (k : ℝ))) / 2 ^ (k + 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ite_true, Int.cast_zero, zero_div, sub_zero]
    convert h2_scaled using 1
    funext m
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    have harg : (((k + 1) * (m + 1) : ℕ) : ℤ) - (n : ℤ) =
        (((k + 1) * m : ℕ) : ℤ) + ((k + 1 : ℤ) - (n : ℤ)) := by
      push_cast; ring
    have hpow : (2 : ℝ) ^ ((k + 1) * (m + 1)) = (2 : ℝ) ^ ((k + 1) * m) * (2 : ℝ) ^ (k + 1) := by
      rw [mul_add, mul_one, pow_add]
    rw [harg, hpow, div_div]
  have hdiff := (h1.sub h2_shift).mul_left ((2 : ℝ) ^ ((n : ℤ) - 2))
  convert hdiff using 1
  · funext ℓ
    rw [Int.cast_sub, sub_eq_add_neg (((k + 1) * ℓ : ℕ) : ℤ) (n : ℤ)]
    ring
  · have hden : ((k : ℝ) + 1) * α - 2 * (k : ℝ) ≠ 0 := kFibonacci_denom_ne_zero hk hα hroot
    have hpoly : α ^ (k + 1) - 2 * α ^ k + 1 = 0 := kFibonacci_root_poly hroot
    have hαinv : α ^ (-(k : ℤ)) = 2 - α := by
      rw [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv]
      have hmul : α ^ k * (2 - α) = 1 := by rw [pow_succ] at hpoly; linarith
      exact eq_inv_of_mul_eq_one_left (by linarith)
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have h2a : (2 : ℝ) ^ ((n : ℤ) - 2) * (2 : ℝ) ^ (-(n : ℤ) + 1) = (2 : ℝ)⁻¹ := by
      rw [← zpow_add₀ h2ne, show (n : ℤ) - 2 + (-(n : ℤ) + 1) = -1 by omega, zpow_neg_one]
    have h2b : (2 : ℝ) ^ ((n : ℤ) - 2) * (2 : ℝ) ^ (((k + 1 : ℤ) - (n : ℤ)) + 1) /
        (2 : ℝ) ^ (k + 1) = (2 : ℝ)⁻¹ := by
      rw [← zpow_add₀ h2ne, ← zpow_natCast (2 : ℝ) (k + 1), ← zpow_sub₀ h2ne,
        show (n : ℤ) - 2 + ((k + 1 : ℤ) - (n : ℤ) + 1) - ((k + 1 : ℕ) : ℤ) = -1 by omega,
        zpow_neg_one]
    have hα1 : α ^ (-(-(n : ℤ))) = α * α ^ ((n : ℤ) - 1) := by
      rw [neg_neg, ← zpow_one_add₀ hα.ne', show (1 : ℤ) + ((n : ℤ) - 1) = (n : ℤ) by omega]
    have hα2 : α ^ (-((k + 1 : ℤ) - (n : ℤ))) = α ^ (-(k : ℤ)) * α ^ ((n : ℤ) - 1) := by
      rw [← zpow_add₀ hα.ne', show -(k : ℤ) + ((n : ℤ) - 1) = -((k + 1 : ℤ) - (n : ℤ)) by omega]
    rw [hα1, hα2, hαinv]
    have hlin : (2 : ℝ) ^ ((n : ℤ) - 2) *
        ((2 : ℝ) ^ (-(n : ℤ) + 1) * (α * α ^ ((n : ℤ) - 1)) /
            (((k : ℝ) + 1) * α - 2 * (k : ℝ)) -
          (2 : ℝ) ^ (((k + 1 : ℤ) - (n : ℤ)) + 1) * ((2 - α) * α ^ ((n : ℤ) - 1)) /
            (((k : ℝ) + 1) * α - 2 * (k : ℝ)) / 2 ^ (k + 1)) =
        ((2 : ℝ) ^ ((n : ℤ) - 2) * (2 : ℝ) ^ (-(n : ℤ) + 1) * α -
          (2 : ℝ) ^ ((n : ℤ) - 2) * (2 : ℝ) ^ (((k + 1 : ℤ) - (n : ℤ)) + 1) / 2 ^ (k + 1) *
            (2 - α)) / (((k : ℝ) + 1) * α - 2 * (k : ℝ)) * α ^ ((n : ℤ) - 1) := by
      ring
    rw [hlin, h2a, h2b]
    field_simp [hden]
    ring

end

end MetaMathlibExt
