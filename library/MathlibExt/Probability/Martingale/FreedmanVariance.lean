/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.Freedman
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Freedman's inequality with the predictable quadratic variation inside the bound

Freedman's inequality `crossing_freedman` bounds the probability that a supermartingale on a
probability space with square-integrable jumps bounded above by $c>0$ gains at least $x\ge0$
while its predictable quadratic variation is at most a fixed $v>0$. The sum $V_n$ of conditional
second moments of the first $n$ jumps can be random, and one wants it
inside the bound. Is there a bound in terms of $V_n$ itself?

* `predictableQuadraticVariation_neg`: $-M$ and $M$ have the same predictable quadratic variation.
* `ae_predictableQuadraticVariation_le`: for an adapted real process on a filtered probability
  space with $|M_{k+1}-M_k|\le c$ almost surely for every $k$, almost surely $V_n\le nc^2$.
* `measureReal_le_sub_le`: for a supermartingale with jumps $|M_{k+1} - M_k| \le c$,
  $0 < \delta \le 1$, $L = \log(1/\delta)$ and $0 < \epsilon \le n c^2$, the gain $M_n - M_0$
  reaches $2\sqrt 2\sqrt{V_n L} + 2\sqrt{\epsilon L} + 2cL$ with probability at most
  $(\log_2(n c^2/\epsilon) + 1)\delta$.
* `measureReal_le_abs_sub_le`: for a martingale, the same bound for $|M_n - M_0|$, with the factor
  $2$.
* `measureReal_le_abs_le`: the case $M_0 = 0$.

**Reading.** With $x = n c^2/\epsilon$ and $J = \lfloor \log_2 x \rfloor \ge 1$, the levels
$v_j = \epsilon r^j$, $j \le J$, with $r = x^{1/J} \in [2, 4)$, cover $[0, n c^2]$, which holds
$V_n$ almost surely; for $x<2$ the single level $nc^2$ does. If $j$ is the first level with
$V_n\le v_j$, then $v_j\le\max(2\epsilon,4V_n)$, and the threshold is at least
$\sqrt{2v_j L}+2cL/3$. Freedman's inequality bounds this crossing at $v_j$ by $\delta$. A union
over the $J + 1 \le \log_2 x + 1$ levels, and over $M$ and $-M$, gives the bound.

## Conventions

The logarithm $\log$ is natural and $\log_2$ is `Real.logb 2`.
-/

@[expose] public section

namespace MeasureTheory.Freedman

open Real Finset

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {M : ℕ → Ω → ℝ}

/-- **The predictable quadratic variation of $-M$ is that of $M$: for a measure, a filtration and a
real process $M$, the predictable quadratic variations of $-M$ and of $M$ are equal.**

Source: derived here. -/
theorem predictableQuadraticVariation_neg :
    predictableQuadraticVariation μ ℱ (-M) = predictableQuadraticVariation μ ℱ M := by
  funext n ω
  unfold predictableQuadraticVariation
  refine sum_congr rfl fun k _ ↦ ?_
  congr 2
  funext ω'
  simp only [Pi.neg_apply]
  ring

/-- **The predictable quadratic variation of a process with bounded jumps is bounded: on a
probability space, let $M$ be a real process adapted to a filtration whose jumps satisfy
$|M_{k+1} - M_k| \le c$ almost surely for every $k$. Then for every $n$, almost surely the
predictable quadratic variation at time $n$ is at most $n c^2$.**

Source: derived here. -/
theorem ae_predictableQuadraticVariation_le [IsProbabilityMeasure μ] (hM : StronglyAdapted ℱ M)
    {c : ℝ}
    (hbd : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c) (n : ℕ) :
    ∀ᵐ ω ∂μ, predictableQuadraticVariation μ ℱ M n ω ≤ n * c ^ 2 := by
  have hk : ∀ k, ∀ᵐ ω ∂μ, (μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k]) ω ≤ c ^ 2 := by
    intro k
    have hm : StronglyMeasurable fun ω ↦ M (k + 1) ω - M k ω :=
      ((hM (k + 1)).mono (ℱ.le (k + 1))).sub ((hM k).mono (ℱ.le k))
    have hL : MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 μ :=
      MemLp.of_bound hm.aestronglyMeasurable c (by simpa [Real.norm_eq_abs] using hbd k)
    have hle : (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) ≤ᵐ[μ] fun _ ↦ c ^ 2 := by
      filter_upwards [hbd k] with ω hω
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    have h := condExp_mono (m := ℱ k) hL.integrable_sq (integrable_const (c ^ 2)) hle
    rw [condExp_const (ℱ.le k)] at h
    exact h
  filter_upwards [ae_all_iff.2 hk] with ω hω
  unfold predictableQuadraticVariation
  calc ∑ k ∈ range n, (μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k]) ω
      ≤ ∑ _k ∈ range n, c ^ 2 := sum_le_sum fun k _ ↦ hω k
    _ = n * c ^ 2 := by simp

-- One level of the peeling: the gain $\sqrt{2vL} + 2cL/3$ with the bracket at most $v$ has
-- probability at most $e^{-L}$.
private theorem measureReal_crossing_level_le [IsProbabilityMeasure μ]
    (hM : Supermartingale M ℱ μ) {c : ℝ} (hc : 0 < c)
    (hbd : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c) {v L : ℝ} (hv : 0 < v) (hL : 0 ≤ L) :
    μ.real (crossing μ ℱ M (√(2 * v * L) + 2 * c * L / 3) v) ≤ exp (-L) := by
  have h₂ : ∀ k, MemLp (M (k + 1) - M k) 2 μ := fun k ↦
    MemLp.of_bound (((hM.1 (k + 1)).mono (ℱ.le (k + 1))).sub
      ((hM.1 k).mono (ℱ.le k))).aestronglyMeasurable c
      (by simpa [Real.norm_eq_abs] using hbd k)
  have cap : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ c := fun k ↦ by
    filter_upwards [hbd k] with ω hω
    exact (le_abs_self _).trans hω
  set x := √(2 * v * L) + 2 * c * L / 3 with hx
  have hs := Real.sq_sqrt (show 0 ≤ 2 * v * L by positivity)
  have hs0 := Real.sqrt_nonneg (2 * v * L)
  have hx0 : 0 ≤ x := by positivity
  refine (crossing_freedman hM h₂ hc cap hx0 hv).trans (exp_le_exp.2 ?_)
  have hden : 0 < 2 * (v + c * x / 3) := by positivity
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden]
  have : L * (2 * (v + c * x / 3)) ≤ x ^ 2 := by
    rw [hx]
    nlinarith [mul_nonneg (mul_nonneg hc.le hL) hs0]
  exact this

-- The peeling: on the event, some level `v j`, `j ≤ J`, is crossed, when the levels cover the
-- bracket, start below `2ε` and grow by a factor at most `4`.
private theorem subset_crossing_levels {c ε L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) {n J : ℕ}
    {v : ℕ → ℝ} (hv : ∀ j, 0 ≤ v j) (hJ : n * c ^ 2 ≤ v J) (h0 : v 0 ≤ 2 * ε)
    (hstep : ∀ i < J, v (i + 1) ≤ 4 * v i) (s : Set Ω)
    (hs : s ⊆ {ω | 2 * √2 * √(predictableQuadraticVariation μ ℱ M n ω * L) + 2 * √(ε * L) +
      2 * c * L ≤ M n ω - M 0 ω}) :
    s ⊆ (⋃ j ∈ range (J + 1), crossing μ ℱ M (√(2 * v j * L) + 2 * c * L / 3) (v j)) ∪
      {ω | ¬ predictableQuadraticVariation μ ℱ M n ω ≤ n * c ^ 2} := by
  classical
  intro ω hω
  by_cases hV : predictableQuadraticVariation μ ℱ M n ω ≤ n * c ^ 2
  swap
  · exact Or.inr hV
  left
  set V := predictableQuadraticVariation μ ℱ M n ω with hVdef
  have hex : ∃ j, V ≤ v j := ⟨J, hV.trans hJ⟩
  have hjV : V ≤ v (Nat.find hex) := Nat.find_spec hex
  have hjJ : Nat.find hex ≤ J := Nat.find_min' hex (hV.trans hJ)
  have ht : 2 * √2 * √(V * L) + 2 * √(ε * L) + 2 * c * L ≤ M n ω - M 0 ω := hs hω
  have hsq : 0 ≤ √(V * L) := Real.sqrt_nonneg _
  have hse : 0 ≤ √(ε * L) := Real.sqrt_nonneg _
  have hcL : 0 ≤ c * L := mul_nonneg hc.le hL
  have h4 : 2 * c * L / 3 ≤ 2 * c * L := by nlinarith
  have hε0 : 0 ≤ ε := by linarith [hv 0]
  have hx : √(2 * v (Nat.find hex) * L) + 2 * c * L / 3 ≤ M n ω - M 0 ω := by
    rcases hfind : Nat.find hex with _ | i
    · have : √(2 * v 0 * L) ≤ 2 * √(ε * L) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (mul_nonneg hε0 hL)]
        nlinarith [mul_le_mul_of_nonneg_right h0 hL]
      have h3 : 0 ≤ 2 * √2 * √(V * L) :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) hsq
      calc √(2 * v 0 * L) + 2 * c * L / 3 ≤ 2 * √(ε * L) + 2 * c * L :=
            add_le_add this h4
        _ ≤ 2 * √2 * √(V * L) + 2 * √(ε * L) + 2 * c * L := by linarith
        _ ≤ M n ω - M 0 ω := ht
    · have hiV : v i < V := by
        have := Nat.find_min hex (show i < Nat.find hex by omega)
        exact lt_of_not_ge this
      have hiJ : i < J := by omega
      have hVL : 0 ≤ V * L := mul_nonneg ((hv i).trans hiV.le) hL
      have : √(2 * v (i + 1) * L) ≤ 2 * √2 * √(V * L) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt hVL]
        nlinarith [mul_le_mul_of_nonneg_right (hstep i hiJ) hL,
          mul_le_mul_of_nonneg_right hiV.le hL]
      linarith
  refine Set.mem_biUnion (x := Nat.find hex) (mem_range.2 (Nat.lt_succ_of_le hjJ)) ⟨n, hx, hjV⟩

/-- **Freedman's inequality with the bracket inside the bound, one-sided: on a probability space,
let $M$ be a real supermartingale for a filtration, with jumps $|M_{k+1} - M_k| \le c$ almost surely
for every $k$, and let $V_n$ be its predictable quadratic variation at time $n$. Let
$0 < \delta \le 1$, $L = \log(1/\delta)$, $0 < \epsilon \le n c^2$ and
$T = 2\sqrt 2\sqrt{V_n L} + 2\sqrt{\epsilon L} + 2cL$. Then
$\mathbb P(M_n - M_0 \ge T) \le (\log_2(n c^2/\epsilon) + 1)\delta$.**

Source: derived here, by peeling over variance levels in Freedman's inequality for a variance
budget. -/
theorem measureReal_le_sub_le [IsProbabilityMeasure μ] (hM : Supermartingale M ℱ μ) {c : ℝ}
    (hc : 0 ≤ c) (hbd : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c) {n : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hεn : ε ≤ n * c ^ 2) :
    μ.real {ω | 2 * √2 * √(predictableQuadraticVariation μ ℱ M n ω * log (1 / δ)) +
      2 * √(ε * log (1 / δ)) + 2 * c * log (1 / δ) ≤ M n ω - M 0 ω} ≤
      (logb 2 (n * c ^ 2 / ε) + 1) * δ := by
  set L := log (1 / δ) with hLdef
  have hL : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hc0 : 0 < c := by
    rcases hc.lt_or_eq with h | h
    · exact h
    · rw [← h] at hεn
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hεn
      linarith
  have hδL : exp (-L) = δ := by
    rw [hLdef, one_div, log_inv, neg_neg, exp_log hδ]
  have hnull : μ.real {ω | ¬ predictableQuadraticVariation μ ℱ M n ω ≤ n * c ^ 2} = 0 := by
    rw [Measure.real, ae_iff.1 (ae_predictableQuadraticVariation_le hM.1 hbd n),
      ENNReal.toReal_zero]
  -- The bound from levels that cover the bracket, start below `2ε` and grow by at most `4`.
  have key : ∀ (J : ℕ) (v : ℕ → ℝ), (∀ j, 0 < v j) → n * c ^ 2 ≤ v J → v 0 ≤ 2 * ε →
      (∀ i < J, v (i + 1) ≤ 4 * v i) →
      μ.real {ω | 2 * √2 * √(predictableQuadraticVariation μ ℱ M n ω * L) +
        2 * √(ε * L) + 2 * c * L ≤ M n ω - M 0 ω} ≤ (J + 1) * δ := by
    intro J v hv hJ h0 hstep
    have hsub := subset_crossing_levels (μ := μ) (ℱ := ℱ) (M := M) hc0 hL (fun j ↦ (hv j).le)
      hJ h0 hstep _ subset_rfl
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    rw [hnull, add_zero]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ j ∈ range (J + 1), μ.real (crossing μ ℱ M (√(2 * v j * L) + 2 * c * L / 3) (v j))
        ≤ ∑ _j ∈ range (J + 1), δ := sum_le_sum fun j _ ↦
          (measureReal_crossing_level_le hM hc0 hbd (hv j) hL).trans_eq hδL
      _ = (J + 1) * δ := by simp
  set x := n * c ^ 2 / ε with hxdef
  have hx1 : 1 ≤ x := by
    rw [hxdef, le_div_iff₀ hε]
    linarith
  have hlog0 : 0 ≤ logb 2 x := logb_nonneg (by norm_num) hx1
  have hnc : n * c ^ 2 = ε * x := by
    rw [hxdef]
    field_simp
  by_cases hx2 : x < 2
  · -- One level, `n c²`.
    refine (key 0 (fun _ ↦ n * c ^ 2) (fun _ ↦ by rw [hnc]; positivity) le_rfl ?_
      fun i hi ↦ absurd hi (Nat.not_lt_zero _)).trans ?_
    · rw [hnc]
      nlinarith
    · rw [Nat.cast_zero, zero_add, one_mul]
      nlinarith
  · -- The levels `ε r^j`, `j ≤ J`, with `J = ⌊log₂ x⌋` and `r = x^{1/J} ∈ [2, 4)`.
    have hx2' : 2 ≤ x := le_of_not_gt hx2
    set J := ⌊logb 2 x⌋₊ with hJdef
    have hlog1 : 1 ≤ logb 2 x := by
      rw [le_logb_iff_rpow_le (by norm_num) (by linarith), rpow_one]
      exact hx2'
    have hJ1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one]; exact hlog1)
    have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have hJle : (J : ℝ) ≤ logb 2 x := Nat.floor_le hlog0
    have hxlt : x < (2 : ℝ) ^ ((J : ℝ) + 1) :=
      (logb_lt_iff_lt_rpow (by norm_num) (by linarith)).1 (Nat.lt_floor_add_one _)
    set r := x ^ (1 / (J : ℝ)) with hrdef
    have hr0 : 0 < r := rpow_pos_of_pos (by linarith) _
    have hrJ : r ^ J = x := by
      rw [hrdef, ← rpow_natCast, ← rpow_mul (by linarith), one_div_mul_cancel (by positivity),
        rpow_one]
    have hr4 : r ≤ 4 := by
      have h1 : r ≤ ((2 : ℝ) ^ ((J : ℝ) + 1)) ^ (1 / (J : ℝ)) :=
        rpow_le_rpow (by linarith) hxlt.le (by positivity)
      have h2 : ((2 : ℝ) ^ ((J : ℝ) + 1)) ^ (1 / (J : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) := by
        rw [← rpow_mul (by norm_num)]
        refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      have h3 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num [rpow_two]
      linarith
    refine (key J (fun j ↦ ε * r ^ j) (fun j ↦ by positivity) ?_ ?_ ?_).trans ?_
    · rw [hrJ, hnc]
    · rw [pow_zero, mul_one]
      linarith
    · intro i _
      calc ε * r ^ (i + 1) = (ε * r ^ i) * r := by ring
        _ ≤ (ε * r ^ i) * 4 := mul_le_mul_of_nonneg_left hr4 (by positivity)
        _ = 4 * (ε * r ^ i) := by ring
    · nlinarith

/-- **Freedman's inequality with the bracket inside the bound: on a probability space, let $M$ be a
real martingale for a filtration, with jumps $|M_{k+1} - M_k| \le c$ almost surely for every $k$,
and let $V_n$ be its predictable quadratic variation at time $n$, the sum of the conditional
variances of its first $n$ jumps. Let $0 < \delta \le 1$, $L = \log(1/\delta)$,
$0 < \epsilon \le n c^2$ and $T = 2\sqrt 2\sqrt{V_n L} + 2\sqrt{\epsilon L} + 2cL$. Then
$\mathbb P(|M_n - M_0| \ge T) \le 2(\log_2(n c^2/\epsilon) + 1)\delta$.**

Source: derived here, from the one-sided bound for $M$ and $-M$. -/
theorem measureReal_le_abs_sub_le [IsProbabilityMeasure μ] (hM : Martingale M ℱ μ) {c : ℝ}
    (hc : 0 ≤ c) (hbd : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c) {n : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hεn : ε ≤ n * c ^ 2) :
    μ.real {ω | 2 * √2 * √(predictableQuadraticVariation μ ℱ M n ω * log (1 / δ)) +
      2 * √(ε * log (1 / δ)) + 2 * c * log (1 / δ) ≤ |M n ω - M 0 ω|} ≤
      2 * (logb 2 (n * c ^ 2 / ε) + 1) * δ := by
  have hbd' : ∀ k, ∀ᵐ ω ∂μ, |(-M) (k + 1) ω - (-M) k ω| ≤ c := fun k ↦ by
    filter_upwards [hbd k] with ω hω
    have e : (-M) (k + 1) ω - (-M) k ω = -(M (k + 1) ω - M k ω) := by
      simp only [Pi.neg_apply]
      ring
    rwa [e, abs_neg]
  have h1 := measureReal_le_sub_le hM.supermartingale hc hbd hδ hδ1 hε hεn
  have h2 := measureReal_le_sub_le hM.neg.supermartingale hc hbd' hδ hδ1 hε hεn
  rw [predictableQuadraticVariation_neg] at h2
  refine (measureReal_mono fun ω hω ↦ ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (by ring)))
  simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
  rcases le_abs'.1 hω with h | h
  · right
    linarith
  · left
    exact h

/-- **Freedman's inequality with the bracket inside the bound, for a martingale started at zero: on
a probability space, let $M$ be a real martingale for a filtration with $M_0 = 0$ and jumps
$|M_{k+1} - M_k| \le c$ almost surely for every $k$, and let $V_n$ be its predictable quadratic
variation at time $n$. Let $0 < \delta \le 1$, $L = \log(1/\delta)$, $0 < \epsilon \le n c^2$ and
$T = 2\sqrt 2\sqrt{V_n L} + 2\sqrt{\epsilon L} + 2cL$. Then
$\mathbb P(|M_n| \ge T) \le 2(\log_2(n c^2/\epsilon) + 1)\delta$.**

Source: derived here, from the bound for $|M_n - M_0|$. -/
theorem measureReal_le_abs_le [IsProbabilityMeasure μ] (hM : Martingale M ℱ μ)
    (h0 : ∀ ω, M 0 ω = 0) {c : ℝ} (hc : 0 ≤ c) (hbd : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c)
    {n : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hεn : ε ≤ n * c ^ 2) :
    μ.real {ω | 2 * √2 * √(predictableQuadraticVariation μ ℱ M n ω * log (1 / δ)) +
      2 * √(ε * log (1 / δ)) + 2 * c * log (1 / δ) ≤ |M n ω|} ≤
      2 * (logb 2 (n * c ^ 2 / ε) + 1) * δ := by
  simpa only [h0, sub_zero] using measureReal_le_abs_sub_le hM hc hbd hδ hδ1 hε hεn

end MeasureTheory.Freedman
