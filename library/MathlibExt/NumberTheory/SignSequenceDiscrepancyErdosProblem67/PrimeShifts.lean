/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Logarithmic correlations at the distances `k p`

`prime_shifts_small`: for `δ > 0`, `C` and `k > 0` there are `Q`, `B`, `A` and `P` such that, for
every `ω > 0` and all `x` large depending on `ω`, every `1`-bounded multiplicative function `g` with
`FarFromTwists g Q B A x` has a finite set of primes `p ≤ P` not dividing `k`, with `∑ 1 / p > C`,
for each of which `|∑_{x / ω < n ≤ x} g(n) ḡ(n + k p) / n| ≤ δ (log ω + 3)`.

For fixed `ω` and large `x` the primes in `(x / ω, x]` have reciprocal sum at most `1`. So a cost
above `B + 2` for all twists of height at most `2 x` at scale `x` leaves a cost above `B` for those
of height at most `y` at every scale `y` with `x / ω < y ≤ x + 1` (`far_in_window`). At these scales
the correlations are small on average over the shifts (`averaged_shifts_uniform`), hence also over
the shifts `k p`, because in mean square few pairs of primes have the same difference; summation by
parts gives the logarithmic weights.

Helpers of `AIMAnalyticNumberTheoryProblem41Question1.lean` are private there, so this module
imports that file with `import all`.
-/

module

public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.ShortSums
import all MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal

open Finset Filter Topology
open MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1Wanted

-- The primes in `(x / ω, x]` carry reciprocal sum at most `1` once `x` is large.
private lemma window_primes_le {ω : ℕ} (hω : 0 < ω) : ∃ X₀ : ℕ, ∀ x ≥ X₀,
    ∀ s : Finset Nat.Primes, (∀ p ∈ s, x / ω < (p : ℕ) ∧ (p : ℕ) ≤ x) →
      ∑ p ∈ s, 1 / (p : ℝ) ≤ 1 := by
  obtain ⟨Y, hY⟩ := exists_nat_gt (Real.exp (4 * ω))
  refine ⟨ω * (Y + 1), fun x hx s hs => ?_⟩
  have hω' : (0 : ℝ) < ω := by exact_mod_cast hω
  set b := x / ω with hb
  have hbY : Y + 1 ≤ b := by
    rw [hb, Nat.le_div_iff_mul_le hω, mul_comm]
    exact hx
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (Nat.succ_pos Y).trans_le hbY
  have hxb : (x : ℝ) ≤ 2 * ω * b := by
    have h1 : x < ω * (b + 1) := Nat.lt_mul_div_succ x hω
    have h2 : ω * (b + 1) ≤ 2 * ω * b := by nlinarith
    exact_mod_cast h1.le.trans h2
  have hlogb : 4 * (ω : ℝ) ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le hb0]
    have h1 : (Y : ℝ) + 1 ≤ b := by exact_mod_cast hbY
    linarith
  have hlogb0 : 0 < Real.log b := by linarith
  have hterm (p : Nat.Primes) (hp : p ∈ s) :
      1 / (p : ℝ) ≤ Real.log p * (1 / (b * Real.log b)) := by
    have hp1 : (b : ℝ) < p := by exact_mod_cast (hs p hp).1
    have hp0 : (0 : ℝ) < p := hb0.trans hp1
    have h1 : Real.log b ≤ Real.log p := Real.log_le_log hb0 hp1.le
    rw [mul_one_div, div_le_div_iff₀ hp0 (by positivity), one_mul]
    nlinarith
  have hsum : ∑ p ∈ s, Real.log (p : ℝ) ≤ Chebyshev.theta x := by
    have himage : s.image (fun p : Nat.Primes => (p : ℕ)) ⊆ (Ioc 0 x).filter Nat.Prime := by
      intro n hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨p.property.pos, (hs p hp).2⟩, p.property⟩
    rw [Chebyshev.theta, Nat.floor_natCast]
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg himage
      fun n _ _ => Real.log_natCast_nonneg n)
    exact (sum_image (f := fun n : ℕ => Real.log (n : ℝ)) fun p _ q _ h => Subtype.ext h).symm
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_mul, mul_one_div, div_le_one (by positivity)]
  have h1 : Real.log 4 * x ≤ 2 * (2 * ω * b) :=
    mul_le_mul hlog4 hxb (Nat.cast_nonneg x) (by norm_num)
  nlinarith

-- Distance from twists at scale `x` passes to every scale of the window.
private lemma far_in_window {ω : ℕ} (hω : 0 < ω) : ∃ X₀ : ℕ, ∀ x ≥ X₀,
    ∀ (Q : ℕ) (B : ℝ) (g : ArithmeticFunction ℂ), (∀ n, ‖g n‖ ≤ 1) →
      FarFromTwists g Q (B + 2) 2 x → ∀ y : ℕ, x / ω < y → y ≤ x + 1 →
        FarFromTwists g Q B 1 y := by
  classical
  obtain ⟨X₀, hX₀⟩ := window_primes_le hω
  refine ⟨max X₀ 1, fun x hx Q B g hg hfar y hy hyx q hq χ t ht => ?_⟩
  have hx1 : 1 ≤ x := le_of_max_le_right hx
  have ht' : |t| ≤ 2 * (x : ℝ) := by
    have h1 : (y : ℝ) ≤ x + 1 := by exact_mod_cast hyx
    have h2 : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    linarith
  obtain ⟨s, hs, hlt⟩ := hfar q hq χ t ht'
  have hcost (p : Nat.Primes) : (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) *
      ((p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)).re) / (p : ℝ) = cost g χ t p := by
    rw [cost, twist, mul_assoc]
  simp only [hcost] at hlt ⊢
  refine ⟨s.filter fun p : Nat.Primes => (p : ℕ) ≤ y, fun p hp => (mem_filter.mp hp).2, ?_⟩
  have h2 : ∑ p ∈ s.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ y), cost g χ t p ≤ 2 := by
    have h3 := hX₀ x (le_of_max_le_left hx) (s.filter fun p : Nat.Primes => ¬ (p : ℕ) ≤ y)
      fun p hp => by
        obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
        exact ⟨hy.trans (not_le.mp hp2), hs p hp1⟩
    have h4 (p : Nat.Primes) : cost g χ t p ≤ 2 * (1 / (p : ℝ)) := by
      rw [cost, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h5 : ‖g p * twist χ t p‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (twist_norm χ t p)).trans (hg p)
      have h6 := (abs_le.mp (Complex.abs_re_le_norm (g p * twist χ t p))).1
      linarith
    refine (sum_le_sum fun p _ => h4 p).trans ?_
    rw [← mul_sum]
    linarith
  rw [← sum_filter_add_sum_filter_not s (fun p : Nat.Primes => (p : ℕ) ≤ y)] at hlt
  linarith

-- Summation by parts: a logarithmic window sum in terms of the sums over initial ranges.
private lemma window_by_parts (b : ℕ → ℂ) {a x : ℕ} (h : a ≤ x) :
    ‖∑ n ∈ Ioc a x, b n / (n : ℂ)‖ ≤ ‖∑ n ∈ range (a + 1), b n‖ / ((a + 1 : ℕ) : ℝ) +
      ‖∑ n ∈ range (x + 1), b n‖ / ((x + 1 : ℕ) : ℝ) +
      ∑ n ∈ Ioc a x, ‖∑ j ∈ range (n + 1), b j‖ / ((n + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) := by
  let S (y : ℕ) := ∑ j ∈ range y, b j
  have he : (∑ n ∈ Ioc a x, b n / (n : ℂ)) = S (x + 1) / ((x + 1 : ℕ) : ℂ) -
      S (a + 1) / ((a + 1 : ℕ) : ℂ) +
        ∑ n ∈ Ioc a x, S (n + 1) / ((n + 1 : ℕ) : ℂ) * (1 / (n : ℂ)) := by
    induction x, h using Nat.le_induction with
    | base => simp
    | succ x h ih =>
      rw [sum_Ioc_succ_top (by omega), sum_Ioc_succ_top (by omega), ih]
      have h1 : ((x + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero x
      have h2 : ((x + 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (x + 1)
      have h3 : S (x + 1 + 1) = S (x + 1) + b (x + 1) := sum_range_succ _ _
      have h4 : ((x + 1 + 1 : ℕ) : ℂ) = ((x + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
      rw [h3]
      rw [h4] at h2 ⊢
      field_simp
      ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (le_of_eq ?_)) ?_)
  · rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast, add_comm]
  · refine norm_sum_le_of_le _ fun n _ => le_of_eq ?_
    rw [norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_one]

private lemma gap_mul (k p q : ℕ) : gap (k * p) (k * q) = k * gap p q := by
  unfold gap
  rw [mul_add, Nat.mul_sub, Nat.mul_sub]

-- The sum over the shifts `k p` is bounded by the inner products of the shifted sequences.
private lemma shift_bessel_mul (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (X H : ℕ) {k : ℕ}
    (hk : 0 < k) : (∑ p ∈ initialPrimes H, shiftMass a X (k * p)) ^ 2 ≤
      X * ((∑ p ∈ initialPrimes H, ∑ q ∈ initialPrimes H, shiftMass a X (k * gap q p)) +
        (initialPrimes H).card ^ 2 * (2 * ((k * H : ℕ) : ℝ))) := by
  choose u hu hdir using fun p : Nat.Primes => orient_all (∑ n ∈ range X, pair a (k * p) n)
  let S := initialPrimes H
  let b (n : ℕ) := ∑ p ∈ S, u p * starRingEnd ℂ (a (n + k * p))
  have h₁ : (∑ p ∈ S, shiftMass a X (k * p)) ≤ ∑ n ∈ range X, ‖b n‖ := by
    calc
      _ = ∑ n ∈ range X, (a n * b n).re := by
        simp only [shiftMass, ← hdir, b, mul_sum, Complex.re_sum]
        rw [sum_comm]
        exact sum_congr rfl fun n _ => sum_congr rfl fun p _ => by rw [pair, mul_left_comm]
      _ ≤ _ := sum_le_sum fun n _ => (Complex.re_le_norm _).trans (by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ha _))
  have h₂ := sq_sum_le_card_mul_sum_sq (s := range X) (f := fun n => ‖b n‖)
  rw [card_range] at h₂
  have hn : 0 ≤ ∑ p ∈ S, shiftMass a X (k * p) := sum_nonneg fun _ _ => norm_nonneg _
  have henergy : (∑ n ∈ range X, ‖b n‖ ^ 2) ≤
      ∑ p ∈ S, ∑ q ∈ S, ‖∑ n ∈ range X, a (n + k * q) * starRingEnd ℂ (a (n + k * p))‖ := by
    refine (sum_sq_le_correlations (range X) S
      (fun n p => u p * starRingEnd ℂ (a (n + k * p)))).trans ?_
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    have hprod (n : ℕ) : u p * starRingEnd ℂ (a (n + k * p)) *
        starRingEnd ℂ (u q * starRingEnd ℂ (a (n + k * q))) =
          (u p * starRingEnd ℂ (u q)) * (a (n + k * q) * starRingEnd ℂ (a (n + k * p))) := by
      simp only [map_mul, starRingEnd_self_apply]
      ring
    simp only [hprod, ← mul_sum, norm_mul, Complex.norm_conj, hu, one_mul, le_refl]
  refine (pow_le_pow_left₀ hn h₁ 2).trans (h₂.trans (mul_le_mul_of_nonneg_left
    (henergy.trans ?_) (Nat.cast_nonneg X)))
  have h₃ := sum_le_sum (s := S) fun p hp => sum_le_sum (s := S) fun q hq =>
    cross_bound ha X (k * H) (k * q) (k * p)
      (Nat.mul_lt_mul_of_pos_left (mem_initial.mp hq) hk)
      (Nat.mul_lt_mul_of_pos_left (mem_initial.mp hp) hk)
  refine h₃.trans (le_of_eq ?_)
  simp only [gap_mul, sum_add_distrib, sum_const, nsmul_eq_mul, S]
  ring

-- From the average over all shifts to the average over the shifts `k p`, `p < H` prime.
private lemma prefix_shift_bound_mul (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (H X : ℕ) (hH : 0 < H)
    {k : ℕ} (hk : 0 < k) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hs : (H : ℝ) * (∑ h ∈ range H, pairsAt H h ^ 2) ≤ K * (initialPrimes H).card ^ 4)
    (hm : ∑ h ∈ range (k * H), shiftMass a X h ≤
      (δ ^ 2 / 8) ^ 2 / (K * k) * ((k * H : ℕ) : ℝ) * X)
    (hX : 2 * ((k * H : ℕ) : ℝ) ≤ δ ^ 2 / 8 * X) :
    (∑ p ∈ initialPrimes H, shiftMass a X (k * p)) ≤ (initialPrimes H).card * (δ * X / 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : ∑ h ∈ range H, shiftMass a X (k * h) ≤ (δ ^ 2 / 8) ^ 2 / K * H * X := by
    have hinj : Set.InjOn (fun h : ℕ => k * h) (range H : Set ℕ) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hk h
    have h1 : ∑ h ∈ range H, shiftMass a X (k * h) ≤ ∑ h ∈ range (k * H), shiftMass a X h := by
      rw [← sum_image (f := shiftMass a X) hinj]
      refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => norm_nonneg _
      obtain ⟨h, hh, rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hh) hk)
    refine h1.trans (hm.trans (le_of_eq ?_))
    push_cast
    field_simp
  have hu := pair_average H X hH (fun h => shiftMass a X (k * h)) (fun _ => norm_nonneg _)
    (fun h => shift_mass_le ha X (k * h)) hK (show 0 < δ ^ 2 / 8 by positivity) hs hm'
  refine le_of_sq_le_sq ((shift_bessel_mul a ha X H hk).trans ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add hu (mul_le_mul_of_nonneg_left hX
    (sq_nonneg ((initialPrimes H).card : ℝ)))) (Nat.cast_nonneg X)).trans ?_
  exact le_of_eq (by ring)

/- Uniformly over the functions far from twists, a set of primes of large harmonic mass, below a
fixed bound and prime to `k`, has small logarithmic correlations at the distances `k p`. -/
theorem prime_shifts_small {δ : ℝ} (hδ : 0 < δ) (C : ℝ) {k : ℕ} (hk : 0 < k) :
    ∃ (Q : ℕ) (B A : ℝ) (P : ℕ), ∀ ω : ℕ, 0 < ω → ∃ X₀ : ℕ, ∀ x ≥ X₀,
      ∀ g : ArithmeticFunction ℂ, g.IsMultiplicative → (∀ n, ‖g n‖ ≤ 1) →
        FarFromTwists g Q B A x → ∃ s : Finset Nat.Primes, C < (∑ p ∈ s, 1 / (p : ℝ)) ∧
          ∀ p ∈ s, ((p : ℕ) ≤ P ∧ ¬ (p : ℕ) ∣ k) ∧
            ‖∑ n ∈ Ioc (x / ω) x, g n * starRingEnd ℂ (g (n + k * p)) / (n : ℂ)‖ ≤
              δ * (Real.log ω + 3) := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨K, hK, hs⟩ := prime_difference_energy
  let η := (δ ^ 2 / 8) ^ 2 / (K * k)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (averaged_shifts_uniform hη)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp hs
  let L := max (max L₁ L₂) (k + 1)
  have hLk : k + 1 ≤ L := le_max_right _ _
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hLL₂ : L₂ ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨P, hP⟩ := big_prime_sum (2 * (C + ∑ p ∈ initialPrimes L, 1 / (p : ℝ)))
  obtain ⟨Q, B, hj⟩ := uniformGood_finset (Icc L P)
    (fun H f X => ∑ h ∈ range (k * H), shiftMass f X h ≤ η * ((k * H : ℕ) : ℝ) * X)
    (fun H hH => hL₁ (k * H) ((hLL₁.trans (mem_Icc.mp hH).1).trans (Nat.le_mul_of_pos_left H hk)))
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hj
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ((k * P : ℕ) : ℝ) / (δ ^ 2 / 8))
  refine ⟨Q, B + 2, 2, P, fun ω hω => ?_⟩
  obtain ⟨X₂, hX₂⟩ := far_in_window hω
  refine ⟨max X₂ (ω * max X₁ M), fun x hx g hm hb hfar => ?_⟩
  have hlogω : 0 ≤ Real.log ω := Real.log_nonneg (by exact_mod_cast hω)
  set a := x / ω with ha
  have haM : max X₁ M ≤ a := by
    rw [ha, Nat.le_div_iff_mul_le hω, mul_comm]
    exact le_of_max_le_right hx
  have hax : a ≤ x := Nat.div_le_self x ω
  have hgood (y : ℕ) (hy : a < y) (hyx : y ≤ x + 1) (H : ℕ) (hH : H ∈ Icc L P) :
      ∑ p ∈ initialPrimes H, shiftMass g y (k * p) ≤ (initialPrimes H).card * (δ * y / 2) := by
    obtain ⟨hHL, hHP⟩ := mem_Icc.mp hH
    refine prefix_shift_bound_mul g hb H y (by omega) hk hK hδ (hL₂ H (hLL₂.trans hHL))
      (hX₁ y ((le_max_left _ _).trans (haM.trans hy.le)) g hm hb
        (hX₂ x (le_of_max_le_left hx) Q B g hb hfar y hy hyx) H hH) ?_
    have h1 : (M : ℝ) ≤ y := by exact_mod_cast (le_max_right _ _).trans (haM.trans hy.le)
    have h2 := (div_lt_iff₀ (by positivity)).mp hM
    have h3 : ((k * H : ℕ) : ℝ) ≤ ((k * P : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left k hHP
    have h4 : (M : ℝ) * (δ ^ 2 / 8) ≤ δ ^ 2 / 8 * y := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  let F (p : Nat.Primes) : ℝ := ‖∑ n ∈ Ioc a x, pair g (k * p) n / (n : ℂ)‖
  have hF (H : ℕ) (hH : H ∈ Icc L P) :
      ∑ p ∈ initialPrimes H, F p ≤ (initialPrimes H).card * (δ * (Real.log ω + 3) / 2) := by
    let c : ℝ := (initialPrimes H).card * (δ / 2)
    have hc : 0 ≤ c := by unfold c; positivity
    have hy (y : ℕ) (hy : a < y) (hyx : y ≤ x + 1) :
        ∑ p ∈ initialPrimes H, shiftMass g y (k * p) / (y : ℝ) ≤ c := by
      rw [← sum_div, div_le_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt hy)]
      refine (hgood y hy hyx H hH).trans (le_of_eq ?_)
      unfold c
      ring
    have h1 : ∑ p ∈ initialPrimes H, F p ≤ ∑ p ∈ initialPrimes H,
        (shiftMass g (a + 1) (k * p) / ((a + 1 : ℕ) : ℝ) +
          shiftMass g (x + 1) (k * p) / ((x + 1 : ℕ) : ℝ) +
          ∑ n ∈ Ioc a x, shiftMass g (n + 1) (k * p) / ((n + 1 : ℕ) : ℝ) * (1 / (n : ℝ))) :=
      sum_le_sum fun p _ => window_by_parts (pair g (k * p)) hax
    refine h1.trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_comm]
    have h2 : ∑ n ∈ Ioc a x, ∑ p ∈ initialPrimes H,
        shiftMass g (n + 1) (k * p) / ((n + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) ≤
          c * (Real.log ω + 1) := by
      have h3 : ∑ n ∈ Ioc a x, 1 / (n : ℝ) ≤ Real.log ω + 1 := by
        simpa only [logWindow] using logWindow_one_le hω x
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hc)
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hy (n + 1) (by omega) (by omega)) (by positivity)
    refine (add_le_add (add_le_add (hy (a + 1) (by omega) (by omega))
      (hy (x + 1) (by omega) le_rfl)) h2).trans (le_of_eq ?_)
    unfold c
    ring
  obtain ⟨s, hmass, hall⟩ := large_good_set F (fun _ => norm_nonneg _)
    (show 0 < δ * (Real.log ω + 3) by positivity) hP hF
  refine ⟨s, hmass, fun p hp => ?_⟩
  obtain ⟨hl, hu, hle⟩ := hall p hp
  exact ⟨⟨hu, fun hd => by have := Nat.le_of_dvd hk hd; omega⟩, hle⟩

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal
