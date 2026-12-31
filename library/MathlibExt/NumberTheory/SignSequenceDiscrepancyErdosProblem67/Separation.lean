/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Two twists close to one function have nearly the same height

`close_twists_same_height_pow`: for all `Q`, `B`, `A` and `K > 0` and all large `x`, if a
`1`-bounded function is close at scale `x`, with cost at most `B`, to two twists of modulus at most
`Q` and heights `t` and `u` with `|t - u| ≤ A x ^ K`, then `|t - u| < 1`. It takes the place of the
Vinogradov–Korobov zero-free region in Lemma 4.1 of Tao, The Erdős discrepancy problem.

The two twists are close to each other. Their powers with exponent `Q!` lose the characters at the
primes above `Q`, so `p ^ (i s)` with `s = Q! (t - u)` is close to `1` on those primes up to `x`. If
`|s| ≥ 1`, this contradicts that `|ζ(1 + 1 / log x - i s)|` is much smaller than `ζ(1 + 1 / log x)`
when `|s|` is at most a power of `x` (`zeta_off_axis_pow`): for bounded `|s|` the left side is
bounded, and for the others Weyl differencing applies (`powerPhase_estimate`).

Helpers of `AIMAnalyticNumberTheoryProblem41Question1.lean` are private there, so this module
imports that file with `import all`.
-/

module

public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Phases
import all MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal

open Finset

open MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1Wanted Filter

-- At polynomial heights `T ≤ |t| ≤ A X ^ K`, `ζ` just right of `1` is far below its value at `σ`
-- (Weyl differencing `r > 8 R K` times through `powerPhase_estimate`, cut off at `X ^ (K / r)`).
private lemma large_height_ratio_pow (A R : ℝ) (hR : 0 < R) (K : ℕ) (hK : 0 < K) :
    ∃ T : ℝ, ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, T ≤ |t| → |t| ≤ A * (X : ℝ) ^ K →
      R * ‖riemannZeta (((1 + 1 / Real.log X : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ <
        ‖riemannZeta ((1 + 1 / Real.log X : ℝ) : ℂ)‖ := by
  obtain ⟨r, hr⟩ := exists_nat_gt (8 * R * K)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hr' : (0 : ℝ) < r := (by positivity : (0 : ℝ) < 8 * R * K).trans hr
  have hr₀ : 0 < r := by exact_mod_cast hr'
  have hε : 0 < 1 / (16 * R) := by positivity
  obtain ⟨T, -, hT⟩ := powerPhase_estimate r hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hT (|A| + 1) (by positivity))
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨T, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (M ^ r),
    he.eventually (eventually_ge_atTop 1),
    he.eventually (eventually_ge_atTop (8 * R * (1 + Real.log 2))),
    zeta_lower] with X hx hMX hlog hlarge hζ t ht hut
  change 1 ≤ Real.log X at hlog
  change 8 * R * (1 + Real.log 2) ≤ Real.log X at hlarge
  have hXK : M ^ r ≤ X ^ K := hMX.trans (Nat.le_self_pow hK.ne' X)
  obtain ⟨N, hN, hMN, hNX, hln⟩ := choose_cutoff hr₀ (pow_pos hx K) hXK
  have hp (L : ℕ) (hl : N ≤ L) : ∀ m ≤ L,
      ‖∑ n ∈ range m, powerPhase t (L + n)‖ ≤ 1 / (16 * R) * L := by
    refine hM L (hMN.trans hl) t ht (hut.trans ?_)
    exact mul_le_mul ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one))
      (by exact_mod_cast hNX.trans (Nat.pow_le_pow_left hl r) : (X : ℝ) ^ K ≤ (L : ℝ) ^ r)
      (by positivity) (by positivity)
  have hσ : 1 < 1 + 1 / Real.log X := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  have hσ' : 1 + 1 / Real.log X ≤ 2 := by linarith [one_div_le_self_one hlog]
  have hz := relative_zeta hσ hσ' hε hN hp
  rw [Nat.cast_pow, Real.log_pow] at hln
  have h8 : 8 * R * K * Real.log X ≤ r * Real.log X :=
    mul_le_mul_of_nonneg_right hr.le (by linarith)
  have hlr : R * ((K : ℝ) * Real.log X / r) ≤ Real.log X / 8 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hr' (by norm_num : (0 : ℝ) < 8)]
    nlinarith only [h8]
  have hls : R * (1 + Real.log N) ≤ Real.log X / 4 := by
    linarith only [hlr, hlarge, mul_le_mul_of_nonneg_left hln hR.le]
  have hnum := mul_le_mul_of_nonneg_left hz hR.le
  rw [mul_add R, ← mul_assoc R (4 * _),
    show R * (4 * (1 / (16 * R))) = 1 / 4 by field_simp; norm_num] at hnum
  linarith only [hnum, hls, hζ, hlog]

-- The same comparison for all heights `1 ≤ |t| ≤ A X ^ K`.
private lemma zeta_off_axis_pow (A C : ℝ) (K : ℕ) (hK : 0 < K) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ A * (X : ℝ) ^ K →
      C * ‖riemannZeta (((1 + 1 / Real.log X : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ <
        ‖riemannZeta ((1 + 1 / Real.log X : ℝ) : ℂ)‖ := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let R := |C| + 1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨T, hT⟩ := large_height_ratio_pow A R hR K hK
  obtain ⟨D, hD⟩ := zeta_bounded_height T
  filter_upwards [he.eventually (eventually_ge_atTop 1),
    he.eventually (eventually_ge_atTop (2 * R * D)), hT, zeta_lower]
    with X hlog hb hlarge hlower t ht htx
  change 1 ≤ Real.log X at hlog
  change 2 * R * D ≤ Real.log X at hb
  have hC : C ≤ R := (le_abs_self _).trans (le_add_of_nonneg_right (by norm_num))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) ?_
  rcases le_total T |t| with ht' | ht'
  · exact hlarge t ht' htx
  have hσ : 1 + 1 / Real.log X ∈ Set.Icc (1 : ℝ) 2 := by
    have hpos : 0 < Real.log X := by linarith
    exact ⟨le_add_of_nonneg_right (by positivity), by linarith [one_div_le_self_one hlog]⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hD _ hσ t ht ht') hR.le)
    (by linarith only [hb, hlower])

-- `n ^ {it}` is far from `1` on the primes in `(Q, X]` for all heights `1 ≤ |t| ≤ A X ^ K`.
private lemma phase_separation_pow (Q : ℕ) (A B : ℝ) (K : ℕ) (hK : 0 < K) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ A * (X : ℝ) ^ K → ∃ s : Finset Nat.Primes,
      (∀ p ∈ s, Q < (p : ℕ) ∧ (p : ℕ) ≤ X) ∧ B < ∑ p ∈ s, ‖1 - phase t p‖ ^ 2 / (p : ℝ) := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [he.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0,
    zeta_off_axis_pow A (Real.exp (4 * (B + 4 * Q + 4))) K hK] with X hlog hx hZ t ht hu
  change 1 ≤ Real.log X at hlog
  have hα : 0 < 1 / Real.log X := one_div_pos.mpr (by linarith)
  have heq : Real.exp (1 / (1 / Real.log X)) = X := by
    rw [one_div_one_div, Real.exp_log (by exact_mod_cast hx)]
  by_contra! hbad
  exact (hZ t ht hu).not_ge (zeta_ratio (by linarith : 1 < 1 + 1 / Real.log X) t _
    (phase_cost_bound hα (one_div_le_self_one hlog) heq hbad))

/- At a large scale `x`, two twists close to the same `1`-bounded function with heights at most
`A x ^ K` apart have heights within `1` of each other. -/
theorem close_twists_same_height_pow (Q : ℕ) (B A : ℝ) (K : ℕ) (hK : 0 < K) :
    ∃ X₀ : ℕ, ∀ x ≥ X₀, ∀ g : ArithmeticFunction ℂ, (∀ n, ‖g n‖ ≤ 1) → ∀ t u : ℝ,
      CloseToTwist g Q B x t → CloseToTwist g Q B x u → |t - u| ≤ A * (x : ℝ) ^ K →
        |t - u| < 1 := by
  classical
  set m := Q.factorial with hmdef
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.factorial_pos Q
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (phase_separation_pow Q (|A| * m) ((m : ℝ) ^ 2 * (8 * B)) K hK)
  refine ⟨X₀, fun x hx g hb t u ⟨q, hq, χ, hχ⟩ ⟨r, hr, ψ, hψ⟩ htu => ?_⟩
  by_contra hbad
  push Not at hbad
  have he : |(m : ℝ) * (t - u)| = m * |t - u| := by rw [abs_mul, Nat.abs_cast]
  have hup : (m : ℝ) * |t - u| ≤ |A| * m * (x : ℝ) ^ K := by
    have h1 : |t - u| ≤ |A| * (x : ℝ) ^ K :=
      htu.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
    nlinarith
  obtain ⟨s, hs, h⟩ := hX₀ x hx (m * (t - u))
    (by rw [he]; exact one_le_mul_of_one_le_of_one_le hm hbad) (by rw [he]; exact hup)
  have hcost (p : Nat.Primes) (hp : p ∈ s) : ‖1 - phase (m * (t - u)) p‖ ^ 2 / (p : ℝ) ≤
      (m : ℝ) ^ 2 * (4 * (cost g χ t p + cost g ψ u p)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_triangle g hb χ ψ t u p) (sq_nonneg _))
    rw [phase_diff, ← twist_pow hq χ t p (hs p hp).1, ← twist_pow hr ψ u p (hs p hp).1,
      ← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (unit_power_bound (twist_norm χ t p) (twist_norm ψ u p) _) _) (Nat.cast_nonneg _)
  have hsx : ∀ p ∈ s, (p : ℕ) ≤ x := fun p hp => (hs p hp).2
  have h1 : (∑ p ∈ s, cost g χ t p) ≤ B := by
    simpa only [cost, twist, mul_assoc] using hχ s hsx
  have h2 : (∑ p ∈ s, cost g ψ u p) ≤ B := by
    simpa only [cost, twist, mul_assoc] using hψ s hsx
  have hsum := h.trans_le (sum_le_sum hcost)
  rw [← mul_sum, ← mul_sum, sum_add_distrib] at hsum
  have hm2 : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hm2]

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal
