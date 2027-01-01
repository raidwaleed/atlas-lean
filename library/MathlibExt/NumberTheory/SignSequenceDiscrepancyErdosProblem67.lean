/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Erdős discrepancy problem (Erdős Problem 67)

Erdős Problem 67: if `f : ℕ → {-1, +1}` then is it true that for every `C > 0` there exist `d, m ≥
1` such that `|∑_{1 ≤ k ≤ m} f(kd)| > C`?
-/

/-
First proved by T. Tao, The Erdős discrepancy problem, Discrete Analysis 2016, Paper No. 1. This
proof is similar to his, with these changes:
- Lemma 4.1: Tao uses the Vinogradov–Korobov zero-free region. Here, for the two twists used in the
  proof, Weyl differencing helps show that their heights differ by less than `1`
  (`Separation.lean`). Comparing them at `X` and `⌊X ^ (δ / 2)⌋` then bounds the height at `X`
  (`Dichotomy.lean`).
- Section 2: Tao passes to a limit. Here the Fourier reduction keeps, for every cutoff `N`, a finite
  weighted family of phase functions (`FourierReduction.lean`), and the contradiction is drawn from
  these finite families.
- Section 3: Tao uses Theorem 1.3 of his paper The logarithmically averaged Chowla and Elliott
  conjectures for two-point correlations (not read; unverified) (Forum Math. Pi 2016). Here that
  input is proved in a weaker form, with `x` large depending on `ω` (`LogCorrelations.lean`),
  which suffices for the argument. It is derived from the averaged correlations of
  `AIMAnalyticNumberTheoryProblem41Question1.lean`, restated uniformly in the function
  (`ShortSums.lean`, `PrimeShifts.lean`), and from that file's `fluctuation_bound`, applied to
  blocks of one fixed length read cyclically (`EntropyDecrement.lean`).
- Section 4, after Lemma 4.1: Tao splits off a factor close to `1` and sets some residue classes
  aside. Here the means of `g(n) n ^ (i t)` are found in all residue classes at once, in an argument
  by contradiction along an ultrafilter over counterexamples at scales `X → ∞`
  (`PretentiousCase.lean`, `ResidueProfiles.lean`).
- Section 4, the variance bound: Tao counts the scales with `q ^ i < √H`. Here the count is over the
  `i < k` with `2 q ^ i ≤ H` (`CharacterLike.lean`).
- The last step: Tao chooses a function by a probabilistic argument. Here the weighted means over
  the finite family of three statistics are at most `3`, `3` and `12` times `C ^ 2 + 1`, while for
  each function their sum is at least `20 (C ^ 2 + 1)` (`signSequenceUnboundedDiscrepancy_holds`).
This formalisation makes no claim of independence or priority.

The theorem is `signSequenceUnboundedDiscrepancy_holds`, at the end of this file; the steps are in
the folder `SignSequenceDiscrepancyErdosProblem67`. For every cutoff `N`, `FourierReduction.lean`
turns a sign sequence with bounded sums into a finite weighted family of completely multiplicative
functions of modulus `1`, whose partial sums up to `N` are bounded in weighted mean square, by a
bound that does not depend on `N`. `Dichotomy.lean` shows that for each function of this kind three
averages of squares of partial sums and block sums have a large sum, at every large scale. It uses
`BlockMoments.lean` for functions far from all twisted Dirichlet characters, `PretentiousCase.lean`
for functions close to one of small height, and `Separation.lean` to compare the heights at two
scales. `BlockMoments.lean` rests on the correlations in `LogCorrelations.lean` (with
`ShortSums.lean`, `PrimeShifts.lean` and `EntropyDecrement.lean`), and `PretentiousCase.lean` on
`CharacterLike.lean` and `ResidueProfiles.lean`. `Phases.lean` holds the shared notions.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.FourierReduction
import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Dichotomy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #67, https://www.erdosproblems.com/67 (status PROVED).
UnsolvedMath record UM-30006708 (`EP-67`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`f` is an integer-valued function taking only the values `±1` (its value at `0` is irrelevant).
Compared with the formal-conjectures statement `ErdosProblems/67.lean` (equivalent; no code
imported).
-/

/-- Erdős Problem 67 (the Erdős discrepancy problem): for every `f : ℕ → {-1, +1}` and every
`C > 0` there are `d, m ≥ 1` with `|∑_{1 ≤ k ≤ m} f(kd)| > C`. -/
def signSequenceUnboundedDiscrepancy : Prop :=
  ∀ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) → ∀ C : ℝ, 0 < C →
    ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ C < |((∑ k ∈ Finset.Icc 1 m, f (k * d) : ℤ) : ℝ)|

open Finset MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal in
/--
Resolved true: Tao proved that every sequence `f : ℕ → {-1, +1}` has unbounded discrepancy `sup_{m,
d ≥ 1} |∑_{k ≤ m} f(kd)|`; erdosproblems.com/67 lists the problem as proved. Source: T. F. Bloom,
Erdős Problems, Problem #67, https://www.erdosproblems.com/67 (status PROVED); resolution: T. Tao,
The Erdős discrepancy problem, Discrete Anal. 2016, Paper No. 1, 29 pp., abstract of
arXiv:1509.05363: for any f : ℕ → {-1, +1} the discrepancy sup_{n, d} |∑_{j ≤ n} f(jd)| is infinite;
erdosproblems.com/67: proved by Tao, https://arxiv.org/abs/1509.05363.
-/
public theorem signSequenceUnboundedDiscrepancy_holds : signSequenceUnboundedDiscrepancy := by
  intro f hf C _
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  obtain ⟨ω, H, K, δ, hω, hH, hδ, hδ1, X₀, hlarge⟩ := phase_statistics_large (20 * (C ^ 2 + 1))
  set X := max X₀ 3 with hXdef
  have hX3 : 3 ≤ X := le_max_right _ _
  set N := X ^ K with hNdef
  set Y := ⌊(X : ℝ) ^ (δ / 2)⌋₊ with hYdef
  set M := X + N + 2 * H with hMdef
  obtain ⟨L, w, g, hw, hw1, hg, hbound⟩ := fourier_reduction f hf C hcon M
  have hc : 0 < C ^ 2 + 1 := by positivity
  have hlogω : 0 < Real.log ω := Real.log_pos (by exact_mod_cast (by omega : 1 < ω))
  have hlogX : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hYX : Y ≤ X := by
    have h1 : (Y : ℝ) ≤ (X : ℝ) ^ (δ / 2) := Nat.floor_le (by positivity)
    have h2 : (X : ℝ) ^ (δ / 2) ≤ X := by
      calc (X : ℝ) ^ (δ / 2) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X := Real.rpow_one _
    exact_mod_cast h1.trans h2
  -- The weighted mean of each window sum over the family is at most `(C ^ 2 + 1) (log ω + 1)`.
  have hwin (x : ℕ) (hx : x ≤ M) :
      (∑ i, w i * logWindow ω x (fun n => ‖psum (g i) n‖ ^ 2)) ≤
        (C ^ 2 + 1) * (Real.log ω + 1) := by
    have hswap : (∑ i, w i * logWindow ω x (fun n => ‖psum (g i) n‖ ^ 2)) =
        ∑ n ∈ Ioc (x / ω) x, (∑ i, w i * ‖psum (g i) n‖ ^ 2) / n := by
      simp only [logWindow, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    have hup : (∑ n ∈ Ioc (x / ω) x, (∑ i, w i * ‖psum (g i) n‖ ^ 2) / (n : ℝ)) ≤
        (C ^ 2 + 1) * logWindow ω x (fun _ => 1) := by
      rw [logWindow, mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hbound n ((mem_Ioc.mp hn).2.trans hx))
        (Nat.cast_nonneg n)
    rw [hswap]
    exact hup.trans (mul_le_mul_of_nonneg_left (logWindow_one_le (by omega) x) hc.le)
  -- The weighted mean of the zeta-weighted statistic is at most `4 (C ^ 2 + 1) (log X + 1)`.
  have hzeta : (∑ i, w i * zetaStat H X N (g i)) ≤ 4 * (C ^ 2 + 1) * (Real.log X + 1) := by
    have hσ : 0 < 1 / Real.log X := one_div_pos.mpr hlogX
    have hterm (H' : ℕ) (hH' : H' ∈ Ioc H (2 * H)) (n : ℕ) (hn : n ∈ Icc 1 N) :
        (∑ i, w i * ‖psum (g i) (n + H') - psum (g i) n‖ ^ 2) ≤ 4 * (C ^ 2 + 1) := by
      have h1 : n + H' ≤ M := by
        have := (mem_Ioc.mp hH').2
        have := (mem_Icc.mp hn).2
        omega
      have h2 : n ≤ M := by have := (mem_Icc.mp hn).2; omega
      have hpt (i : Fin L) : w i * ‖psum (g i) (n + H') - psum (g i) n‖ ^ 2 ≤
          2 * (w i * ‖psum (g i) (n + H')‖ ^ 2) + 2 * (w i * ‖psum (g i) n‖ ^ 2) := by
        have hsq : ‖psum (g i) (n + H') - psum (g i) n‖ ^ 2 ≤
            2 * ‖psum (g i) (n + H')‖ ^ 2 + 2 * ‖psum (g i) n‖ ^ 2 := by
          have h := pow_le_pow_left₀ (norm_nonneg _)
            (norm_sub_le (psum (g i) (n + H')) (psum (g i) n)) 2
          nlinarith [sq_nonneg (‖psum (g i) (n + H')‖ - ‖psum (g i) n‖)]
        nlinarith [hw i]
      calc (∑ i, w i * ‖psum (g i) (n + H') - psum (g i) n‖ ^ 2)
          ≤ ∑ i, (2 * (w i * ‖psum (g i) (n + H')‖ ^ 2) + 2 * (w i * ‖psum (g i) n‖ ^ 2)) :=
            sum_le_sum fun i _ => hpt i
        _ = 2 * (∑ i, w i * ‖psum (g i) (n + H')‖ ^ 2) +
            2 * (∑ i, w i * ‖psum (g i) n‖ ^ 2) := by
            rw [sum_add_distrib, mul_sum, mul_sum]
        _ ≤ 2 * (C ^ 2 + 1) + 2 * (C ^ 2 + 1) := by
            gcongr
            · exact hbound _ h1
            · exact hbound _ h2
        _ = 4 * (C ^ 2 + 1) := by ring
    have hexp : (∑ i, w i * zetaStat H X N (g i)) = (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H),
        ∑ n ∈ Icc 1 N, (∑ i, w i * ‖psum (g i) (n + H') - psum (g i) n‖ ^ 2) /
          (n : ℝ) ^ (1 + 1 / Real.log X) := by
      simp only [zetaStat, mul_sum, sum_div]
      rw [sum_comm]
      refine sum_congr rfl fun H' _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [hexp]
    have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
    have hcard : ((Ioc H (2 * H)).card : ℝ) = H := by
      rw [Nat.card_Ioc]; push_cast [show 2 * H - H = H by omega]; ring
    calc (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ∑ n ∈ Icc 1 N,
          (∑ i, w i * ‖psum (g i) (n + H') - psum (g i) n‖ ^ 2) /
            (n : ℝ) ^ (1 + 1 / Real.log X)
        ≤ (1 / (H : ℝ)) * ∑ _H' ∈ Ioc H (2 * H), ∑ n ∈ Icc 1 N,
            4 * (C ^ 2 + 1) * (1 / (n : ℝ) ^ (1 + 1 / Real.log X)) := by
          gcongr with H' hH' n hn
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hterm H' hH' n hn) (by positivity)
      _ ≤ (1 / (H : ℝ)) * ∑ _H' ∈ Ioc H (2 * H), 4 * (C ^ 2 + 1) * (1 + 1 / (1 / Real.log X)) := by
          gcongr with H' _
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_zeta_weight_le hσ N) (by positivity)
      _ = 4 * (C ^ 2 + 1) * (Real.log X + 1) := by
          rw [sum_const, nsmul_eq_mul, hcard, one_div_one_div]
          field_simp
          ring
  -- Average the pointwise lower bound over the family.
  have hlow : 20 * (C ^ 2 + 1) ≤ ∑ i, w i *
      (logWindow ω X (fun n => ‖psum (g i) n‖ ^ 2) / Real.log ω +
        logWindow ω Y (fun n => ‖psum (g i) n‖ ^ 2) / Real.log ω +
          zetaStat H X N (g i) / Real.log X) := by
    calc 20 * (C ^ 2 + 1) = ∑ i, w i * (20 * (C ^ 2 + 1)) := by rw [← sum_mul, hw1, one_mul]
      _ ≤ _ := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hlarge X (le_max_left _ _) N le_rfl (g i) (hg i)) (hw i)
  have hsplit : (∑ i, w i * (logWindow ω X (fun n => ‖psum (g i) n‖ ^ 2) / Real.log ω +
        logWindow ω Y (fun n => ‖psum (g i) n‖ ^ 2) / Real.log ω +
          zetaStat H X N (g i) / Real.log X)) =
      (∑ i, w i * logWindow ω X (fun n => ‖psum (g i) n‖ ^ 2)) / Real.log ω +
        (∑ i, w i * logWindow ω Y (fun n => ‖psum (g i) n‖ ^ 2)) / Real.log ω +
          (∑ i, w i * zetaStat H X N (g i)) / Real.log X := by
    simp only [mul_add, sum_add_distrib, sum_div]
    congr 1
    · congr 1 <;> exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  rw [hsplit] at hlow
  have h1 := hwin X (by omega)
  have h2 := hwin Y (by omega)
  have hω' : (2 : ℝ) ≤ ω := by exact_mod_cast hω
  have hlogω2 : 1 / 2 ≤ Real.log ω := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < ω)
    have : (ω : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hω'
    linarith
  have hlogX2 : 1 / 2 ≤ Real.log X := by
    have h3 : (2 : ℝ) ≤ X := by exact_mod_cast (by omega : 2 ≤ X)
    have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < X)
    have : (X : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
    linarith
  have e1 : (∑ i, w i * logWindow ω X (fun n => ‖psum (g i) n‖ ^ 2)) / Real.log ω ≤
      3 * (C ^ 2 + 1) := by
    rw [div_le_iff₀ hlogω]; nlinarith
  have e2 : (∑ i, w i * logWindow ω Y (fun n => ‖psum (g i) n‖ ^ 2)) / Real.log ω ≤
      3 * (C ^ 2 + 1) := by
    rw [div_le_iff₀ hlogω]; nlinarith
  have e3 : (∑ i, w i * zetaStat H X N (g i)) / Real.log X ≤ 12 * (C ^ 2 + 1) := by
    rw [div_le_iff₀ hlogX]; nlinarith
  linarith

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67Wanted
