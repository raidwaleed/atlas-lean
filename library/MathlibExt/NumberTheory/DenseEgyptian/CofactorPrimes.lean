/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.PrimeNumberTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short proportional interval for cofactor primes

The prime number theorem supplies enough primes between four fifths of a large
scale and the scale itself, even with one prohibited prime removed.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Filter Topology Finset Real Asymptotics

/-- Candidate primes above `4t/5` and at most `t`, with a single excluded integer. -/
@[expose] public noncomputable def cofactorPrimes (t : ℝ) (p : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊t⌋₊ \ Nat.primesLE ⌊4 / 5 * t⌋₊).erase p

private theorem pnt_sandwich : ∀ᶠ n : ℕ in atTop,
    (99 / 100 : ℝ) * n ≤ n.primeCounting * log n ∧
    (n.primeCounting : ℝ) * log n ≤ (101 / 100 : ℝ) * n := by
  have h := MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem.isLittleO.bound
    (show 0 < (1 / 100 : ℝ) by norm_num)
  filter_upwards [h, eventually_gt_atTop (1 : ℕ)] with n he hn
  have hl := log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  change ‖(n.primeCounting : ℝ) - n / log n‖ ≤ 1 / 100 * ‖(n : ℝ) / log n‖ at he
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hl.le)] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have hlow : ((99 / 100 : ℝ) * n) / log n ≤ n.primeCounting := by
    rw [mul_div_assoc]; linarith only [h₁]
  have hhigh : (n.primeCounting : ℝ) ≤ ((101 / 100 : ℝ) * n) / log n := by
    rw [mul_div_assoc]; linarith only [h₂]
  exact ⟨(div_le_iff₀ hl).mp hlow, (le_div_iff₀ hl).mp hhigh⟩

/-- After exclusion of any one integer, there are eventually at least `t/(20 log t)` primes
in `(4t/5,t]`, uniformly in the excluded integer. -/
public theorem eventually_cofactor_primes : ∀ᶠ t : ℝ in atTop, ∀ p : ℕ,
    t / (20 * log t) ≤ ((cofactorPrimes t p).card : ℝ) := by
  have hf : Tendsto (fun t : ℝ ↦ ⌊t⌋₊) atTop atTop := tendsto_atTop.2 fun n ↦
    (eventually_ge_atTop (n : ℝ)).mono fun t h ↦ Nat.le_floor h
  have hscaled : Tendsto (fun t : ℝ ↦ 4 / 5 * t) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  filter_upwards [hf.eventually pnt_sandwich, (hf.comp hscaled).eventually pnt_sandwich,
    eventually_ge_atTop (100 : ℝ), tendsto_log_atTop.eventually_ge_atTop (20 * log 2),
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.eventually_le_const
      (by norm_num : 0 < (1 / 100 : ℝ))]
    with t hn hm ht hl htlog p
  let n := ⌊t⌋₊
  let m := ⌊4 / 5 * t⌋₊
  let P := Nat.primesLE n \ Nat.primesLE m
  have ht₀ : 0 < t := by linarith
  have hlog := log_pos (by linarith : 1 < t)
  have hn₁ : (n : ℝ) ≤ t := Nat.floor_le ht₀.le
  have hn₂ : t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm₁ : (m : ℝ) ≤ 4 / 5 * t := Nat.floor_le (by positivity)
  have hm₂ : 4 / 5 * t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnm : m ≤ n := Nat.floor_mono (by linarith : 4 / 5 * t ≤ t)
  have hcard : (P.card : ℝ) + m.primeCounting = n.primeCounting := by
    exact_mod_cast (by simpa [P, Nat.primesLE_card_eq_primeCounting] using
      card_sdiff_add_card_eq_card (Nat.primesLE_mono hnm) :
      P.card + m.primeCounting = n.primeCounting)
  have herase : (P.card : ℝ) ≤ (cofactorPrimes t p).card + 1 := by
    exact_mod_cast (show P.card ≤ (P.erase p).card + 1 by
      by_cases h : p ∈ P
      · exact (card_erase_add_one h).symm.le
      · simp [erase_eq_of_notMem h])
  have hU : log t - log 2 ≤ log (m : ℝ) := by
    rw [← log_div ht₀.ne' (by norm_num)]
    exact log_le_log (by positivity) (by linarith only [hm₂, ht])
  have hNlog := log_le_log (show 0 < (n : ℝ) by linarith) hn₁
  have hL : (99 / 100 : ℝ) * n ≤ n.primeCounting * log t := hn.1.trans
    (mul_le_mul_of_nonneg_left hNlog (Nat.cast_nonneg _))
  change (99 / 100 : ℝ) * m ≤ m.primeCounting * log m ∧
    (m.primeCounting : ℝ) * log m ≤ (101 / 100 : ℝ) * m at hm
  have hM : (m.primeCounting : ℝ) * (19 / 20 * log t) ≤ (101 / 100 : ℝ) * m :=
    (mul_le_mul_of_nonneg_left (by linarith only [hU,hl] : 19 / 20 * log t ≤ log (m : ℝ))
      (Nat.cast_nonneg _)).trans hm.2
  have hdiff := congrArg (· * log t) hcard
  have hE := mul_le_mul_of_nonneg_right herase hlog.le
  have hsmall := (div_le_iff₀ ht₀).mp htlog
  apply (div_le_iff₀ (mul_pos (by norm_num) hlog)).mpr
  linarith only [hL, hM, hdiff, hE, ht, hn₂, hm₁, hsmall]

end MathlibExt.NumberTheory.DenseEgyptian
