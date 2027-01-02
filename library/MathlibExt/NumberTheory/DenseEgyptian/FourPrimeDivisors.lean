/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting four-prime divisors of a common multiple

Distinct squarefree products give distinct four-element subsets of the prime
divisors of their common multiple. The elementary logarithmic bound suffices at
the cutoffs used here; no maximal-order asymptotic is required.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Real

/-- A squarefree natural number with exactly four distinct prime divisors. -/
@[expose] public def FourPrimeProduct (m : ℕ) : Prop := Squarefree m ∧ m.primeFactors.card = 4

private theorem primeFactors_count {t n : ℕ} (ht : 0 < t) (htn : t ≤ n ^ 2) :
    (t.primeFactors.card : ℝ) ≤ 3 * log n := by
  have hpow : (2 : ℕ) ^ t.primeFactors.card ≤ t := calc
    _ = ∏ _ ∈ t.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ t.primeFactors, p := prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ t := Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd _)
  have hle : (2 : ℝ) ^ t.primeFactors.card ≤ (n : ℝ)^2 := by exact_mod_cast hpow.trans htn
  have hlog := log_le_log (by positivity) hle
  rw [log_pow, log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have h₂ := Real.log_two_gt_d9
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t.primeFactors.card)
    (show 0 ≤ log 2 - 2 / 3 by linarith)]

/-- Among squarefree four-prime products, at most `(3 log n)^4` can divide a given
positive integer `t ≤ n²`. -/
public theorem four_prime_divisor_bound {n t : ℕ} (ht : 0 < t) (htn : t ≤ n ^ 2)
    (M : Finset ℕ) (hM : ∀ m ∈ M, FourPrimeProduct m) :
    (((M.filter (· ∣ t)).card : ℕ) : ℝ) ≤ 81 * (log n) ^ 4 := by
  have inj : (M.filter (· ∣ t)).card ≤ (t.primeFactors.powersetCard 4).card := by
    apply card_le_card_of_injOn Nat.primeFactors
    · intro m hm
      obtain ⟨hm₁,hd⟩ := mem_filter.mp hm
      exact mem_powersetCard.mpr ⟨Nat.primeFactors_mono hd ht.ne', (hM _ hm₁).2⟩
    · intro u hu v hv he
      rw [← Nat.prod_primeFactors_of_squarefree (hM _ (mem_filter.mp hu).1).1,
        ← Nat.prod_primeFactors_of_squarefree (hM _ (mem_filter.mp hv).1).1, he]
  rw [card_powersetCard] at inj
  calc
    _ ≤ (t.primeFactors.card : ℝ)^4 := by exact_mod_cast inj.trans (Nat.choose_le_pow _ _)
    _ ≤ (3 * log n)^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (primeFactors_count ht htn) 4
    _ = _ := by ring

end MathlibExt.NumberTheory.DenseEgyptian
