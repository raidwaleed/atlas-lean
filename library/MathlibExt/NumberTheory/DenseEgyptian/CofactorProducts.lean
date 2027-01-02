/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.CofactorPrimes
public import MathlibExt.NumberTheory.DenseEgyptian.FourPrimeDivisors
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-prime products at a prescribed scale

The factors are recovered from the product as its prime-factor set, so counting
four-element subsets counts the resulting cofactors without multiplicity.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Real

/-- Products of four distinct primes in `(4t/5,t]`, excluding the prime `p` as a factor. -/
@[expose] public noncomputable def cofactorProducts (t : ℝ) (p : ℕ) : Finset ℕ :=
  ((cofactorPrimes t p).powersetCard 4).image (fun s ↦ ∏ b ∈ s, b)

private theorem prime_spec {t : ℝ} {p b : ℕ} (ht : 0 ≤ t) (h : b ∈ cofactorPrimes t p) :
    b.Prime ∧ b ≠ p ∧ 4 / 5 * t < b ∧ (b : ℝ) ≤ t := by
  obtain ⟨hne, hs⟩ := mem_erase.mp h
  obtain ⟨hu, hl⟩ := mem_sdiff.mp hs
  obtain ⟨h₁, hp⟩ := Nat.mem_primesLE.mp hu
  exact ⟨hp, hne, (Nat.floor_lt (by positivity)).mp
    (lt_of_not_ge fun hle ↦ hl (Nat.mem_primesLE.mpr ⟨hle, hp⟩)),
    (Nat.cast_le.mpr h₁).trans (Nat.floor_le ht)⟩

/-- The number of four-prime cofactors is the binomial coefficient of the prime count. -/
public theorem cofactorProducts_card {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    (cofactorProducts t p).card = (cofactorPrimes t p).card.choose 4 := by
  rw [cofactorProducts, card_image_of_injOn, card_powersetCard]
  intro u hu v hv he
  have hf {s : Finset ℕ} (hs : s ∈ (cofactorPrimes t p).powersetCard 4) :
      (∏ b ∈ s, b).primeFactors = s :=
    Nat.primeFactors_prod fun b hb ↦ (prime_spec ht ((mem_powersetCard.mp hs).1 hb)).1
  exact (hf hu).symm.trans ((congrArg Nat.primeFactors he).trans (hf hv))

/-- Every cofactor product is squarefree with four prime factors, coprime to the excluded
prime, between `(4t/5)^4` and `t^4`, and has all prime factors at most `t`. -/
public theorem cofactorProducts_spec {t : ℝ} (ht : 0 ≤ t) {p m : ℕ} (hp : p.Prime)
    (hm : m ∈ cofactorProducts t p) : FourPrimeProduct m ∧ m.Coprime p ∧
      (4 / 5 * t)^4 ≤ m ∧ (m : ℝ) ≤ t^4 ∧ ∀ b ∈ m.primeFactors, (b : ℝ) ≤ t := by
  obtain ⟨s, hs₁, rfl⟩ := mem_image.mp hm
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hs₁
  have hf := Nat.primeFactors_prod fun b hb ↦ (prime_spec ht (hs hb)).1
  have hsq := Nat.squarefree_prod_primeFactors (∏ b ∈ s, b)
  rw [hf] at hsq
  refine ⟨⟨hsq, (congrArg Finset.card hf).trans hc⟩, Nat.Coprime.prod_left fun b hb ↦
    (Nat.coprime_primes (prime_spec ht (hs hb)).1 hp).mpr (prime_spec ht (hs hb)).2.1, ?_, ?_, ?_⟩
  · have h := prod_le_prod₀ (s := s) (f := fun _ : ℕ ↦ 4 / 5 * t) (g := fun b : ℕ ↦ (b : ℝ))
      (fun _ _ ↦ by positivity) fun b hb ↦ (prime_spec ht (hs hb)).2.2.1.le
    simpa only [prod_const, hc, Nat.cast_prod] using h
  · have h := prod_le_prod₀ (s := s) (f := fun b : ℕ ↦ (b : ℝ)) (g := fun _ : ℕ ↦ t)
      (fun _ _ ↦ Nat.cast_nonneg _) fun b hb ↦ (prime_spec ht (hs hb)).2.2.2
    simpa only [prod_const, hc, Nat.cast_prod] using h
  · rw [hf]; exact fun b hb ↦ (prime_spec ht (hs hb)).2.2.2

private theorem choose_four_lower {k : ℕ} (hk : 6 ≤ k) : (k : ℝ)^4 ≤ 384 * (k.choose 4 : ℝ) := by
  have h := Nat.pow_sub_le_descFactorial k 4
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  norm_num only [Nat.factorial] at h
  have h₂ : k ≤ 2 * (k + 1 - 4) := by omega
  have he := (Nat.pow_le_pow_left h₂ 4).trans_eq (mul_pow ..)
  have hb : k ^ 4 ≤ 384 * k.choose 4 := he.trans (by omega)
  exact_mod_cast hb

/-- If at least six eligible primes are present and `t ≤ 20 L` times their number,
then the cofactor pool contains at least `t^4 / (61440000 L^4)` candidates, expressed
without division. -/
public theorem cofactorProducts_supply {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (p : ℕ)
    (hk : 6 ≤ (cofactorPrimes t p).card) (h : t ≤ 20 * L * (cofactorPrimes t p).card) :
    t ^ 4 ≤ 61440000 * L ^ 4 * ((cofactorProducts t p).card : ℝ) := by
  rw [cofactorProducts_card ht]
  have h₁ := pow_le_pow_left₀ ht h 4
  have h₂ := mul_le_mul_of_nonneg_left (choose_four_lower hk) (pow_nonneg (mul_nonneg
    (by norm_num : (0 : ℝ) ≤ 20) hL) 4)
  nlinarith only [h₁,h₂]

end MathlibExt.NumberTheory.DenseEgyptian
