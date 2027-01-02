/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.CofactorProducts
public import MathlibExt.NumberTheory.DenseEgyptian.CutoffScale
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.DenseEgyptian.PrimePowerThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform supply of four-prime cofactors

The exponent 22 leaves one full power of `log x` after cubing the comparison
between the available four-element subsets and the requested deletion budget.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Filter Topology Real Finset

private theorem supply_budget {L B t : ℝ} {p : ℕ} (hL : 120 ≤ L)
    (hbig : (12288000000 : ℝ) ^ 3 ≤ L) (hB : L ^ 22 ≤ B) (ht : 0 < t) (ht₄ : t ^ 4 = B)
    (hpool : t ≤ 20 * L * (cofactorPrimes t p).card) :
    let C := ⌊200 * B^(2 / 3 : ℝ) * L^3⌋₊
    C ≤ (cofactorProducts t p).card ∧ 1000 * L^4 ≤ (C : ℝ) ∧
      100 * B^(2 / 3 : ℝ) * L^3 ≤ C := by
  let R := B^(1 / 3 : ℝ)
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  have hB₁ := (one_le_pow₀ (n := 22) hL₁).trans hB
  have hR₁ : 1 ≤ R := one_le_rpow hB₁ (by norm_num)
  have hR₃ : R ^ 3 = B := by
    simpa only [R, one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (zero_le_one.trans hB₁) (by decide : 3 ≠ 0)
  have hR₂ : R^2 = B^(2 / 3 : ℝ) := by
    dsimp [R]; rw [← rpow_mul_natCast (zero_le_one.trans hB₁)]; norm_num
  have hLB : L^2 ≤ t := (pow_le_pow_iff_left₀ (sq_nonneg L) ht.le (by decide : 4 ≠ 0)).mp (by
    rw [ht₄, ← pow_mul]; exact (pow_le_pow_right₀ hL₁ (by decide : 2*4 ≤ 22)).trans hB)
  have hk : 6 ≤ (cofactorPrimes t p).card := by
    have h6 : (6 : ℝ) ≤ (cofactorPrimes t p).card := by
      by_contra! hn
      nlinarith only [hL, hLB, hpool, mul_lt_mul_of_pos_left hn hL₀,
        mul_le_mul_of_nonneg_right hL hL₀.le]
    exact_mod_cast h6
  have hs := cofactorProducts_supply ht.le hL₀.le p hk hpool
  rw [ht₄] at hs
  have hG : 12288000000 * L^7 ≤ R := by
    apply (pow_le_pow_iff_left₀ (by positivity) (zero_le_one.trans hR₁) (by decide : 3 ≠ 0)).mp
    calc
      (12288000000 * L^7)^3 = (12288000000 : ℝ)^3 * L^21 := by ring
      _ ≤ L * L^21 := mul_le_mul_of_nonneg_right hbig (pow_nonneg hL₀.le _)
      _ = L^22 := by ring
      _ ≤ R^3 := hR₃ ▸ hB
  have hbudget : 200 * R^2 * L^3 ≤ ((cofactorProducts t p).card : ℝ) := by
    apply (mul_le_mul_iff_right₀ (show 0 < 61440000 * L^4 by positivity)).mp
    calc
      61440000 * L^4 * (200 * R^2 * L^3) = R^2 * (12288000000 * L^7) := by ring
      _ ≤ R^2 * R := mul_le_mul_of_nonneg_left hG (sq_nonneg R)
      _ = B := by rw [← hR₃]; ring
      _ ≤ _ := hs
  have hlarge : 10 * L ≤ R^2 := by
    have h₁ : L ≤ L^7 := le_self_pow₀ hL₁ (by decide)
    have h₂ : R ≤ R^2 := le_self_pow₀ hR₁ (by decide)
    linarith only [h₁, h₂, hG, pow_nonneg hL₀.le 7]
  have hz : 1 ≤ R^2 * L^3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR₁) (one_le_pow₀ hL₁)
  rw [← hR₂]
  have hf := Nat.lt_floor_add_one (200 * R^2 * L^3)
  have hc : 100 * R^2 * L^3 ≤ (⌊200 * R^2 * L^3⌋₊ : ℝ) := by linarith only [hf,hz]
  refine ⟨?_, ?_, hc⟩
  · exact Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (by positivity)).trans hbudget)
  · have h := mul_le_mul_of_nonneg_right hlarge (pow_nonneg hL₀.le 3)
    linarith only [h,hc]

private theorem exp_neg_one_lt : exp (-1) < (4 / 5 : ℝ)^4 := by
  rw [exp_neg, ← one_div, div_lt_iff₀ (exp_pos _)]
  linarith [Real.exp_one_gt_d9]

/-- For all sufficiently large `x` and `x^(1/5) < q ≤ x/(log x)^22`, there is a
cofactor set with cardinality at most `200 (x/q)^(2/3) (log x)^3` and at least both
`100 (x/q)^(2/3) (log x)^3` and `1000 (log x)^4`. Each cofactor is a squarefree
four-prime product in `(x/(e q),x/q]`, avoids the given prime `p`, and divides the
lcm of the integers through `q`. -/
public theorem eventually_cofactor_supply : ∀ᶠ x : ℝ in atTop, ∀ q p : ℕ,
    x ^ (1 / 5 : ℝ) < q → (q : ℝ) ≤ largePowerCutoff x → p.Prime →
    let B := x / q
    ∃ M : Finset ℕ, (M.card : ℝ) ≤ 200 * B ^ (2 / 3 : ℝ) * (log x)^3 ∧
      100 * B ^ (2 / 3 : ℝ) * (log x)^3 ≤ M.card ∧ 1000 * (log x)^4 ≤ M.card ∧
      ∀ m ∈ M, FourPrimeProduct m ∧ m.Coprime p ∧ exp (-1) * B < m ∧ (m : ℝ) ≤ B ∧
        m ∣ q.lcmUpto := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp eventually_cofactor_primes
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop T,
    tendsto_log_atTop.eventually_ge_atTop 120,
    tendsto_log_atTop.eventually_ge_atTop ((12288000000 : ℝ)^3), eventually_gt_atTop (1 : ℝ),
    eventually_largePowerCutoff_bounds] with x hLT hL hbig hx hcut q p hq₁ hq₂ hp
  let L := log x
  let B := x / q
  let t := B ^ (1 / 4 : ℝ)
  have hx₀ := zero_lt_one.trans hx
  have hq₀ := (rpow_pos_of_pos hx₀ (1 / 5 : ℝ)).trans hq₁
  have hL₁ : 1 ≤ L := by change 1 ≤ log x; linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  have hB₀ : 0 < B := div_pos hx₀ hq₀
  have ht : 0 < t := rpow_pos_of_pos hB₀ _
  have ht₄ : t ^ 4 = B := by
    simpa only [t, one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow hB₀.le (by decide : 4 ≠ 0)
  have hB : L^22 ≤ B := (le_div_iff₀ hq₀).mpr (by
    have h := (le_div_iff₀ (pow_pos hL₀ 22)).mp hq₂
    linarith only [h])
  have htlarge : L ≤ t := (pow_le_pow_iff_left₀ hL₀.le ht.le (by decide : 4 ≠ 0)).mp (by
    rw [ht₄]; exact (pow_le_pow_right₀ hL₁ (by decide : 4 ≤ 22)).trans hB)
  have htq : t ≤ (q : ℝ) := by
    have h := pow_lt_pow_left₀ hq₁ (rpow_nonneg hx₀.le _) (by decide : 5 ≠ 0)
    have hx₅ : (x ^ (1 / 5 : ℝ)) ^ 5 = x := by
      simpa only [one_div, Nat.cast_ofNat] using
        Real.rpow_inv_natCast_pow hx₀.le (by decide : 5 ≠ 0)
    rw [hx₅, pow_succ] at h
    exact (pow_le_pow_iff_left₀ ht.le hq₀.le (by decide : 4 ≠ 0)).mp
      (ht₄.trans_le ((div_lt_iff₀ hq₀).mpr h).le)
  have hlogt : 0 < log t := log_pos (lt_of_lt_of_le (by linarith : 1 < L) htlarge)
  have hlt : log t ≤ L := log_le_log ht (htq.trans (hq₂.trans hcut.2))
  have hpool := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 20) hlogt)).mp
    (hT t (hLT.trans htlarge) p)
  have hpr : t ≤ 20 * L * (cofactorPrimes t p).card := by
    nlinarith only [hpool, mul_le_mul_of_nonneg_right hlt (Nat.cast_nonneg (α := ℝ)
      (cofactorPrimes t p).card)]
  obtain ⟨hcnt, hsmall, hwide⟩ := supply_budget hL hbig hB ht ht₄ hpr
  obtain ⟨M, hMsub, hMc⟩ := exists_subset_card_eq hcnt
  refine ⟨M, hMc ▸ Nat.floor_le (by positivity), hMc ▸ hwide, hMc ▸ hsmall, ?_⟩
  intro m hm
  obtain ⟨hfour, hcop, hlo, hhi, hfac⟩ := cofactorProducts_spec ht.le hp (hMsub hm)
  refine ⟨hfour, hcop, ?_, hhi.trans_eq ht₄, ?_⟩
  · calc
      exp (-1) * B < (4 / 5 : ℝ)^4 * B := mul_lt_mul_of_pos_right exp_neg_one_lt hB₀
      _ = (4 / 5 * t)^4 := by rw [mul_pow, ht₄]
      _ ≤ _ := hlo
  · apply (dvd_lcmUpto_iff (Nat.cast_pos.mp hq₀)).mpr
    intro b hb hbm
    have hprime := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hfour.1.squarefree_of_dvd hbm, hb⟩
    exact_mod_cast (hfac b (hprime.mem_primeFactors hbm hfour.1.ne_zero)).trans htq

end MathlibExt.NumberTheory.DenseEgyptian
