/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.SmallCosts
public import MathlibExt.NumberTheory.DenseEgyptian.SmallSeed
public import MathlibExt.NumberTheory.DenseEgyptian.Split
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prescribed-length expansions after prime-power eviction

Bertrand's postulate supplies an odd upper layer with a large denominator. It can be
split to fill the remaining slots; even a deficit of `2y` slots suffices for the height bound.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Filter Topology Real Finset

private theorem upper_prime {y : ℝ} (hy : 100 ≤ y) : ∃ p : ℕ, p.Prime ∧ Odd p ∧
    p ∈ Ioc ⌊log y⌋₊ ⌊y⌋₊ ∧ y / 2 < p := by
  let k := ⌊y / 2⌋₊
  have hy₀ : 0 < y := by linarith
  have hk : 3 ≤ k := Nat.le_floor (by norm_num; linarith)
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hlow : y / 2 < p := (Nat.floor_lt (half_pos hy₀).le).mp hl
  have hk' : (k : ℝ) ≤ y / 2 := Nat.floor_le (half_pos hy₀).le
  have hu' : (p : ℝ) ≤ 2 * k := by exact_mod_cast hu
  have hlog : log y < y / 2 := by
    have h := log_le_sub_one_of_pos (half_pos hy₀)
    rw [log_div hy₀.ne' (by norm_num)] at h
    linarith [Real.log_two_lt_d9]
  exact ⟨p, hp, hp.odd_of_ne_two (by omega), mem_Ioc.mpr
    ⟨(Nat.floor_lt (log_nonneg (by linarith))).mpr (hlog.trans hlow), Nat.le_floor (by linarith)⟩,
    hlow⟩

/-- For all sufficiently large real `y`, every rational `r` in `(1 / log y, 1)` whose
denominator divides the lcm through `⌊y⌋` has an expansion into exactly two unit fractions
per prime power up to `y`, with distinct positive denominators at most `2 y⁴`.

Source: [G. Martin, *Denser Egyptian fractions* (pp. 236, 250–252, Prop. 7)][martin2000denser]. -/
public theorem small_prime_power_representation : ∀ᶠ y : ℝ in atTop, ∀ r : ℚ,
    1 / log y < (r : ℝ) → r < 1 → r.den ∣ ⌊y⌋₊.lcmUpto → ∃ S : Finset ℕ,
      S.card = 2 * (primePowersLE y).card ∧ 0 ∉ S ∧ (∑ n ∈ S, (1 : ℚ) / n) = r ∧
      ∀ n ∈ S, (n : ℝ) ≤ 2 * y ^ 4 := by
  filter_upwards [eventually_ge_atTop (100 : ℝ), tendsto_log_atTop.eventually_ge_atTop 3,
    eventually_lcm_log_le_sq, eventually_small_layer_cost] with y hy hlog hL hcost
  intro r hlow hhigh hr
  let t := ⌊log y⌋₊
  let N := ⌊y⌋₊
  let z := (primePowersLE y).card
  have ht : 3 ≤ t := Nat.le_floor (by simpa using hlog)
  have hy₀ : (0 : ℝ) < y := by linarith
  have htotal : (∑ q ∈ Ioc 0 N, layerCost t q) < r + 1 := by
    have hsp := hcost.trans_lt (add_lt_add_right hlow 1)
    exact_mod_cast (by simpa only [add_comm 1 (r : ℝ)] using hsp :
      ((∑ q ∈ Ioc 0 N, layerCost t q : ℚ) : ℝ) < (r : ℝ) + 1)
  obtain ⟨B, h₀, hsum, hcard, hheight, htarget⟩ := exists_small_seed ht r hr hhigh htotal
  obtain ⟨p, hp, hodd, hpI, hpbig⟩ := upper_prime hy
  obtain ⟨d, hdB, hd⟩ := htarget p hpI hodd hp.isPrimePow
  let n := B.max' ⟨d, hdB⟩
  let m := 2 * z - B.card
  have hn : n ∈ B := max'_mem ..
  have hz : (z : ℝ) ≤ y := card_primePowersLE_le hy₀.le
  have hm : (m : ℝ) ≤ 2 * y := by
    have h : (m : ℝ) ≤ 2 * (z : ℝ) := by exact_mod_cast Nat.sub_le (2 * z) B.card
    linarith
  have hnlarge : 2 * y < (n : ℝ) := by
    have h₁ : (p : ℝ)^2 ≤ 5 * (d : ℝ) := by exact_mod_cast hd
    have h₂ : (d : ℝ) ≤ n := Nat.cast_le.mpr (le_max' B d hdB)
    have h₃ := pow_lt_pow_left₀ hpbig (half_pos hy₀).le (by decide : 2 ≠ 0)
    nlinarith [mul_nonneg (by linarith : 0 ≤ y - 40) hy₀.le]
  have hmn : m < n := by exact_mod_cast hm.trans_lt hnlarge
  have hns : (n : ℝ) ≤ y ^ 2 := by
    have H := (Nat.cast_le (α := ℝ)).mpr (hheight n hn)
    rw [Nat.cast_max, Nat.cast_pow] at H
    exact H.trans (max_le hL (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hy₀.le) 2))
  obtain ⟨S, hcS, hzS, hmax, hsumS⟩ := split_max_denominator B h₀ hn (le_max' B)
    (hmn.trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  refine ⟨S, ?_, hzS, hsumS.trans hsum, ?_⟩
  · change B.card ≤ 2 * z at hcard
    dsimp [m] at hcS; omega
  · intro s hs
    have hplus : (n : ℝ) + m ≤ 7 / 5 * y ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ y - 5) hy₀.le]
    calc
      (s : ℝ) ≤ ((n : ℝ) + m) ^ 2 := by exact_mod_cast hmax s hs
      _ ≤ (7 / 5 * y ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hplus 2
      _ ≤ _ := by nlinarith [sq_nonneg (y ^ 2)]

end MathlibExt.NumberTheory.DenseEgyptian
