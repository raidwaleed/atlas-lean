/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.PalindromicBlocks
import MathlibExt.Data.Nat.Digits.Div
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for reciprocal sums of palindromes by digit length
-/

open Finset

namespace PalindromicBlocks

variable {b d : ℕ}

-- In little-endian order the middle digit, when present, comes first in the prefix.
private def complete (b d p : ℕ) : ℕ :=
  Nat.ofDigits b ((b.digits p).drop (d % 2)).reverse + b ^ (d / 2) * p

private lemma complete_spec (hb : 2 ≤ b) (hd : 1 ≤ d) {p : ℕ}
    (hp : p ∈ Ico (b ^ (d - d / 2 - 1)) (b ^ (d - d / 2))) :
    complete b d p ∈ block b d ∧ complete b d p / b ^ (d / 2) = p := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hp
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hl
  rw [← Nat.lt_digits_length_iff hb] at hl
  rw [← Nat.digits_length_le_iff hb] at hu
  let l := b.digits p
  let r := (l.drop (d % 2)).reverse
  have hlen : l.length = d - d / 2 := by dsimp [l]; omega
  have hr : r.length = d / 2 := by simp only [r, List.length_reverse, List.length_drop]; omega
  have hne : l ≠ [] := (Nat.digits_ne_nil_iff_ne_zero).mpr hp0.ne'
  have hdigits : b.digits (complete b d p) = r ++ l := by
    have heq : complete b d p = Nat.ofDigits b (r ++ l) := by
      rw [Nat.ofDigits_append, hr, Nat.ofDigits_digits]
      rfl
    rw [heq]
    apply Nat.digits_ofDigits b hb
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact Nat.digits_lt_base hb (List.mem_of_mem_drop (List.mem_reverse.mp hx))
      · exact Nat.digits_lt_base hb hx
    · intro h
      rw [List.getLast_append_of_right_ne_nil _ _ hne]
      exact Nat.getLast_digit_ne_zero b hp0.ne'
  constructor
  · rw [(rules b d hb hd).2.2.2.2.1, positive, MetaMathlibExt.integerLength,
      List.Palindrome.iff_reverse_eq, hdigits, List.length_append]
    refine ⟨⟨?_, ?_⟩, by omega⟩
    · unfold complete
      positivity
    · dsimp only [r]
      rcases Nat.mod_two_eq_zero_or_one d with he | he
      · simp [he]
      · cases l <;> simp [he]
  · rw [Nat.self_div_pow_eq_ofDigits_drop _ _ hb, hdigits, ← hr, List.drop_left]
    exact Nat.ofDigits_digits b p

private lemma sum_prefix (hb : 2 ≤ b) (hd : 1 ≤ d) :
    reciprocal b d = ∑ p ∈ Ico (b ^ (d - d / 2 - 1)) (b ^ (d - d / 2)),
      1 / (complete b d p : ℝ) := by
  symm
  refine sum_nbij' (complete b d) (fun n ↦ n / b ^ (d / 2))
    (fun _ hp ↦ (complete_spec hb hd hp).1) ?_ (fun _ hp ↦ (complete_spec hb hd hp).2)
    ?_ (fun _ _ ↦ rfl)
  · intro n hn
    obtain ⟨_, hlen⟩ := ((rules b d hb hd).2.2.2.2.1 n).mp hn
    rw [MetaMathlibExt.integerLength] at hlen
    rw [mem_Ico, ← Nat.lt_digits_length_iff hb, ← Nat.digits_length_le_iff hb,
      Nat.digits_div_pow hb, List.length_drop, hlen]
    omega
  · intro n hn
    obtain ⟨⟨_, hpal⟩, hlen⟩ := ((rules b d hb hd).2.2.2.2.1 n).mp hn
    rw [MetaMathlibExt.integerLength] at hlen
    have htake : ((b.digits n).drop (d / 2 + d % 2)).reverse = (b.digits n).take (d / 2) := by
      rw [List.reverse_drop, hpal.reverse_eq, hlen, show d - (d / 2 + d % 2) = d / 2 by omega]
    rw [complete, Nat.digits_div_pow hb, List.drop_drop, htake,
      Nat.self_div_pow_eq_ofDigits_drop _ _ hb]
    conv_rhs => rw [← Nat.ofDigits_digits b n, ← List.take_append_drop (d / 2) (b.digits n)]
    rw [Nat.ofDigits_append, List.length_take, hlen, min_eq_left (by omega)]

-- Each leading part a has exactly w suffixes, including the all-zero suffix.
private lemma sum_prefix_groups (f : ℕ → ℝ) (w : ℕ) {l u : ℕ} (h : l ≤ u) :
    ∑ p ∈ Ico (w * l) (w * u), f p = ∑ a ∈ Ico l u, ∑ t ∈ range w, f (t + w * a) := by
  have step (a : ℕ) : (∑ t ∈ range w, f (t + w * a)) =
      (∑ i ∈ range (w * (a + 1)), f i) - ∑ i ∈ range (w * a), f i := by
    rw [← Nat.Ico_zero_eq_range w, sum_Ico_add', zero_add, add_comm w, ← Nat.mul_succ,
      sum_Ico_eq_sub f (Nat.mul_le_mul_left w (Nat.le_succ a))]
  simp_rw [step]
  rw [sum_Ico_eq_sub f (Nat.mul_le_mul_left w h),
    sum_Ico_sub (fun a ↦ ∑ i ∈ range (w * a), f i) h]

private lemma three_digit_term {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : b * a ≤ m) :
    1 / m / b - 1 / a / b ^ 4 ≤ 1 / (a + b * m) ∧ 1 / (a + b * m) ≤ 1 / m / b := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  rw [div_div, mul_comm m b, div_div]
  refine ⟨?_, one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left ha.le)⟩
  rw [sub_le_comm]
  calc
    1 / (b * m) - 1 / (a + b * m) = a / (b * m * (a + b * m)) := by field_simp; ring
    _ ≤ 1 / (a * b ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h : b * (b * a) ≤ b * m := mul_le_mul_of_nonneg_left hm hb.le
      rw [show a * (a * b ^ 4) = b * (b * a) * (b * (b * a)) by ring]
      exact mul_le_mul h (h.trans (le_add_of_nonneg_left ha.le)) (by positivity) (by positivity)

private lemma three_digit_bounds (hb : 2 ≤ b) :
    let x := ∑ a ∈ Ico 1 b, 1 / (a : ℝ)
    let y := ∑ m ∈ Ico b (b ^ 2), 1 / (m : ℝ)
    y / b - x / (b : ℝ) ^ 3 ≤ reciprocal b 3 ∧ reciprocal b 3 ≤ y / b := by
  dsimp only
  have groups (f : ℕ → ℝ) : (∑ p ∈ Ico b (b ^ 2), f p) =
      ∑ a ∈ Ico 1 b, ∑ t ∈ range b, f (t + b * a) := by
    simpa only [mul_one, sq] using sum_prefix_groups f b (show 1 ≤ b by omega)
  have err (a : ℕ) : 1 / (a : ℝ) / (b : ℝ) ^ 3 =
      ∑ _t ∈ range b, 1 / (a : ℝ) / (b : ℝ) ^ 4 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    have hb0 : (0 : ℝ) < b := by positivity
    rw [pow_succ (b : ℝ) 3, ← div_div, mul_div_cancel₀ _ hb0.ne']
  have term (a : ℕ) (ha : a ∈ Ico 1 b) (t : ℕ) (ht : t ∈ range b) :
      let m := t + b * a
      1 / (m : ℝ) / b - 1 / (a : ℝ) / (b : ℝ) ^ 4 ≤ 1 / (complete b 3 m : ℝ) ∧
        1 / (complete b 3 m : ℝ) ≤ 1 / (m : ℝ) / b := by
    obtain ⟨ha₀, hab⟩ := mem_Ico.mp ha
    have he : complete b 3 (t + b * a) = a + b * (t + b * a) := by
      rw [complete, Nat.digits_add b hb t a (mem_range.mp ht) (Or.inr (by omega)),
        Nat.digits_of_lt b a (by omega) hab]
      simp
    dsimp only
    rw [he, Nat.cast_add a, Nat.cast_mul b (t + b * a)]
    exact three_digit_term (by positivity) (by positivity) (by exact_mod_cast Nat.le_add_left _ _)
  rw [sum_prefix hb (by decide : 1 ≤ 3)]
  norm_num only [Nat.reduceDiv, Nat.reduceSub, pow_one]
  rw [sum_div, sum_div, groups, groups]
  simp_rw [err, ← sum_sub_distrib]
  exact ⟨sum_le_sum fun a ha ↦ sum_le_sum fun t ht ↦ (term a ha t ht).1,
    sum_le_sum fun a ha ↦ sum_le_sum fun t ht ↦ (term a ha t ht).2⟩

private lemma long_bounds (hb : 2 ≤ b) (hd : 4 ≤ d) :
    (∑ m ∈ Icc (b + 1) (b ^ 2), 1 / (m : ℝ)) / (b : ℝ) ^ (d / 2) ≤ reciprocal b d ∧
      reciprocal b d ≤ (∑ m ∈ Ico b (b ^ 2), 1 / (m : ℝ)) / (b : ℝ) ^ (d / 2) := by
  let w := b ^ (d - d / 2 - 2)
  have hw : 0 < w := by unfold w; positivity
  have hk : 0 < b ^ (d / 2) := by positivity
  have hl : b ^ (d - d / 2 - 1) = w * b := by
    unfold w
    rw [← pow_succ, show d - d / 2 - 2 + 1 = d - d / 2 - 1 by omega]
  have hu : b ^ (d - d / 2) = w * b ^ 2 := by
    unfold w
    rw [← pow_add, show d - d / 2 - 2 + 2 = d - d / 2 by omega]
  -- The prefix t + w*m starts with the two digits of m. The quotient recovers it exactly.
  have bounds (m : ℕ) (hm : m ∈ Ico b (b ^ 2)) (t : ℕ) (ht : t ∈ range w) :
      let n := complete b d (t + w * m)
      w * m * b ^ (d / 2) ≤ n ∧ n < w * (m + 1) * b ^ (d / 2) := by
    obtain ⟨hm₁, hm₂⟩ := mem_Ico.mp hm
    have hlo : w * m ≤ t + w * m := Nat.le_add_left _ _
    have hhi : t + w * m < w * (m + 1) := by
      rw [Nat.mul_succ, add_comm t]
      exact Nat.add_lt_add_left (mem_range.mp ht) _
    have hp : t + w * m ∈ Ico (b ^ (d - d / 2 - 1)) (b ^ (d - d / 2)) := by
      rw [hl, hu, mem_Ico]
      exact ⟨(Nat.mul_le_mul_left w hm₁).trans hlo, hhi.trans_le (Nat.mul_le_mul_left w hm₂)⟩
    dsimp only
    rw [← Nat.le_div_iff_mul_le hk, ← Nat.div_lt_iff_lt_mul hk,
      (complete_spec hb (by omega : 1 ≤ d) hp).2]
    exact ⟨hlo, hhi⟩
  have scale (m : ℕ) : 1 / (m : ℝ) / (b : ℝ) ^ (d / 2) =
      ∑ _t ∈ range w, 1 / ((w * m * b ^ (d / 2) : ℕ) : ℝ) := by
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow b (d / 2), mul_assoc, div_div, mul_div_mul_left _ _ (by positivity)]
  rw [sum_prefix hb (by omega : 1 ≤ d), hl, hu,
    sum_prefix_groups _ w (Nat.le_self_pow (by decide : 2 ≠ 0) b),
    ← Ico_add_one_right_eq_Icc, ← sum_Ico_add' _ b (b ^ 2) 1, sum_div, sum_div]
  simp_rw [scale]
  constructor
  · refine sum_le_sum fun m hm ↦ sum_le_sum fun t ht ↦ ?_
    obtain ⟨hlo, hhi⟩ := bounds m hm t ht
    have hm0 := (show 0 < b by omega).trans_le (mem_Ico.mp hm).1
    have hn := lt_of_lt_of_le (by positivity) hlo
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hhi.le)
  · refine sum_le_sum fun m hm ↦ sum_le_sum fun t ht ↦ ?_
    have hm0 := (show 0 < b by omega).trans_le (mem_Ico.mp hm).1
    exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (bounds m hm t ht).1)

/-- Fix an integer base `b ≥ 2`. Let `x`, `y`, and `z` sum `1 / m` in the reals over
`1 ≤ m < b`, `b ≤ m < b²`, and `b < m ≤ b²`, respectively. Among positive base-`b` palindromes
without leading zeros the reciprocal sums for lengths one and two are `x` and `x / (b + 1)`.
For length three the sum lies between `y / b - x / b³` and `y / b`. For every length `d ≥ 4`
it lies between `z / b^⌊d/2⌋` and `y / b^⌊d/2⌋`, with both endpoints included. -/
public theorem reciprocal_bounds (b : ℕ) (hb : 2 ≤ b) :
    let x := ∑ a ∈ Ico 1 b, 1 / (a : ℝ)
    let y := ∑ m ∈ Ico b (b ^ 2), 1 / (m : ℝ)
    let z := ∑ m ∈ Icc (b + 1) (b ^ 2), 1 / (m : ℝ)
    reciprocal b 1 = x ∧ reciprocal b 2 = x / (b + 1 : ℝ) ∧
      y / b - x / (b : ℝ) ^ 3 ≤ reciprocal b 3 ∧ reciprocal b 3 ≤ y / b ∧
      ∀ d : ℕ, 4 ≤ d → z / (b : ℝ) ^ (d / 2) ≤ reciprocal b d ∧
        reciprocal b d ≤ y / (b : ℝ) ^ (d / 2) := by
  obtain ⟨lo, hi⟩ := three_digit_bounds hb
  refine ⟨?_, ?_, lo, hi, fun _ hd ↦ long_bounds hb hd⟩
  · rw [sum_prefix hb le_rfl]
    norm_num only [Nat.reduceDiv, Nat.reduceSub, pow_zero, pow_one]
    refine sum_congr rfl fun a ha ↦ ?_
    obtain ⟨ha₀, hab⟩ := mem_Ico.mp ha
    simp [complete, Nat.digits_of_lt b a (by omega) hab]
  · rw [sum_prefix hb (by decide : 1 ≤ 2), sum_div]
    norm_num only [Nat.reduceDiv, Nat.reduceSub, pow_zero, pow_one]
    refine sum_congr rfl fun a ha ↦ ?_
    obtain ⟨ha₀, hab⟩ := mem_Ico.mp ha
    rw [div_div]
    simp [complete, Nat.digits_of_lt b a (by omega) hab, mul_add, mul_comm, add_comm]

end PalindromicBlocks
