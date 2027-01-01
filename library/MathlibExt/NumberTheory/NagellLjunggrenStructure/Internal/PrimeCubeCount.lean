/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private theorem count_bounds {s m n : ℕ} {x : ℝ} (hx : 256 ≤ x) (hb : 2 * 11 ^ s ≤ x)
    (hmn : m + n = 3 * s + 2)
    (h₁ : 1 ≤ ((7 / 20) / x ^ 2) ^ m * (27 / 5 * x) ^ n)
    (h₂ : 1 ≤ (28 * x ^ 2) ^ m * ((7 / 4) / x) ^ n) : False := by
  have hx0 : 0 < x := by linarith
  by_cases hm : s + 1 ≤ m
  · let a := (7 / 20) / x ^ 2
    let b := 27 / 5 * x
    have ha0 : 0 ≤ a := by unfold a; positivity
    have ha1 : a ≤ 1 := by unfold a; rw [div_le_iff₀ (by positivity)]; nlinarith
    have hb1 : 1 ≤ b := by unfold b; linarith
    have hab : a * b < 2 / x := by unfold a b; field_simp; norm_num
    have hab' : a * b ^ 2 ≤ 11 := by unfold a b; field_simp; norm_num
    apply h₁.not_gt
    calc
      _ ≤ a ^ (s + 1) * b ^ (2 * s + 1) := mul_le_mul
        (pow_le_pow_of_le_one ha0 ha1 hm) (pow_le_pow_right₀ hb1 (by omega))
        (by positivity) (by positivity)
      _ = a * b * (a * b ^ 2) ^ s := by
        rw [pow_succ a, pow_succ b, pow_mul b 2 s, mul_pow a (b ^ 2) s]
        ring
      _ ≤ a * b * 11 ^ s := by gcongr
      _ < 2 / x * 11 ^ s := by gcongr
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_iff₀ hx0, one_mul]; exact hb
  · let a := 28 * x ^ 2
    let b := (7 / 4) / x
    have ha1 : 1 ≤ a := by unfold a; nlinarith
    have hb0 : 0 ≤ b := by unfold b; positivity
    have hb1 : b ≤ 1 := by unfold b; rw [div_le_iff₀ hx0]; linarith
    have hab : a * b ^ 2 ≤ 11 ^ 2 := by unfold a b; field_simp; norm_num
    have ht : b * 11 ^ s < 1 := by unfold b; rw [div_mul_eq_mul_div, div_lt_iff₀ hx0]; linarith
    apply h₂.not_gt
    calc
      _ ≤ a ^ s * b ^ (2 * s + 2) := mul_le_mul
        (pow_le_pow_right₀ ha1 (by omega)) (pow_le_pow_of_le_one hb0 hb1 (by omega))
        (by positivity) (by positivity)
      _ = b ^ 2 * (a * b ^ 2) ^ s := by
        rw [pow_add b, pow_mul b 2 s, mul_pow a (b ^ 2) s]
        ring
      _ ≤ b ^ 2 * (11 ^ 2) ^ s := by gcongr
      _ = (b * 11 ^ s) ^ 2 := by rw [mul_pow, pow_right_comm (11 : ℝ)]
      _ < 1 := pow_lt_one₀ (by positivity) ht (by decide)

-- There are 3s+2 places. At least s+1 of the first kind make the first
-- product small; at most s of that kind make the second product small.
public theorem prime_cube_count {ι : Type*} [Fintype ι] {s : ℕ} {x : ℝ} (hx : 256 ≤ x)
    (hb : 2 * 11 ^ s ≤ x) (hc : Fintype.card ι = 3 * s + 2) (E F : ι → ℝ)
    (he : ∀ i, 0 ≤ E i) (hf : ∀ i, 0 ≤ F i) (he' : 1 ≤ ∏ i, E i) (hf' : 1 ≤ ∏ i, F i)
    (h : ∀ i, (E i ≤ (7 / 20) / x ^ 2 ∧ F i ≤ 28 * x ^ 2) ∨
      (E i ≤ 27 / 5 * x ∧ F i ≤ (7 / 4) / x)) : False := by
  classical
  let P (i : ι) := E i ≤ (7 / 20) / x ^ 2 ∧ F i ≤ 28 * x ^ 2
  let A := univ.filter P
  let B := univ.filter (fun i => ¬ P i)
  have hcard : A.card + B.card = 3 * s + 2 := by
    rw [← hc, ← card_univ]
    exact card_filter_add_card_filter_not ..
  have ha (i : ι) (hi : i ∈ A) : P i := (mem_filter.mp hi).2
  have hb' (i : ι) (hi : i ∈ B) := (h i).resolve_left (mem_filter.mp hi).2
  apply count_bounds hx hb hcard
  · apply he'.trans
    rw [← prod_filter_mul_prod_filter_not univ P]
    apply mul_le_mul _ _ (prod_nonneg fun i _ => he i) (by positivity)
    · exact (prod_le_prod₀ (fun i _ => he i) (fun i hi => (ha i hi).1)).trans_eq (prod_const _)
    · exact (prod_le_prod₀ (fun i _ => he i) (fun i hi => (hb' i hi).1)).trans_eq (prod_const _)
  · apply hf'.trans
    rw [← prod_filter_mul_prod_filter_not univ P]
    apply mul_le_mul _ _ (prod_nonneg fun i _ => hf i) (by positivity)
    · exact (prod_le_prod₀ (fun i _ => hf i) (fun i hi => (ha i hi).2)).trans_eq (prod_const _)
    · exact (prod_le_prod₀ (fun i _ => hf i) (fun i hi => (hb' i hi).2)).trans_eq (prod_const _)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
