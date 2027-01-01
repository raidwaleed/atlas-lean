/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PadePoly
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PadeError
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.DiagonalPade

private lemma top_step (n : ℕ) (s : ℝ) :
    term (n + 1) s (n + 1) = term n s n * ((n + 1 + s) / (n + 1)) := by
  have ht (k : ℕ) : term k s k = (descPochhammer ℝ k).eval (k + s) / k.factorial := by
    simp [term, show 2 * k - k = k by omega]
  rw [ht, ht, descPochhammer_succ_left, eval_mul, eval_comp, eval_sub, eval_X, eval_one,
    Nat.cast_add_one, show (n : ℝ) + 1 + s - 1 = n + s by ring, Nat.factorial_succ]
  push_cast
  field_simp

private lemma top_bounds (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ n ≤ term n (-a) n * term n a n ∧ term n (-a) n * term n a n ≤ 1 := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    let q := ((n : ℝ) + 1 + -a) / (n + 1) * ((n : ℝ) + 1 + a) / (n + 1)
    have hq : 1 / 2 ≤ q ∧ q ≤ 1 := by
      have hn : 1 ≤ (n : ℝ) + 1 := by simp
      unfold q
      constructor <;> field_simp <;> nlinarith [sq_nonneg a]
    rw [top_step, top_step, mul_mul_mul_comm, ← mul_div_assoc, pow_succ]
    exact ⟨mul_le_mul ih.1 hq.1 (by norm_num) ((by positivity : (0 : ℝ) ≤ (1 / 2) ^ n).trans ih.1),
      (mul_le_mul ih.2 hq.2 (by linarith [hq.1]) zero_le_one).trans_eq (one_mul _)⟩

private lemma term_bounds {n i : ℕ} (hi : i ≤ n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    0 ≤ term n (-a) i ∧ term n (-a) i ≤ term n a i ∧
      term n (-a) i ≤ (n.choose i : ℝ) * 4 ^ n := by
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have h₀ : (i : ℝ) - 1 ≤ n + -a := by linarith
  have hpos := descPochhammer_nonneg h₀
  have hmon := monotoneOn_descPochhammer_eval (S := ℝ) i
  have h₁ := hmon (Set.mem_Ici.mpr h₀) (Set.mem_Ici.mpr (show (i : ℝ) - 1 ≤ n + a by linarith))
    (by linarith)
  have h₂ := hmon (Set.mem_Ici.mpr h₀) (Set.mem_Ici.mpr (show (i : ℝ) - 1 ≤ n by linarith))
    (by linarith)
  have h₃ : ((2 * n - i).choose n : ℝ) ≤ 4 ^ n := by
    have h₄ := (Nat.choose_le_two_pow (2 * n - i) n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    rw [pow_mul 2 2 n] at h₄
    exact_mod_cast h₄
  have h₅ : (descPochhammer ℝ i).eval (n + -a) / i.factorial ≤ (n.choose i : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < i.factorial)]
    dsimp only at h₂
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, mul_comm] at h₂
    exact h₂
  unfold term
  exact ⟨by positivity, mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₁
    (by positivity)) (by positivity), mul_le_mul h₅ h₃ (by positivity) (by positivity)⟩

private lemma at_zero (n : ℕ) (s : ℝ) : (poly n s).eval 0 = (2 * n).choose n := by
  simp only [poly, eval_finsetSum, eval_monomial]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n))]
  · simp [term]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]

private lemma on_interval (n : ℕ) {a u : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hu : 0 ≤ u)
    (hu' : u ≤ 1 / 4) : 1 ≤ (poly n (-a)).eval u ∧ (poly n (-a)).eval u ≤ 5 ^ n ∧
      (poly n (-a)).eval u ≤ (poly n a).eval u := by
  have bounds (i : ℕ) (hi : i ∈ range (n + 1)) :=
    term_bounds (Nat.le_of_lt_succ (mem_range.mp hi)) ha ha'
  simp only [poly, eval_finsetSum, eval_monomial]
  refine ⟨?_, ?_, ?_⟩
  · have h0 : (1 : ℝ) ≤ ((2 * n).choose n : ℝ) := by
      exact_mod_cast Nat.choose_pos (show n ≤ 2 * n by omega)
    refine le_trans ?_ (single_le_sum (f := fun i => term n (-a) i * u ^ i)
      (fun i hi => mul_nonneg (bounds i hi).1 (pow_nonneg hu _))
      (mem_range.mpr (Nat.succ_pos n)))
    simpa [term] using h0
  · calc
      _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * 4 ^ n * u ^ i := by
        exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (bounds i hi).2.2 (pow_nonneg hu _)
      _ = (4 * (u + 1)) ^ n := by
        rw [mul_pow, add_pow, mul_sum]
        apply sum_congr rfl
        intro i _
        rw [one_pow]
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (bounds i hi).2.1 (pow_nonneg hu _)

public theorem estimates (n : ℕ) {l : ℕ} (hl : 29 ≤ l) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1 / 4) :
    let A := (poly n (-(l : ℝ)⁻¹)).eval z
    let B := (poly n (l : ℝ)⁻¹).eval z
    1 ≤ A ∧ A ≤ 5 ^ n ∧ A ≤ B ∧ z ^ (2 * n + 1) / (8 * 200 ^ n) ≤ 1 + z - (B / A) ^ l ∧
      1 + z - (B / A) ^ l ≤ 2 * z ^ (2 * n + 1) := by
  have hl' : (29 : ℝ) ≤ l := by exact_mod_cast hl
  have ha : 0 ≤ (l : ℝ)⁻¹ := by positivity
  have ha' : (l : ℝ)⁻¹ ≤ 1 / 2 := by rw [← one_div]; gcongr; linarith
  obtain ⟨hc, hc'⟩ := top_bounds n ha ha'
  obtain ⟨ha₁, ha₂, hab⟩ := on_interval n ha ha' hz.le hz'
  refine ⟨ha₁, ha₂, hab, pade_error hl _ _ hz hz' hc hc' ?_ ?_ ?_⟩
  · rw [at_zero, at_zero]
  · exact fun u hu => on_interval n ha ha' hu.1 (hu.2.trans hz')
  · exact identity n (mul_inv_cancel₀ (by linarith : (l : ℝ) ≠ 0))

end MetaMathlibExt.NagellLjunggrenStructure.Internal.DiagonalPade
