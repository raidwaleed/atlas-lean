/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallPhase
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

variable {r X h m : ℕ}

private theorem close_twisted {z u t : ℂ} (hx : 256 ≤ X) (hr : 0 < r)
    (hz : ‖z‖ = 1) (ht : ‖t‖ = 1) (hu : u ^ r = t * (((X : ℂ) - z) / ((X : ℂ) - z⁻¹))) :
    ∃ w : ℂ, w ^ r = t ∧ ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ‖u - w‖ ≤ 21 / (10 * (r : ℝ) * X) := by
  let v := t ^ (r : ℂ)⁻¹
  have hv : v ^ r = t := Complex.cpow_nat_inv_pow t hr.ne'
  have hv1 : ‖v‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hr.ne').mp
    rw [← norm_pow, hv, ht, one_pow]
  have hv0 := norm_ne_zero_iff.mp (hv1.trans_ne one_ne_zero)
  have ht0 := norm_ne_zero_iff.mp (ht.trans_ne one_ne_zero)
  have he : (u / v) ^ r = ((X : ℂ) - z) / ((X : ℂ) - z⁻¹) := by
    rw [div_pow, hv, hu, mul_div_cancel_left₀ _ ht0]
  obtain ⟨hun, w, hw, herr⟩ := close_root hx hr hz he
  have hw1 := Complex.norm_eq_one_of_pow_eq_one hw hr.ne'
  rw [norm_div, hv1, div_one] at hun
  refine ⟨w * v, by rw [mul_pow, hw, hv, one_mul], hun, by rw [norm_mul, hw1, hv1, one_mul], ?_⟩
  have heq : u - w * v = (u / v - w) * v := by rw [sub_mul, div_mul_cancel₀ _ hv0]
  rwa [heq, norm_mul, hv1, mul_one]

private theorem mul_error {x y a b : ℂ} (hx : ‖x‖ = 1) (hb : ‖b‖ = 1) :
    ‖x * a - y * b‖ ≤ ‖x - y‖ + ‖a - b‖ := by
  rw [show x * a - y * b = (x - y) * b + x * (a - b) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hx, hb, mul_one, one_mul]

private theorem product_error {u w : Fin h → ℂ} (hu : ∀ j, ‖u j‖ = 1) (hw : ∀ j, ‖w j‖ = 1)
    {B : ℝ} (he : ∀ j, ‖u j - w j‖ ≤ B) (a : Fin h → ℕ) :
    ‖(∏ j, u j ^ a j) - ∏ j, w j ^ a j‖ ≤ ((∑ j, a j : ℕ) : ℝ) * B := by
  have hpow (j : Fin h) (n : ℕ) : ‖u j ^ n - w j ^ n‖ ≤ (n : ℝ) * B := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (mul_error (by rw [norm_pow, hu, one_pow]) (hw j)).trans (add_le_add ih (he j))
  induction (univ : Finset (Fin h)) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj, Nat.cast_add, add_mul]
    exact (mul_error (by rw [norm_pow, hu, one_pow]) (by simp [norm_prod, norm_pow, hw])).trans
      (add_le_add (hpow _ _) ih)

-- After division by one common phase, the monomial phases are powers of ζ.
public theorem diagonal_row (hr : 0 < r) (hx : 256 ≤ X) (a : Fin (h + 1) → Fin h → ℕ)
    (hsum : ∀ i, ∑ j, a i j ≤ r)
    (hmod : ∀ i, (∑ j, a i j * (j.val + 1)) ≡ (∑ j, a 0 j * (j.val + 1)) [MOD r])
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ r) (u : Fin h → ℂ)
    (hu : ∀ j, u j ^ r = ζ ^ (m * (j.val + 1)) *
      (((X : ℂ) - ζ ^ (j.val + 1)) / ((X : ℂ) - (ζ ^ (j.val + 1))⁻¹))) :
    ∃ (c : ℂ) (b : Fin (h + 1) → ℕ), ∀ i,
      ‖(∏ j, u j ^ a i j) - c * ζ ^ b i‖ ≤ 3 / (X : ℝ) := by
  have : NeZero r := ⟨hr.ne'⟩
  have hζ := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hr.ne'
  choose w hp hu1 hw1 herr using fun j ↦ close_twisted hx hr (by rw [norm_pow, hζ, one_pow])
    (by rw [norm_pow, hζ, one_pow]) (hu j)
  let f (i : Fin (h + 1)) := ∏ j, w j ^ a i j
  have hf (i) : f i ^ r = (ζ ^ m) ^ (∑ j, a i j * (j.val + 1)) := by
    unfold f
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [pow_right_comm, hp, ← pow_mul, ← pow_mul, mul_comm (a i j), mul_assoc]
  have hf0 : f 0 ≠ 0 := by
    have hn : ‖f 0‖ = 1 := by simp [f, norm_prod, norm_pow, hw1]
    exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hquot (i) : (f i / f 0) ^ r = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hf0), hf, hf]
    exact pow_eq_pow_of_modEq (hmod i) (by rw [pow_right_comm, hz.pow_eq_one, one_pow])
  choose b _ hb using fun i ↦ hz.eq_pow_of_pow_eq_one (hquot i)
  refine ⟨f 0, b, ?_⟩
  intro i
  rw [hb, mul_div_cancel₀ _ hf0]
  refine (product_error hu1 hw1 herr (a i)).trans ?_
  have hle : (↑(∑ j, a i j : ℕ) : ℝ) ≤ r := by exact_mod_cast hsum i
  field_simp
  linarith

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
