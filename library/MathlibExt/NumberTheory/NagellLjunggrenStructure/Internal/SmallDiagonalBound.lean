/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallDiagonalRows
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallDiagonalUpper
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallDiagBound
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallDiagTwist
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset NumberField IsCyclotomicExtension

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

variable {r X W c h : ℕ}

private theorem geom_bounds (hr : 7 ≤ r) (hx : 2 ≤ X) (hc : c = 1 ∨ c = r)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ r) :
    X ^ (r - 1) ≤ r * W ^ r ∧ W ^ r ≤ 2 * X ^ (r - 1) := by
  constructor
  · rw [← Nat.geomSum_eq hx] at he
    have hlast : X ^ (r - 1) ≤ ∑ i ∈ range r, X ^ i :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega : r - 1 < r))
    exact hlast.trans (he.le.trans (Nat.mul_le_mul_right _ (by omega)))
  · have hW : W ^ r ≤ c * W ^ r := Nat.le_mul_of_pos_left _ (by omega)
    rw [← he] at hW
    apply hW.trans
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < X - 1)
    calc
      _ ≤ X ^ r - 1 := Nat.div_mul_le_self _ _
      _ ≤ X ^ (r - 1) * X := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]; omega
      _ ≤ X ^ (r - 1) * (2 * (X - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

private theorem small_weight (hr : 7 ≤ r) (hlo : X ^ (r - 1) ≤ r * W ^ r)
    (hw : W ≤ h.factorial ^ (r - 1)) : X ≤ 2 * (3 * (h + 1).factorial) ^ r := by
  have hr2 : r ≤ 2 ^ (r - 1) := by have := Nat.lt_two_pow_self (n := r - 1); omega
  have hf : h.factorial ≤ 3 * (h + 1).factorial :=
    (Nat.factorial_le (by omega : h ≤ h + 1)).trans (Nat.le_mul_of_pos_left _ (by decide))
  apply (Nat.pow_le_pow_iff_left (by omega : r - 1 ≠ 0)).mp
  calc
    _ ≤ r * W ^ r := hlo
    _ ≤ 2 ^ (r - 1) * (h.factorial ^ (r - 1)) ^ r :=
      Nat.mul_le_mul hr2 (Nat.pow_le_pow_left hw _)
    _ = (2 * h.factorial ^ r) ^ (r - 1) := by rw [mul_pow, pow_right_comm h.factorial]
    _ ≤ _ := by gcongr

private theorem large_weight {d : ℕ} {N : ℚ} (hr : 7 ≤ r) (hx : 2 ≤ X) (hw : 1 < W)
    (hhi : W ^ r ≤ 2 * X ^ (r - 1)) (hd : d ≤ r - 1)
    (hlo : 1 ≤ (W : ℚ) ^ d * |N|)
    (hup : |(N : ℝ)| ≤ (3 * ((h + 1).factorial : ℝ) / X) ^ (r - 1)) :
    X ≤ 2 * (3 * (h + 1).factorial) ^ r := by
  let B := 3 * (h + 1).factorial
  have hx0 : 0 < (X : ℝ) := by positivity
  have hlo' : 1 ≤ (W : ℝ) ^ d * |(N : ℝ)| := by exact_mod_cast hlo
  have hprod : 1 ≤ ((W : ℝ) * B / X) ^ (r - 1) := by
    rw [mul_div_assoc, mul_pow]
    have hW : 1 ≤ (W : ℝ) := by exact_mod_cast hw.le
    have hcast : (B : ℝ) = 3 * ((h + 1).factorial : ℝ) := by unfold B; push_cast; rfl
    rw [hcast]
    exact hlo'.trans (mul_le_mul (pow_le_pow_right₀ hW hd) hup (abs_nonneg _) (by positivity))
  have hX : X ≤ W * B := by
    have hle : 1 ≤ (W : ℝ) * B / X := by
      apply (pow_le_pow_iff_left₀ zero_le_one (by positivity) (by omega : r - 1 ≠ 0)).mp
      rwa [one_pow]
    rw [one_le_div hx0] at hle
    exact_mod_cast hle
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < X) (n := r - 1))
  calc
    _ = X ^ r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    _ ≤ (W * B) ^ r := Nat.pow_le_pow_left hX _
    _ ≤ 2 * X ^ (r - 1) * B ^ r := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hhi
    _ = X ^ (r - 1) * (2 * B ^ r) := by ring

-- Compare the two norm estimates, whether the monomial sum vanishes or not.
public theorem diagonal_bound (hr : r ∈ [7, 11, 13, 17, 19, 23]) (hx : 256 ≤ X)
    (hc : c = 1 ∨ c = r) (he : (X ^ r - 1) / (X - 1) = c * W ^ r) :
    X ≤ 2 * (3 * (r / 2 + 1).factorial) ^ r := by
  have hr' : r.Prime ∧ 7 ≤ r ∧ r = 2 * (r / 2) + 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hp, hr7, hrh⟩ := hr'
  have : NeZero r := ⟨hp.ne_zero⟩
  let L := CyclotomicField r ℚ
  have : IsCyclotomicExtension {r} ℚ L := by
    have hcy : @IsCyclotomicExtension {r} ℚ (CyclotomicField r ℚ) _ _
        (CyclotomicField.algebra r ℚ) := by infer_instance
    rwa [Subsingleton.elim (CyclotomicField.algebra r ℚ) (inferInstance : Algebra ℚ L)] at hcy
  have hz := zeta_spec r ℚ L
  have hx2 : 2 ≤ X := by omega
  obtain ⟨m, _, u, _, _, hu⟩ := small_twisted hr hx2 hc he L hz
  obtain ⟨a, b, ha, hfirst, hb, hsum, hmod⟩ := diagonal_rows (by omega : 3 ≤ r / 2)
  have hr' := hrh.symm
  rw [hr'] at hsum hmod
  obtain ⟨A, hA, hbig, hupp⟩ := diagonal_upper hp hr7 hrh hx a hsum hmod hz u hu
  have hr5 : 5 ≤ r := by omega
  have hw := SmallSplit.W_gt_one hr5 hx2 hc ((Nat.geomSum_eq hx2 r).trans he)
  obtain ⟨hlo, hhi⟩ := geom_bounds hr7 hx2 hc he
  rcases small_diag_bound hp hr5 hrh hx2 hc he L hz u hu a b ha hfirst A hA hbig with h | h
  · exact small_weight hr7 hlo h
  · exact large_weight hr7 hx2 hw hhi (by omega) h hupp

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
