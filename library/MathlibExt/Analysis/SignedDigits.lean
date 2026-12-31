/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Signed digits from nearest truncations
-/

open Filter Set
open scoped Topology

namespace MathlibExt

-- The strict side of the rounding interval rules out the extra unit in odd bases.
private theorem round_step_bound {b : ℕ} (hb : 0 < b) (x : ℝ) :
    (round (x * b) - b * round x).natAbs ≤ b / 2 := by
  have hpos : (0 : ℝ) < b := by exact_mod_cast hb
  have lo := mul_lt_mul_of_pos_right (sub_half_lt_round x) hpos
  have hi := mul_le_mul_of_nonneg_right (round_le_add_half x) hpos.le
  have h : |2 * ((round (x * b) : ℝ) - b * (round x : ℝ))| < (b : ℝ) + 1 := by
    rw [abs_lt]
    constructor
    · linarith only [hi, sub_half_lt_round (x * b)]
    · linarith only [lo, round_le_add_half (x * b)]
  have hd : |2 * (round (x * b) - (b : ℤ) * round x)| < (b : ℤ) + 1 := by exact_mod_cast h
  rw [abs_lt] at hd
  omega

/-- For `b ≥ 2` and `z ∈ [0,1]`, start at zero and round `z` to each successive grid
of mesh `b⁻ᵏ`, taking the larger value on ties. The rounded values stay in `[0,1]` with
error at most half the mesh. Their increments give a signed base-`b` expansion of `z`
whose first digit is zero or one and whose later digits have magnitude at most `⌊b/2⌋`. -/
public theorem nearest_truncations_signed_expansion (b : ℕ) (z : ℝ) (hb : 2 ≤ b)
    (hz : z ∈ Icc 0 1) :
    let Z := fun k : ℕ => if k = 0 then (0 : ℝ) else
      (⌊z * (b : ℝ) ^ (k - 1) + 1 / 2⌋ : ℤ) / (b : ℝ) ^ (k - 1)
    (∀ k : ℕ, 1 ≤ k → Z k ∈ Icc 0 1 ∧ |z - Z k| ≤ 1 / 2 * ((b : ℝ) ^ (k - 1))⁻¹) ∧
      ∃ a : ℕ → ℤ, (∀ k, Z (k + 1) - Z k = (a k : ℝ) * ((b : ℝ) ^ k)⁻¹) ∧
        (a 0 = 0 ∨ a 0 = 1) ∧ (∀ k : ℕ, 1 ≤ k → (a k).natAbs ≤ b / 2) ∧
        HasSum (fun k => (a k : ℝ) * ((b : ℝ) ^ k)⁻¹) z := by
  intro Z
  have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
  have hb₀ : 0 < (b : ℝ) := zero_lt_one.trans hb'
  let r (k : ℕ) := round (z * (b : ℝ) ^ k)
  have hZ (k : ℕ) : Z (k + 1) = (r k : ℝ) / (b : ℝ) ^ k := by simp [Z, r, round_eq]
  have hr (k : ℕ) : 0 ≤ r k ∧ r k ≤ (b : ℤ) ^ k := by
    have mono : Monotone (round : ℝ → ℤ) := fun x y h => by
      rw [round_eq, round_eq]
      exact Int.floor_mono (add_le_add_left h _)
    have lo := mono (mul_nonneg hz.1 (pow_nonneg hb₀.le k))
    have hi := mono (mul_le_of_le_one_left (pow_nonneg hb₀.le k) hz.2)
    rw [round_zero] at lo
    rw [← Nat.cast_pow, round_natCast, Nat.cast_pow] at hi
    exact ⟨lo, hi⟩
  have herr (k : ℕ) : |z - Z (k + 1)| ≤ 1 / 2 * ((b : ℝ) ^ k)⁻¹ := by
    have hp := pow_pos hb₀ k
    rw [hZ, sub_div' hp.ne', abs_div, abs_of_pos hp, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (abs_sub_round _) hp.le
  constructor
  · rintro (_ | k) hk
    · omega
    refine ⟨?_, herr k⟩
    rw [hZ]
    exact ⟨div_nonneg (by exact_mod_cast (hr k).1) (by positivity),
      (div_le_one (by positivity)).mpr (by exact_mod_cast (hr k).2)⟩
  let a : ℕ → ℤ
    | 0 => r 0
    | k + 1 => r (k + 1) - b * r k
  have step (k : ℕ) : Z (k + 1) - Z k = (a k : ℝ) * ((b : ℝ) ^ k)⁻¹ := by
    cases k with
    | zero => simp [a, hZ, show Z 0 = 0 from rfl]
    | succ k =>
      rw [hZ, hZ, pow_succ]
      simp only [a, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      field_simp
  have first : a 0 = 0 ∨ a 0 = 1 := by
    have h := hr 0
    rw [pow_zero] at h
    change r 0 = 0 ∨ r 0 = 1
    omega
  have bound (k : ℕ) : (a k).natAbs ≤ b / 2 := by
    cases k with
    | zero => omega
    | succ k =>
      simp only [a, r, pow_succ, ← mul_assoc]
      exact round_step_bound (by omega) _
  refine ⟨a, step, first, fun k _ => bound k, ?_⟩
  have hlt := inv_lt_one_of_one_lt₀ hb'
  have hge := summable_geometric_of_lt_one (inv_nonneg.mpr hb₀.le) hlt
  apply (hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr
  · simp_rw [← step, Finset.sum_range_sub, show Z 0 = 0 from rfl, sub_zero]
    apply (tendsto_add_atTop_iff_nat 1).mp
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [dist_comm _ z, Real.dist_eq]
    refine squeeze_zero (fun _ => abs_nonneg _) herr ?_
    simpa only [inv_pow, mul_zero] using hge.tendsto_atTop_zero.const_mul (1 / 2)
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (hge.mul_left ((b / 2 : ℕ) : ℝ))
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ((b : ℝ) ^ k)⁻¹), inv_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr (bound k)

end MathlibExt
