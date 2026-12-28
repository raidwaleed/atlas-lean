/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.CofactorBlocks
public import MathlibExt.NumberTheory.DenseEgyptian.PrimeBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive density of fifth-root-smooth squarefree fillers

The induction increases `u` by one half. When `p > x^(1/(u+1))`, the old
cutoff `(x/p)^(1/u)` is strictly smaller than `p`. Each counted product thus
has one distinguished largest prime.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Filter Topology Finset Real

private def BlockDensity (u : ℝ) : Prop := ∃ c > 0, ∀ᶠ x : ℝ in atTop,
  c * x ≤ ((smoothSquarefreeBlock x (x ^ (1 / u))).card : ℝ)

private theorem cofactor_cutoff_lt {u x p : ℝ} (hu : 0 < u) (hx : 0 < x)
    (hp : x ^ (1 / (u + 1)) < p) : (x / p) ^ (1 / u) < p := by
  have hp₀ := (rpow_pos_of_pos hx _).trans hp
  have hup : 0 < u + 1 := by linarith
  have h := rpow_lt_rpow (rpow_nonneg hx.le _) hp hup
  rw [← rpow_mul hx.le, one_div_mul_cancel hup.ne', rpow_one, rpow_add_one hp₀.ne'] at h
  have h' := rpow_lt_rpow (div_nonneg hx.le hp₀.le) ((div_lt_iff₀ hp₀).mpr h) (one_div_pos.mpr hu)
  simpa only [← rpow_mul hp₀.le, mul_one_div_cancel hu.ne', rpow_one] using h'

private theorem half_step {u : ℝ} (hu : 1 ≤ u) (H : BlockDensity u) :
    BlockDensity (u + 1 / 2) := by
  let a := 1 / (u + 1)
  let b := 1 / (u + 1 / 2)
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a < b := one_div_lt_one_div_of_lt (by positivity) (by linarith : u + 1 / 2 < u + 1)
  have hb₁ : b < 1 := (div_lt_one (by linarith : 0 < u + 1 / 2)).mpr (by linarith)
  obtain ⟨c, hc, hcount⟩ := H
  obtain ⟨T, hT⟩ := eventually_atTop.mp hcount
  let d := (b - a) / (6 * b)
  have hd : 0 < d := div_pos (sub_pos.mpr hab) (by positivity)
  refine ⟨c * d, mul_pos hc hd, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_prime_band_reciprocal ha hab,
    (tendsto_rpow_atTop (sub_pos.mpr hb₁)).eventually_ge_atTop T] with x hx hband hsize
  have hx₀ := zero_lt_one.trans hx
  let P := Nat.primesLE ⌊x ^ b⌋₊ \ Nat.primesLE ⌊x ^ a⌋₊
  let z := fun p : ℕ ↦ (x / p) ^ (1 / u)
  have endpoints {p : ℕ} (hp : p ∈ P) : p.Prime ∧ x ^ a < p ∧ (p : ℝ) ≤ x ^ b := by
    obtain ⟨hi, hlo⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨h₂, hprime⟩ := Nat.mem_primesLE.mp hi
    refine ⟨hprime, (Nat.floor_lt (rpow_nonneg hx₀.le a)).mp ?_, ?_⟩
    · exact lt_of_not_ge fun hl ↦ hlo (Nat.mem_primesLE.mpr ⟨hl, hprime⟩)
    · exact (Nat.cast_le.mpr h₂).trans (Nat.floor_le (rpow_nonneg hx₀.le b))
  have hcof := sum_cofactor_card_le_block hx₀.le P z (Z := x ^ b) fun p hp ↦
    ⟨(endpoints hp).1, cofactor_cutoff_lt hu₀ hx₀ (endpoints hp).2.1, (endpoints hp).2.2⟩
  calc
    c * d * x = (c * x) * d := by ring
    _ ≤ (c * x) * ∑ p ∈ P, (1 : ℝ) / p := mul_le_mul_of_nonneg_left hband (mul_pos hc hx₀).le
    _ = ∑ p ∈ P, c * (x / p) := by simp [mul_sum, div_eq_mul_inv, mul_assoc]
    _ ≤ ∑ p ∈ P, ((smoothSquarefreeBlock (x / p) (z p)).card : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr (endpoints hp).1.pos
      apply hT
      calc
        T ≤ x ^ (1 - b) := hsize
        _ = x / x ^ b := by rw [rpow_sub hx₀, rpow_one]
        _ ≤ x / p := div_le_div_of_nonneg_left hx₀.le hp₀ (endpoints hp).2.2
    _ ≤ _ := by exact_mod_cast hcof

private theorem density_half_nat (j : ℕ) : BlockDensity (1 + (j : ℝ) / 2) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_div, add_zero]
    refine ⟨(6 / Real.pi ^ 2) / 4, by positivity, ?_⟩
    simpa only [div_one, rpow_one] using eventually_card_full_squarefree_block
  | succ j ih =>
    convert half_step (by linarith [Nat.cast_nonneg (α := ℝ) j] : 1 ≤ 1 + (j : ℝ) / 2) ih using 1
    push_cast
    ring

/-- A fixed positive fraction of the integers in `(x/2, x]` are squarefree and have no
prime factor exceeding `x^(1/5)`, for all sufficiently large real `x`. -/
public theorem fifth_root_filler_density : ∃ c > 0, ∀ᶠ x : ℝ in atTop,
    c * x ≤ ((smoothSquarefreeBlock x (x ^ (1 / 5 : ℝ))).card : ℝ) := by
  have h := density_half_nat 8
  norm_num only [Nat.cast_ofNat, show (1 : ℝ) + 8 / 2 = 5 by norm_num] at h
  exact h

end MathlibExt.NumberTheory.DenseEgyptian
