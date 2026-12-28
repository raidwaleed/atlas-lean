/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.CharacterDamping
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Character cancellation for unit-fraction cofactors

A missing residue would annihilate the full character sum by orthogonality. For
cofactor sets with sufficiently dispersed phases the nonzero frequencies cannot
cancel its zero-frequency term.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Real

private noncomputable def kernel {n : ℕ} [NeZero n] (M : Finset ℕ) (h : ZMod n) : ℂ :=
  ∏ m ∈ M, (1 + ZMod.stdAddChar (h * (m : ZMod n)⁻¹))

private theorem kernel_norm {n : ℕ} [NeZero n] (M : Finset ℕ) (h : ZMod n)
    (henergy : log n ≤ 2 * ∑ m ∈ M, phaseDistance (h * (m : ZMod n)⁻¹) ^ 2) :
    ‖kernel M h‖ ≤ (2 : ℝ)^M.card / n := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos n)
  let e := fun m : ℕ ↦ phaseDistance (h * (m : ZMod n)⁻¹) ^ 2
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
  calc
    ‖kernel M h‖^2 = ∏ m ∈ M, ‖1 + ZMod.stdAddChar (h * (m : ZMod n)⁻¹)‖^2 := by
      rw [kernel, norm_prod, prod_pow]
    _ ≤ ∏ m ∈ M, 4 * exp (-4 * e m) := prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
      (fun m _ ↦ cyclic_factor_bound _)
    _ = (4 : ℝ)^M.card * exp (-4 * ∑ m ∈ M, e m) := by
      rw [prod_mul_distrib, prod_const, mul_sum, exp_sum]
    _ ≤ (4 : ℝ)^M.card * exp (-(2 * log n)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      change log n ≤ 2 * ∑ m ∈ M, e m at henergy
      linarith
    _ = _ := by
      rw [exp_neg, show 2 * log (n : ℝ) = (↑(2 : ℕ) : ℝ) * log n by norm_num,
        exp_nat_mul, exp_log hn, div_pow, show (4 : ℝ) = 2 ^ 2 by norm_num,
        ← pow_mul, Nat.mul_comm 2 M.card, pow_mul, div_eq_mul_inv]

private theorem subset_product {n : ℕ} [NeZero n] (h : ZMod n) (U : Finset ℕ) :
    (∏ m ∈ U, ZMod.stdAddChar (h * (m : ZMod n)⁻¹)) =
      ZMod.stdAddChar (h * ∑ m ∈ U, (m : ZMod n)⁻¹) := by
  induction U using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert m U hm ih => rw [sum_insert hm, prod_insert hm, mul_add, AddChar.map_add_eq_mul, ih]

/-- For the inverse cofactor weights modulo a nonzero `n`, if the sum of squared fractional
phase distances is at least `(log n)/2` at every nonzero frequency, every residue is realized
by a subset of the cofactor set. -/
public theorem exists_inverse_subset_of_phase_sum {n : ℕ} [NeZero n] (M : Finset ℕ)
    (hen : ∀ h : ZMod n, h ≠ 0 → log n ≤ 2 * ∑ m ∈ M, phaseDistance (h * (m : ZMod n)⁻¹) ^ 2)
    (a : ZMod n) : ∃ U ⊆ M, (∑ m ∈ U, (m : ZMod n)⁻¹) = a := by
  by_contra! hmiss
  let F := fun h : ZMod n ↦ ZMod.stdAddChar (-(h * a)) * kernel M h
  have hsum : ∑ h, F h = 0 := calc
    _ = ∑ h : ZMod n, ∑ U ∈ M.powerset, ZMod.stdAddChar (h * ((∑ m ∈ U, (m : ZMod n)⁻¹) - a)) := by
      apply sum_congr rfl
      intro h _
      dsimp only [F, kernel]
      rw [prod_one_add, mul_sum]
      apply sum_congr rfl
      intro U _
      rw [subset_product, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg, add_comm]
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro U hU
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n)]
      simp [sub_ne_zero.mpr (hmiss U (mem_powerset.mp hU))]
  have hzero : F 0 = (2 : ℂ)^M.card := by norm_num [F, kernel, AddChar.map_zero_eq_one]
  let T : Finset (ZMod n) := univ.erase 0
  have he : ∑ h ∈ T, F h = -(2 : ℂ)^M.card := by
    have H := sum_erase_add univ F (mem_univ (0 : ZMod n))
    rw [hsum, hzero] at H
    exact eq_neg_of_add_eq_zero_left H
  have hcard : T.card = n - 1 := by simp [T, card_erase_of_mem, ZMod.card]
  have hn : 0 < n := NeZero.pos n
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbound : (2 : ℝ)^M.card ≤ (T.card : ℝ) * (2^M.card / n) := calc
    _ = ‖∑ h ∈ T, F h‖ := by rw [he]; simp
    _ ≤ ∑ h ∈ T, ‖F h‖ := norm_sum_le ..
    _ ≤ ∑ _ ∈ T, 2^M.card / (n : ℝ) := by
      apply sum_le_sum
      intro h hh
      simpa [F, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe] using
        kernel_norm M h (hen h (mem_erase.mp hh).1)
    _ = _ := by simp
  rw [hcard, Nat.cast_sub hn, Nat.cast_one] at hbound
  have h := (le_div_iff₀ hn₀).mp (by simpa only [mul_div_assoc] using hbound :
    (2 : ℝ)^M.card ≤ (((n : ℝ) - 1) * 2^M.card) / n)
  nlinarith [show (0 : ℝ) < 2^M.card by positivity]

end MathlibExt.NumberTheory.DenseEgyptian
