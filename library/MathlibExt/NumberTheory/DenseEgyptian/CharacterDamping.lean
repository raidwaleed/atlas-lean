/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Damping of a single cyclic character factor

Use the representative of least absolute value to put the cosine argument in
`[-π,π]`, where a uniform quadratic deficit is available.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Real

/-- Absolute value of the least signed representative, expressed as a fraction of the modulus. -/
@[expose] public noncomputable def phaseDistance {n : ℕ} (z : ZMod n) : ℝ :=
  (z.valMinAbs.natAbs : ℝ) / n

private theorem character_eq_exp {n : ℕ} [NeZero n] (z : ZMod n) :
    ZMod.stdAddChar z = Complex.exp ((↑(2 * π * (z.valMinAbs : ℝ) / n) : ℂ) * Complex.I) := by
  calc
    _ = ZMod.stdAddChar ((z.valMinAbs : ℤ) : ZMod n) := by rw [ZMod.coe_valMinAbs]
    _ = _ := by rw [ZMod.stdAddChar_coe]; push_cast; congr 1; ring

/-- The squared norm of one plus the standard character is at most
`4 * exp(-4 * d²)`, where `d` is the fractional least-representative distance. -/
public theorem cyclic_factor_bound {n : ℕ} [NeZero n] (z : ZMod n) :
    ‖1 + ZMod.stdAddChar z‖ ^ 2 ≤ 4 * exp (-4 * phaseDistance z ^ 2) := by
  let t := 2 * π * (z.valMinAbs : ℝ) / n
  have hn : 0 < n := NeZero.pos n
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr : ((z.valMinAbs.natAbs : ℕ) : ℝ) = |(z.valMinAbs : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  have hsmall : 2 * |(z.valMinAbs : ℝ)| ≤ n := by
    rw [← hr]
    have h := ZMod.natAbs_valMinAbs_le z
    exact_mod_cast (show 2 * z.valMinAbs.natAbs ≤ n by omega)
  have ht : |t| ≤ π := by
    dsimp [t]
    rw [abs_div, abs_mul, abs_of_pos (mul_pos (by norm_num) pi_pos), abs_of_pos hn₀]
    apply (div_le_iff₀ hn₀).mpr
    linarith only [mul_le_mul_of_nonneg_left hsmall pi_pos.le]
  have hcos := Real.cos_le_one_sub_mul_cos_sq ht
  have he : (2 / π ^ 2) * t ^ 2 = 8 * phaseDistance z ^ 2 := by
    dsimp [t, phaseDistance]
    rw [hr]
    simp only [div_pow, sq_abs]
    field_simp [pi_ne_zero]
    ring
  rw [he] at hcos
  have hchi := character_eq_exp z
  change ZMod.stdAddChar z = Complex.exp ((t : ℂ) * Complex.I) at hchi
  have hnorm : ‖ZMod.stdAddChar z‖ = 1 := hchi ▸ Complex.norm_exp_ofReal_mul_I t
  have hre : (ZMod.stdAddChar z).re = cos t := hchi ▸ Complex.exp_ofReal_mul_I_re t
  have hsq : ‖1 + ZMod.stdAddChar z‖ ^ 2 = 2 + 2 * cos t := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, Complex.normSq_eq_norm_sq, hnorm,
      one_mul, Complex.conj_re, hre]
    norm_num
  rw [hsq]
  linarith only [hcos, Real.add_one_le_exp (-4 * phaseDistance z ^ 2)]

end MathlibExt.NumberTheory.DenseEgyptian
