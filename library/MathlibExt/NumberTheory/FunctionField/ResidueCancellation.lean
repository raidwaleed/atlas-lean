/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Cancellation from one-sided bounds on unit fibers

Subtract a common upper bound for the sizes of the fibers over units. After summing,
the only additional cost is the number of arguments mapping to nonunits.
-/

open Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {R K : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Fintype K]

/-- If every unit fiber of a map `t` into a finite commutative ring has size at most
`(|K| + B)/|Rˣ|` and at most `d` arguments map to nonunits, the sum of any nonprincipal
complex multiplicative character on `t` has norm at most `B+d`. -/
public theorem norm_sum_le_of_unit_fibers (t : K → R) (χ : MulChar R ℂ) (hχ : χ ≠ 1)
    (B : ℝ) (d : ℕ) (he : ∀ y : Rˣ, (Fintype.card Rˣ : ℝ) * #{x : K | t x = y} ≤
      Fintype.card K + B)
    (hd : #{x : K | ¬ IsUnit (t x)} ≤ d) : ‖∑ x, χ (t x)‖ ≤ B + d := by
  classical
  let r := Fintype.card Rˣ
  let Q := Fintype.card K
  let U := (univ : Finset R).filter IsUnit
  let N (y : R) := #{x : K | t x = y}
  let b := ((Q : ℝ) + B) / r
  have hr : 0 < r := Fintype.card_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hu : U.card = r := by
    have hh : U = (univ : Finset Rˣ).map ⟨((↑) : Rˣ → R), Units.val_injective⟩ := by
      ext y
      simp [U, IsUnit]
    rw [hh, card_map, card_univ]
  have hsum : ∑ y ∈ U, χ y = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hχ]
    exact sum_subset (filter_subset _ _) fun y hy hy' => χ.map_nonunit
      (fun h => hy' (mem_filter.mpr ⟨hy, h⟩))
  have heq : ∑ x, χ (t x) = ∑ y ∈ U, ((N y : ℂ) - b) * χ y := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hsum, mul_zero, sub_zero]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := t) (fun _ _ => mem_univ _)]
    symm
    refine Eq.trans ?_ (sum_subset (filter_subset IsUnit univ) ?_)
    · refine sum_congr rfl fun y _ => ?_
      rw [← nsmul_eq_mul, show N y = _ from rfl, ← sum_const]
      exact sum_congr rfl fun x hx => congrArg χ (mem_filter.mp hx).2.symm
    · intro y hy hy'
      refine sum_eq_zero fun x hx => χ.map_nonunit ?_
      rw [(mem_filter.mp hx).2]
      exact fun h => hy' (mem_filter.mpr ⟨hy, h⟩)
  have hN : (∑ y ∈ U, N y) + #{x : K | ¬ IsUnit (t x)} = Q := by
    unfold N
    rw [sum_card_fiberwise_eq_card_filter]
    simp only [U, mem_filter, mem_univ, true_and]
    exact (card_filter_add_card_filter_not _).trans card_univ
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ y ∈ U, (b - (N y : ℝ)) := by
      refine sum_congr rfl fun y hy => ?_
      have hunit := (mem_filter.mp hy).2
      have h1 : ‖χ y‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := r) (by
        have hy' : hunit.unit ^ r = 1 := pow_card_eq_one
        rw [← map_pow, show y ^ r = 1 from congrArg Units.val hy', map_one])
        hr.ne'
      have hb : (N y : ℝ) ≤ b := (le_div_iff₀ hr').mpr (by rw [mul_comm]; exact he hunit.unit)
      rw [norm_mul, h1, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hb), neg_sub]
    _ ≤ B + d := by
      rw [sum_sub_distrib, sum_const, hu, nsmul_eq_mul, ← Nat.cast_sum]
      unfold b
      rw [mul_div_cancel₀ _ hr'.ne']
      have hle : Q ≤ (∑ y ∈ U, N y) + d := hN.symm.trans_le (Nat.add_le_add_left hd _)
      have hle' : (Q : ℝ) ≤ ↑(∑ y ∈ U, N y) + (d : ℝ) := by exact_mod_cast hle
      linarith

end MetaMathlibExt.PolynomialCharacter
