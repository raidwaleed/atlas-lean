/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private def falling (p l k : ℕ) : ℤ := ∏ i ∈ range k, ((p : ℤ) - i * l)

-- Modulo any divisor of k! prime to l, divide the progression by its step.
-- The resulting product of k consecutive integers is zero modulo that divisor.
private theorem dvd_falling {l k m : ℕ} (hm : m ∣ k.factorial) (hc : Nat.Coprime l m) (p : ℕ) :
    (m : ℤ) ∣ falling p l k := by
  let : NeZero m := ⟨ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero k) hm⟩
  let a := ((l : ZMod m)⁻¹ * p).val
  have ha : (l : ZMod m) * a = p := by
    unfold a
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one _ hc, one_mul]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, falling]
  push_cast
  calc
    _ = ∏ i ∈ range k, ((l : ZMod m) * (a - i)) := by
      refine prod_congr rfl fun i _ => ?_
      rw [mul_sub, ha, mul_comm (l : ZMod m) i]
    _ = (l : ZMod m) ^ k * (descPochhammer (ZMod m) k).eval (a : ZMod m) := by
      rw [prod_mul_distrib, prod_const, card_range, descPochhammer_eval_eq_prod_range]
    _ = 0 := by
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hm, zero_mul, mul_zero]

private theorem falling_real (p k : ℕ) {l : ℕ} (hl : l ≠ 0) :
    (falling p l k : ℝ) = (l : ℝ) ^ k * (descPochhammer ℝ k).eval ((p : ℝ) / l) := by
  rw [descPochhammer_eval_eq_prod_range, show (l : ℝ) ^ k = ∏ _i ∈ range k, (l : ℝ) by simp]
  unfold falling
  push_cast
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_sub, mul_div_cancel₀ _ (by exact_mod_cast hl : (l : ℝ) ≠ 0), mul_comm (l : ℝ) i]

-- The denominator of the generalized binomial coefficient with argument p/l
-- is exactly l^(k + v_l(k!)) when l is prime and does not divide p.
public theorem binomial_clear {l : ℕ} (hl : l.Prime) (p k : ℕ) :
    ∃ b : ℤ, (l : ℝ) ^ (k + multiplicity l k.factorial) *
      ((descPochhammer ℝ k).eval ((p : ℝ) / l) / k.factorial) = b ∧
      (¬l ∣ p → ¬(l : ℤ) ∣ b) := by
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd l k.factorial
  have hc : Nat.Coprime l m := by
    apply hl.coprime_iff_not_dvd.mpr
    intro h
    have hp : l ^ (multiplicity l k.factorial + 1) ∣ k.factorial := by
      rw [pow_succ]
      exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hm.symm)
    exact Nat.not_succ_le_self _
      ((Nat.pow_dvd_iff_le_multiplicity hl.ne_one (Nat.factorial_ne_zero _)).mp hp)
  have hmd : m ∣ k.factorial := ⟨_, hm.trans (mul_comm _ _)⟩
  obtain ⟨b, hb⟩ := dvd_falling hmd hc p
  refine ⟨b, ?_, ?_⟩
  · have hmul : (falling p l k : ℝ) = (m : ℝ) * b := by exact_mod_cast hb
    have hfac : (k.factorial : ℝ) = (l : ℝ) ^ multiplicity l k.factorial * m := by
      exact_mod_cast hm
    rw [← mul_div_assoc, div_eq_iff (by positivity : (k.factorial : ℝ) ≠ 0), pow_add,
      mul_right_comm, ← falling_real p k hl.ne_zero, hmul, hfac]
    ring
  · intro hpl hbl
    have hbad : (l : ℤ) ∣ falling p l k := hb.symm ▸ dvd_mul_of_dvd_right hbl _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, falling] at hbad
    push_cast at hbad
    simp only [ZMod.natCast_self, mul_zero, sub_zero, prod_const, card_range] at hbad
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at hbad
    exact hpl (hl.dvd_of_dvd_pow hbad)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
