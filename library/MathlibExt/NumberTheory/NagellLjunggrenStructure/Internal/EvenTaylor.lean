/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Set

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- The Taylor polynomial of the real power about a positive argument, with
-- the first omitted term evaluated at an intermediate point.
public theorem rpow_expansion {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : y ≠ x)
    (a : ℝ) (s : ℕ) :
    ∃ t ∈ uIoo y x, x ^ a - ∑ k ∈ range (s + 1),
      (descPochhammer ℝ k).eval a / k.factorial * (x - y) ^ k * y ^ (a - k) =
      (descPochhammer ℝ (s + 1)).eval a / (s + 1).factorial * (x - y) ^ (s + 1) *
        t ^ (a - (s + 1 : ℕ)) := by
  have hf : ContDiffOn ℝ (s + 1) (fun z : ℝ => z ^ a) (uIcc y x) := by
    intro z hz
    have hz0 : 0 < z := (lt_min hy hx).trans_le hz.1
    exact (Real.contDiffAt_rpow_const_of_ne hz0.ne').contDiffWithinAt
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := s) hne hf
  refine ⟨t, ht, ?_⟩
  rw [taylor_within_apply, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const] at he
  convert he using 2
  · apply sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        (Real.contDiffAt_rpow_const_of_ne hy.ne') left_mem_uIcc,
      iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, smul_eq_mul]
    ring
  · ring

-- At distance one the first omitted term is largest at the smaller argument.
public theorem rpow_expansion_step {x y a : ℝ} {s : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : |x - y| = 1) (ha : (s : ℝ) ≤ a) (ha' : a ≤ (s + 1 : ℕ)) :
    |x ^ a - ∑ k ∈ range (s + 1),
      (descPochhammer ℝ k).eval a / k.factorial * (x - y) ^ k * y ^ (a - k)| ≤
      min y x ^ (a - (s + 1 : ℕ)) := by
  obtain ⟨t, ht, he⟩ := rpow_expansion hx hy (by rintro rfl; simp at hxy) a s
  have hmin := lt_min hy hx
  have ht0 : 0 < t := hmin.trans ht.1
  have hlo : ((s + 1 : ℕ) : ℝ) - 1 ≤ a := by simpa using ha
  have hd : 0 ≤ (descPochhammer ℝ (s + 1)).eval a := descPochhammer_nonneg hlo
  have hle : (descPochhammer ℝ (s + 1)).eval a ≤ (s + 1).factorial := by
    have h := monotoneOn_descPochhammer_eval (S := ℝ) (s + 1) hlo (hlo.trans ha') ha'
    dsimp only at h
    rwa [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self] at h
  have hc : (descPochhammer ℝ (s + 1)).eval a / (s + 1).factorial ≤ 1 :=
    (div_le_one (by positivity)).mpr hle
  rw [he, abs_mul, abs_mul, abs_pow, hxy, one_pow, mul_one,
    abs_of_nonneg (div_nonneg hd (by positivity)), abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
  exact (mul_le_of_le_one_left (by positivity) hc).trans
    (Real.rpow_le_rpow_of_nonpos hmin ht.1.le (sub_nonpos.mpr ha'))

public theorem rpow_expansion_bound {x a : ℝ} {s : ℕ} (hx : 1 ≤ x)
    (ha : (s : ℝ) ≤ a) (ha' : a ≤ (s + 1 : ℕ)) :
    |x ^ a - ∑ k ∈ range (s + 1),
      (descPochhammer ℝ k).eval a / k.factorial * (-1) ^ k * (x + 1) ^ (a - k)| ≤ 1 := by
  have h := rpow_expansion_step (x := x) (y := x + 1) (by linarith) (by linarith)
    (by simp) ha ha'
  simp only [show x - (x + 1) = -1 by ring, min_eq_right (by linarith : x ≤ x + 1)] at h
  exact h.trans (Real.rpow_le_one_of_one_le_of_nonpos hx (sub_nonpos.mpr ha'))

end MetaMathlibExt.NagellLjunggrenStructure.Internal
