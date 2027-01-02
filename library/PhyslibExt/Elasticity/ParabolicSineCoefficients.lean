/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Sine coefficients of the parabolic deflection

## i. Overview

For a positive integer `n`, twice the integral of `x (x - 1) / 10 * sin (n π x)` over `[0, 1]` is
zero if `n` is even and `-4 / (5 π³ n³)` if `n` is odd. The proof evaluates an antiderivative at `0`
and at `1`.

## ii. Key results

- `BeamModes.sineCoeff_parabolicDeflection`: the value of the coefficient.

## iii. Table of contents

- A. The theorem

## iv. References

- J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (not read; unverified)
-/

public section

namespace BeamModes

/-! ## A. The theorem -/

/-- For each positive integer $n$, the coefficient of $\sin(n\pi x)$ for the deflection
$f(x) = x(x-1)/10$ on $[0,1]$, normalised as twice the integral of $f(x)\sin(n\pi x)$
over that interval, is zero for even $n$ and $-4/(5\pi^3 n^3)$ for odd $n$.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, 6th ed., v6.12
(§5.2, Example 5.2.1, p. 284; §4.4.2, Theorem 4.4.1, p. 220;
§4.6, Example 4.6.1, p. 236)][lebl2026diffyqs] (not read; unverified). -/
theorem sineCoeff_parabolicDeflection (n : ℕ+) :
    2 * (∫ x in (0 : ℝ)..1, x * (x - 1) / 10 * Real.sin ((n : ℝ) * Real.pi * x)) =
      if Even (n : ℕ) then 0 else -4 / (5 * Real.pi ^ 3 * (n : ℝ) ^ 3) := by
  have ha : ((n : ℝ) * Real.pi) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast n.ne_zero) Real.pi_ne_zero
  set a := (n : ℝ) * Real.pi with hadef
  -- an antiderivative
  have hF (x : ℝ) : HasDerivAt (fun x => -(x * (x - 1)) / (10 * a) * Real.cos (a * x) +
      (2 * x - 1) / (10 * a ^ 2) * Real.sin (a * x) + 1 / (5 * a ^ 3) * Real.cos (a * x))
      (x * (x - 1) / 10 * Real.sin (a * x)) x := by
    have hx := hasDerivAt_id x
    have hl : HasDerivAt (fun x => a * x) a x := by simpa using hx.const_mul a
    have h1 := ((hx.mul (hx.sub_const 1)).neg.div_const (10 * a)).mul hl.cos
    have h2 := (((hx.const_mul 2).sub_const 1).div_const (10 * a ^ 2)).mul hl.sin
    have h3 := hl.cos.const_mul (1 / (5 * a ^ 3))
    refine ((h1.add h2).add h3).congr_deriv ?_
    simp only [id, Pi.mul_apply, Pi.neg_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsin : Real.sin (a * 1) = 0 := by rw [mul_one]; exact Real.sin_nat_mul_pi n
  have hcos : Real.cos (a * 1) = (-1) ^ (n : ℕ) := by rw [mul_one]; exact Real.cos_nat_mul_pi n
  rw [hsin, hcos, mul_zero, mul_zero a, Real.sin_zero, Real.cos_zero]
  have hpi := Real.pi_ne_zero
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  split_ifs with he
  · rw [he.neg_one_pow]
    ring
  · rw [(Nat.not_even_iff_odd.1 he).neg_one_pow, hadef]
    field_simp
    ring

end BeamModes
