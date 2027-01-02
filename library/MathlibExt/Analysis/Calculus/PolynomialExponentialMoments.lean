/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial exponential moments

`MathlibExt.integral_polynomial_mul_exp_unit` evaluates the integral on the real unit interval
in terms of the polynomial and its derivatives at the endpoints.
-/

open Polynomial

namespace MathlibExt

/-- **Integral of a polynomial times an exponential.** For a complex polynomial $f$ of degree at
most $n \in \mathbb{N}$ and a nonzero $z \in \mathbb{C}$,
$$
\int_0^1 f(x)e^{zx}\,dx = \sum_{j=0}^n (-1)^j \frac{f^{(j)}(1)e^z-f^{(j)}(0)}{z^{j+1}}.
$$ -/
public theorem integral_polynomial_mul_exp_unit (n : ℕ) (f : ℂ[X]) (z : ℂ)
    (hf : f.natDegree ≤ n) (hz : z ≠ 0) :
    (∫ x in (0 : ℝ)..1, f.eval (x : ℂ) * Complex.exp (z * x)) =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j *
        (((derivative^[j] f).eval 1 * Complex.exp z - (derivative^[j] f).eval 0) /
          z ^ (j + 1)) := by
  let A (j : ℕ) (x : ℂ) :=
    (-1 : ℂ) ^ j * ((derivative^[j] f).eval x * Complex.exp (z * x)) / z ^ j
  -- Consecutive terms cancel when we differentiate the sum of A j / z.
  have step (x : ℂ) (j : ℕ) : HasDerivAt (fun y ↦ A j y / z) (A j x - A (j + 1) x) x := by
    have hp := (derivative^[j] f).hasDerivAt x
    have he := ((hasDerivAt_id' x).const_mul z).cexp
    convert! (((hp.fun_mul he).const_mul ((-1 : ℂ) ^ j)).div_const (z ^ j)).div_const z using 1
    simp only [A, Function.iterate_succ_apply', pow_succ, mul_one]
    field_simp
    ring
  have prim (x : ℝ) : HasDerivAt (fun y : ℝ ↦ ∑ j ∈ Finset.range (n + 1), A j y / z)
      (f.eval (x : ℂ) * Complex.exp (z * x)) x := by
    have h := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (fun j _ ↦ step x j)
    rw [Finset.sum_range_sub' (fun j ↦ A j x)] at h
    simpa [A, iterate_derivative_eq_zero (Nat.lt_succ_of_le hf)] using h.comp_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ prim x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [A, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero,
    pow_succ]
  ring

end MathlibExt
