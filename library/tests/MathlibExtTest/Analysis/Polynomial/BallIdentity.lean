/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.BallIdentity

open BallIdentity

/-- With no variables the only evaluation already determines the polynomial. -/
example (p : MvPolynomial (Fin 0) ℝ) (h : MvPolynomial.eval 0 p = 0) : p = 0 := by
  apply eq_zero_of_eval_ball 0 0 1 zero_lt_one
  intro x _
  rwa [Subsingleton.elim (fun i ↦ x i) (0 : Fin 0 → ℝ)]

/-- Two polynomials agreeing on a ball agree as formal polynomials. -/
example {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (p q : MvPolynomial (Fin n) ℝ)
    (h : ∀ x ∈ Metric.ball a ε, MvPolynomial.eval (fun i ↦ x i) p =
      MvPolynomial.eval (fun i ↦ x i) q) : p = q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_ball n a ε hε
  intro x hx
  rw [map_sub, h x hx, sub_self]
