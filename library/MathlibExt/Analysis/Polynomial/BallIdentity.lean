/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Polynomial identities on Euclidean balls -/

open scoped Topology

namespace BallIdentity

/-- **Nonempty Euclidean balls are Zariski dense.** For any natural number `n`, including
zero, a real polynomial in `n` variables that vanishes at every point of an open Euclidean
ball of positive radius is the zero polynomial. -/
public theorem eq_zero_of_eval_ball (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (p : MvPolynomial (Fin n) ℝ)
    (h : ∀ x ∈ Metric.ball a ε, MvPolynomial.eval (fun i ↦ x i) p = 0) : p = 0 := by
  -- Pull back the Euclidean ball to obtain a product of infinite coordinate neighborhoods.
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hu : e.symm ⁻¹' Metric.ball a ε ∈ 𝓝 (e a) := by
    apply e.symm.continuous.continuousAt.preimage_mem_nhds
    rw [e.symm_apply_apply]
    exact Metric.ball_mem_nhds _ hε
  rw [nhds_pi] at hu
  obtain ⟨s, _, U, hU, hsub⟩ := Filter.mem_pi.mp hu
  refine MvPolynomial.funext_set U (fun i ↦ infinite_of_mem_nhds _ (hU i)) ?_
  intro x hx
  rw [map_zero]
  exact h (e.symm x) (hsub fun i _ ↦ hx i (Set.mem_univ i))

end BallIdentity
