/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.SaddleNodeBifurcation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Testing the saddle-node bifurcation theorem

For the normal form `μ - x ^ 2` two equilibria of opposite sign appear for small positive `μ`, and
none for small negative `μ`.
-/

open Set

example : ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), (∀ μ ∈ Ioo (-ε) 0, ∀ x ∈ Ioo (-δ) δ, μ - x ^ 2 ≠ 0) ∧
    ∀ μ ∈ Ioo 0 ε, ∃ xm ∈ Ioo (-δ) 0, ∃ xp ∈ Ioo 0 δ,
      ∀ x ∈ Ioo (-δ) δ, μ - x ^ 2 = 0 ↔ x = xm ∨ x = xp := by
  let f (p : ℝ × ℝ) := p.2 - p.1 ^ 2
  have hD (x μ : ℝ) : deriv (fun u => f (u, μ)) x = -(2 * x) := by
    have h : HasDerivAt (fun u : ℝ => μ - u ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub μ
    exact h.deriv
  have hμ : deriv (fun μ => f (0, μ)) 0 = 1 := by
    have h : (fun μ : ℝ => f (0, μ)) = fun μ => μ := by funext μ; simp [f]
    rw [h]; exact (hasDerivAt_id 0).deriv
  have hxx : deriv (fun x => deriv (fun u => f (u, 0)) x) 0 = -2 := by
    simp only [hD]
    have h : HasDerivAt (fun x : ℝ => -(2 * x)) (-2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).fun_neg
    exact h.deriv
  obtain ⟨δ, hδ, ε, _, φ, _, _, _, _, _, _, _, _, hneg, _, ⟨ε₁, hε₁, hle, hpos⟩, _⟩ :=
    saddle_node_bifurcation univ f isOpen_univ trivial (by dsimp [f]; fun_prop) (by simp [f])
      (by rw [hD]; simp) (by rw [hμ]; norm_num) (by rw [hxx]; norm_num)
  have hσ : -Real.sign (deriv (fun x => deriv (fun u => f (u, 0)) x) 0 /
      deriv (fun μ => f (0, μ)) 0) = 1 := by
    rw [hxx, hμ, Real.sign_of_neg (by norm_num)]; norm_num
  refine ⟨δ, hδ, ε₁, hε₁, fun μ h => hneg μ ⟨by linarith [h.1], by linarith [h.2]⟩ ?_,
    fun μ h => ?_⟩
  · rw [hσ, one_mul]; exact h.2
  · obtain ⟨xm, hm, xp, hp, hz, _⟩ :=
      hpos μ ⟨by linarith [h.1], h.2⟩ (by rw [hσ, one_mul]; exact h.1)
    exact ⟨xm, hm, xp, hp, hz⟩
