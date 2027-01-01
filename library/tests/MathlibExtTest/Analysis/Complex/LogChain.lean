/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.LogChain

open MathlibExt Set
open scoped Real

-- One turn around zero returns to 1, but the first and last branches differ there.
example :
    let L := fun t : ℝ => (t : ℂ) * (2 * π * Complex.I)
    let γ := fun t => Complex.exp (L t)
    let F := fun u z => L u + Complex.log (z / γ u)
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, F u 1 = 0 ∧ F v 1 = 2 * π * Complex.I := by
  intro L γ F
  have hL : ContinuousOn L (Icc 0 1) := by unfold L; fun_prop
  obtain ⟨n, t, u, hn, h₀, h₁, hlt, hcell, _⟩ :=
    logarithm_chain_of_continuous_lift γ L hL.cexp hL (fun _ _ => ⟨Complex.exp_ne_zero _, rfl⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hk := Nat.lt_succ_self k
  refine ⟨u 0, (hcell 0 hn).1, u k, (hcell k hk).1, ?_, ?_⟩
  · have h := ((hcell 0 hn).2.2.2 _ (left_mem_Icc.mpr (hlt 0 hn).le)).2
    simpa [F, γ, L, h₀] using h
  · have h := ((hcell k hk).2.2.2 _ (right_mem_Icc.mpr (hlt k hk).le)).2
    simpa [F, γ, L, h₁, Complex.exp_two_pi_mul_I] using h
