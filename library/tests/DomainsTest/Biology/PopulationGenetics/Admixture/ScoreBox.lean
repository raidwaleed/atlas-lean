/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Admixture.ScoreBox

open Set Matrix ScoreBox MathlibExt.Biology.PopulationGenetics.QpGraph

-- With no weights and no edges, both feasible sets are singletons.
example (B : Matrix (Fin 1) (Fin 0) (MvPolynomial (Fin 0) ℝ)) :
    (Icc 0 1 : Set (Fin 0 → ℝ)) = {0} ∧
    (Icc 0 (fun _ => (2 : ℝ)) : Set (Fin 0 → ℝ)) = {0} ∧
    ∀ a l, B.map (MvPolynomial.eval a) *ᵥ l = 0 := by
  have h := continuous_and_attained 0 1 B 2 PosDef.one zero_lt_two
  exact ⟨h.2.2.1 rfl, h.2.2.2.1 inferInstance⟩

-- A one-row design loses rank at the zero weight. The extended profile there is finite.
example (f : Fin 1 → ℝ) :
    let B : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 1) ℝ) := of fun _ _ => MvPolynomial.X 0
    let M := fun a => B.map (MvPolynomial.eval a)
    let K : Set (Fin 2 → ℝ) := Icc 0 1
    profileScore (scoreS1 1 f) M K 0 = (scoreS1 1 f 0 : EReal) := by
  intro B M K
  have h := continuous_profile_joint_max f 1 B 1 PosDef.one one_pos
  have h0 : (0 : Fin 1 → ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  obtain ⟨l, _, he⟩ := (continuous_and_attained f 1 B 1 PosDef.one one_pos).2.1 0 h0
  have hM : M 0 = 0 := by ext; simp [M, B]
  refine (h.2.1 0 h0).trans (EReal.coe_eq_coe_iff.mpr (he.symm.trans ?_))
  change scoreS1 1 f (M 0 *ᵥ l) = scoreS1 1 f 0
  rw [hM, zero_mulVec]

-- With no statistics the real profile is zero, even for nonempty weight and edge sets.
example (B : Matrix (Fin 0) (Fin 2) (MvPolynomial (Fin 1) ℝ)) (a : Fin 1 → ℝ) :
    let K : Set (Fin 2 → ℝ) := Icc 0 1
    (⨆ l : K, scoreS1 1 0 (B.map (MvPolynomial.eval a) *ᵥ l.val)) = 0 :=
  (continuous_profile_joint_max 0 1 B 1 PosDef.one one_pos).2.2.2.2.2 inferInstance a
