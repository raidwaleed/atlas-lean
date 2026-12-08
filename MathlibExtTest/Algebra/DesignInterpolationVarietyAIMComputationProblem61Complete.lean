/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.DesignInterpolationVarietyAIMComputationProblem61Complete
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MvPolynomial
open MathlibExt.Algebra.DesignInterpolationVarietyAIMComputationProblem61Wanted

namespace MathlibExtTest.Algebra.DesignInterpolationVarietyAIMComputationProblem61Complete

/-- Positive test: `designInterpolationVarietyIsDesign_refuted` refutes Pistone's Question 47. -/
example : ¬ designInterpolationVarietyIsDesign :=
  designInterpolationVarietyIsDesign_refuted

/-- Positive test: `designInterpolationVarietyIsDesign_refuted` produces a dimension `d`,
design `D`, standard-monomial basis `B`, generators `G`, and representation `c` whose complex
zero locus differs from `D`. -/
example : ∃ (d : ℕ) (D : Finset (Fin d → ℚ)) (B G : Finset (Fin d →₀ ℕ))
    (c : (Fin d →₀ ℕ) → (Fin d →₀ ℕ) → ℚ),
    B.card = D.card ∧
    (∀ a : (Fin d →₀ ℕ) → ℚ, (∀ v ∈ D, eval v (∑ α ∈ B, monomial α (a α)) = 0) →
      ∀ α ∈ B, a α = 0) ∧
    (∀ α : Fin d →₀ ℕ, α ∈ B ↔ ∀ g ∈ G, ¬ g ≤ α) ∧
    (∀ g ∈ G, ∀ v ∈ D, eval v (interpolationDefect B g (c g)) = 0) ∧
    {z : Fin d → ℂ | ∀ g ∈ G, aeval z (interpolationDefect B g (c g)) = 0} ≠
      (fun v : Fin d → ℚ => fun i => (v i : ℂ)) '' (D : Set (Fin d → ℚ)) := by
  have h := designInterpolationVarietyIsDesign_refuted
  unfold designInterpolationVarietyIsDesign at h
  push Not at h
  exact h

/-- Genuine negative boundary test: in dimension `d = 1` with the 2-point design `D = {0, 1}`,
basis `B = {1, x}`, generator `G = {x^2}`, and defect `f = x^2 - x`, the complex zero locus
equals `D` exactly, showing that counterexamples genuinely require `d ≥ 2`. -/
example :
    let D : Finset (Fin 1 → ℚ) := {![0], ![1]}
    let B : Finset (Fin 1 →₀ ℕ) := {Finsupp.single 0 0, Finsupp.single 0 1}
    let G : Finset (Fin 1 →₀ ℕ) := {Finsupp.single 0 2}
    let c : (Fin 1 →₀ ℕ) → (Fin 1 →₀ ℕ) → ℚ :=
      fun _ α => if α = Finsupp.single 0 1 then 1 else 0
    {z : Fin 1 → ℂ | ∀ g ∈ G, aeval z (interpolationDefect B g (c g)) = 0} =
      (fun v : Fin 1 → ℚ => fun i => (v i : ℂ)) '' (D : Set (Fin 1 → ℚ)) := by
  intro D B G c
  have hne : (Finsupp.single (0 : Fin 1) 0) ≠ Finsupp.single 0 1 := by
    intro h; have := congrArg (fun f => f 0) h; simp at this
  have hnotmem : Finsupp.single (0 : Fin 1) 0 ∉ ({Finsupp.single (0 : Fin 1) 1} : Finset _) := by
    simpa [Finset.mem_singleton] using hne
  have haeval : ∀ z : Fin 1 → ℂ,
      aeval z (interpolationDefect B (Finsupp.single 0 2) (c (Finsupp.single 0 2))) =
        (z 0) ^ 2 - z 0 := by
    intro z
    simp only [interpolationDefect, B, Finset.sum_insert hnotmem, Finset.sum_singleton,
      map_sub, map_add, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_one, c, hne, ↓reduceIte, Finsupp.single_eq_same, map_one, map_zero]
    ring
  ext z
  simp only [Set.mem_ofPred_eq, G, Finset.mem_singleton, forall_eq, haeval,
    Set.mem_image, D, Finset.mem_coe, Finset.mem_insert]
  constructor
  · intro hz
    have hfac : z 0 * (z 0 - 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hfac with h0 | h1
    · refine ⟨![0], Or.inl rfl, ?_⟩
      ext i; fin_cases i; simpa using h0.symm
    · refine ⟨![1], Or.inr rfl, ?_⟩
      ext i; fin_cases i; simp [sub_eq_zero.mp h1]
  · rintro ⟨v, rfl | rfl, rfl⟩ <;> simp

end MathlibExtTest.Algebra.DesignInterpolationVarietyAIMComputationProblem61Complete
