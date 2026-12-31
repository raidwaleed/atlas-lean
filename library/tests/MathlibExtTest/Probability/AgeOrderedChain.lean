/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AgeOrderedChain
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open MeasureTheory Matrix AgeOrderedChain
open scoped ProbabilityTheory

namespace AgeOrderedChainTest

-- The first transition moves 0 to 1. Later transitions move 1 to 2 and leave 0 alone.
private def move (n : ℕ) (i : Fin 3) : Fin 3 :=
  if n = 0 then (if i = 0 then 1 else i) else (if i = 1 then 2 else i)

private noncomputable def P (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if move n i = j then 1 else 0

example : P 0 * P 1 ≠ P 1 * P 0 := by
  intro h
  have heq : (P 0 * P 1) 0 2 = (P 1 * P 0) 0 2 := congrArg (fun A => A 0 2) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at heq
  simp [Fin.sum_univ_succ, P, move] at heq

private def Z : ℕ → Unit → Fin 3
  | 0, _ => 0
  | 1, _ => 1
  | _ + 2, _ => 2

-- Starting at 0, the chain reaches the absorbing state at age 2. Most fibers are null.
example :
    let π := fun n i => (Measure.dirac ()).real (Z n ⁻¹' {i})
    π 2 = π 0 ᵥ* (P 0 * P 1) ∧ Monotone (fun n => π n 2) := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊤
  have hZ (n : ℕ) (i : Fin 3) : MeasurableSet[ℱ n] (Z n ⁻¹' {i}) := MeasurableSet.of_discrete
  have hP (n : ℕ) : P n ∈ rowStochastic ℝ (Fin 3) := by
    refine mem_rowStochastic_iff_sum.mpr ⟨fun i j => ?_, fun i => ?_⟩
    · unfold P
      split <;> simp
    · simp [P]
  have habs (n : ℕ) : ∀ d ∈ ({2} : Finset (Fin 3)), P n d d = 1 := by
    simp [P, move]
  have hstep (n : ℕ) (j : Fin 3) :
      (Measure.dirac ())[(Z (n + 1) ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) | ℱ n]
        =ᵐ[Measure.dirac ()] fun ω => P n (Z n ω) j := by
    have hmove : move n (Z n ()) = Z (n + 1) () := by
      match n with
      | 0 | 1 | _ + 2 => rfl
    have h : (Z (n + 1) ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) = fun _ => P n (Z n ()) j := by
      classical
      funext ω
      cases ω
      simp [Set.indicator_apply, P, hmove]
    rw [h, condExp_const (ℱ.le n)]
  have law := row_law_and_absorption hZ hP (Finset.singleton_nonempty 2) habs hstep
  exact ⟨by simpa [List.prod_range_succ] using law.1 2, by simpa using law.2⟩

end AgeOrderedChainTest
