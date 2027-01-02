/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AnalyticConnectionDeRhamData

/-!
# Differential and restriction of the coordinate section

For the rank-one matrix `A(z) = z` on the whole line, the differential sends `f(z) = z` to
`1 - z²`. Restricting `f` to the complement of `2` preserves its value at `1` and sets its
representative to zero at `2`.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.AnalyticConnectionDeRhamData

open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted

private abbrev coordinateMatrix : Matrix (Fin 1) (Fin 1) RationalFunctions :=
  Matrix.of fun _ _ ↦ RatFunc.X

private theorem poleFree : PolesWithin ∅ coordinateMatrix := by
  intro z _ i j
  simp [coordinateMatrix]

private theorem wholeLine : ambientOpen ∅ ⊤ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  exact ⟨⟨z, Finset.notMem_empty z⟩, trivial, rfl⟩

private def coordinate : holomorphicSections ∅ 1 ⊤ :=
  ⟨fun z ↦ WithLp.toLp 2 fun _ ↦ z, fun z hz ↦ (hz (wholeLine.symm ▸ Set.mem_univ z)).elim,
    fun _ _ _ ↦ differentiableWithinAt_id⟩

example (z : ℂ) :
    let D := analytic_connection_deRham_data ∅ 1 coordinateMatrix poleFree
    let s := (D.functionSections ⊤).symm coordinate
    (D.formSections ⊤ (D.differential.hom.app (.op ⊤) s)).1 z 0 = 1 - z ^ 2 := by
  dsimp only
  rw [AnalyticConnectionDeRhamData.differential_normalization _ _ _ _ (wholeLine.symm ▸ trivial),
    LinearEquiv.apply_symm_apply, wholeLine]
  simp [coordinate, coordinateMatrix, evaluatedAt, evaluated, Matrix.mulVec, dotProduct, pow_two]

private def awayFromTwo : TopologicalSpace.Opens (puncturedLine ∅) :=
  ⟨Subtype.val ⁻¹' ({2} : Set ℂ)ᶜ, isClosed_singleton.isOpen_compl.preimage continuous_subtype_val⟩

example :
    let D := analytic_connection_deRham_data ∅ 1 coordinateMatrix poleFree
    let s := (D.functionSections ⊤).symm coordinate
    let t := D.functions.obj.map (CategoryTheory.homOfLE (le_top (a := awayFromTwo))).op s
    (D.functionSections awayFromTwo t).1 1 0 = 1 ∧ (D.functionSections awayFromTwo t).1 2 = 0 := by
  intro D s t
  constructor
  · have h1 : 1 ∈ ambientOpen ∅ awayFromTwo := by
      refine ⟨⟨1, Finset.notMem_empty _⟩, ?_, rfl⟩
      change (1 : ℂ) ≠ 2
      norm_num
    dsimp only [t]
    rw [D.function_restriction _ _ _ _ _ h1, LinearEquiv.apply_symm_apply]
    rfl
  · apply (D.functionSections awayFromTwo t).2.1
    rintro ⟨w, hw, he⟩
    exact (show (w.1 : ℂ) ≠ 2 from hw) he

end MathlibExtTest.AlgebraicGeometry.AnalyticConnectionDeRhamData
