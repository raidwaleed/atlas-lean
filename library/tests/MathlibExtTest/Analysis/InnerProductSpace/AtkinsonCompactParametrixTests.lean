/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AtkinsonCompactParametrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open MathlibExt.Analysis.InnerProductSpace.AtkinsonCompactParametrix

namespace MathlibExtTest.Analysis.InnerProductSpace.AtkinsonCompactParametrix

/-!
# Tests for Atkinson's compact-parametrix characterization

The abstract examples apply both parts of the theorem. The concrete examples
show that the identity of any complex Hilbert space is Fredholm (with itself as
parametrix), and that on the finite-dimensional space `EuclideanSpace ℂ (Fin 2)`,
where the Calkin algebra is the zero algebra, the zero operator's class is
inverse to itself.
-/

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]

/-- A compact parametrix makes an operator Fredholm. -/
example (T : H₀ →L[ℂ] H₁) (S : H₁ →L[ℂ] H₀)
    (h₀ : IsCompactOperator ⇑(S ∘L T - ContinuousLinearMap.id ℂ H₀))
    (h₁ : IsCompactOperator ⇑(T ∘L S - ContinuousLinearMap.id ℂ H₁)) :
    IsClosed (T.range : Set H₁) ∧ FiniteDimensional ℂ T.ker ∧
      FiniteDimensional ℂ (H₁ ⧸ T.range) :=
  ((atkinson_compact_parametrix (H₀ := H₀) (H₁ := H₁)).1 T).2 ⟨S, h₀, h₁⟩

/-- A Fredholm operator has a compact parametrix. -/
example (T : H₀ →L[ℂ] H₁) (hcl : IsClosed (T.range : Set H₁))
    (hker : FiniteDimensional ℂ T.ker) (hcoker : FiniteDimensional ℂ (H₁ ⧸ T.range)) :
    ∃ S : H₁ →L[ℂ] H₀,
      IsCompactOperator ⇑(S ∘L T - ContinuousLinearMap.id ℂ H₀) ∧
        IsCompactOperator ⇑(T ∘L S - ContinuousLinearMap.id ℂ H₁) :=
  ((atkinson_compact_parametrix (H₀ := H₀) (H₁ := H₁)).1 T).1 ⟨hcl, hker, hcoker⟩

/-- The Calkin form, one half: the parametrix equations give `q(S) q(T) = 1` in the Calkin
algebra. -/
example (T S : H₀ →L[ℂ] H₀)
    (h₀ : IsCompactOperator ⇑(S ∘L T - ContinuousLinearMap.id ℂ H₀))
    (h₁ : IsCompactOperator ⇑(T ∘L S - ContinuousLinearMap.id ℂ H₀)) :
    CalkinAlgebra.classMap (𝕜 := ℂ) (E := H₀) S *
      CalkinAlgebra.classMap (𝕜 := ℂ) (E := H₀) T = 1 :=
  (((atkinson_compact_parametrix (H₀ := H₀) (H₁ := H₀)).2 T S).1 ⟨h₀, h₁⟩).1

/-- The identity of a complex Hilbert space is Fredholm: the identity is a parametrix with zero errors. -/
example : IsClosed ((ContinuousLinearMap.id ℂ H₀).range : Set H₀) ∧
    FiniteDimensional ℂ (ContinuousLinearMap.id ℂ H₀).ker ∧
    FiniteDimensional ℂ (H₀ ⧸ (ContinuousLinearMap.id ℂ H₀).range) := by
  refine ((atkinson_compact_parametrix (H₀ := H₀) (H₁ := H₀)).1 _).2
    ⟨ContinuousLinearMap.id ℂ H₀, ?_, ?_⟩ <;>
  simpa using isCompactOperator_zero

/-- On a finite-dimensional space the Calkin algebra is the zero algebra: every operator is
compact, so the class of `0` is a two-sided inverse of the class of `0`. -/
example :
    CalkinAlgebra.classMap (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2)) 0 *
        CalkinAlgebra.classMap (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2)) 0 = 1 ∧
      CalkinAlgebra.classMap (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2)) 0 *
        CalkinAlgebra.classMap (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2)) 0 = 1 :=
  ((atkinson_compact_parametrix (H₀ := EuclideanSpace ℂ (Fin 2))
    (H₁ := EuclideanSpace ℂ (Fin 2))).2 0 0).1
    ⟨isCompactOperator_of_locallyCompactSpace_dom _,
      isCompactOperator_of_locallyCompactSpace_dom _⟩

end MathlibExtTest.Analysis.InnerProductSpace.AtkinsonCompactParametrix
