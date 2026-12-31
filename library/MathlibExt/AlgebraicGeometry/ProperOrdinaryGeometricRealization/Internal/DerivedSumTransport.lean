/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DerivedSum
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGTestLocalizing
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Transport of sums through localization

For an exact functor that preserves direct sums of the given size, the same preservation
holds for the induced derived functor when sums are exact on both sides. Consequently it
maps the localizing subcategory of a given family into that of the image family.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

universe u v w t

section Sums

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] {I : Type t}
    [HasColimitsOfShape (Discrete I) A] [HasColimitsOfShape (Discrete I) B]

/- Under `ExactSums A I`, the localization functor `Q` preserves coproducts. -/
theorem preserves_Q (h : ExactSums A I) :
    PreservesColimitsOfShape (Discrete I) (DerivedCategory.Q (C := A)) := by
  have (V : I → CochainComplex A ℤ) : PreservesColimit (Discrete.functor V) DerivedCategory.Q :=
    preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct V)
      ((isColimitMapCoconeCofanMkEquiv DerivedCategory.Q V (Sigma.ι V)).symm (isColimit h V))
  exact preservesColimitsOfShape_of_discrete _

/- If `Q` is essentially surjective and `Q` and `Q ⋙ R` preserve coproducts, so does `R`. -/
theorem descend_sums {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasColimitsOfShape (Discrete I) C] (Q : C ⥤ D) [Q.EssSurj] (R : D ⥤ E)
    [PreservesColimitsOfShape (Discrete I) Q] [PreservesColimitsOfShape (Discrete I) (Q ⋙ R)] :
    PreservesColimitsOfShape (Discrete I) R where
  preservesColimit {V} := by
    let W := Discrete.functor fun i => Q.objPreimage (V.obj ⟨i⟩)
    have : PreservesColimit (W ⋙ Q) R := preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves Q (colimit.isColimit W)) (isColimitOfPreserves (Q ⋙ R)
        (colimit.isColimit W))
    exact preservesColimit_of_iso_diagram R (Discrete.natIso (F := W ⋙ Q) (G := V)
      fun i => Q.objObjPreimageIso (V.obj i))

/- The derived functor of an exact functor preserving coproducts preserves them. -/
theorem preserves (L : A ⥤ B) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesColimitsOfShape (Discrete I) L] (ha : ExactSums A I) (hb : ExactSums B I) :
    PreservesColimitsOfShape (Discrete I) L.mapDerivedCategory := by
  have hA := preserves_Q ha
  have hB := preserves_Q hb
  have hL : PreservesColimitsOfShape (Discrete I) (L.mapHomologicalComplex (.up ℤ)) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun n =>
      inferInstanceAs (PreservesColimitsOfShape (Discrete I) (HomologicalComplex.eval A
        (.up ℤ) n ⋙ L)))
  have := preservesColimitsOfShape_of_natIso (J := Discrete I) L.mapDerivedCategoryFactors.symm
  exact descend_sums DerivedCategory.Q L.mapDerivedCategory

end Sums

section Transport

variable {A B : Type*} [Category* A] [Category* B] [HasZeroObject A] [HasZeroObject B]
    [HasShift A ℤ] [HasShift B ℤ] [Preadditive A] [Preadditive B]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor A n).Additive]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor B n).Additive] [Pretriangulated A] [Pretriangulated B]
    {I : Type t} {T : I → A} {X : A} (F : A ⥤ B) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type t, PreservesColimitsOfShape (Discrete J) F]

/- If the images of the `T i` are built from `U`, so is the image of `X`, built from `T`. -/
theorem transport {J : Type t} {U : J → B} (h : TestBuilt T X)
    (hT : ∀ i, TestBuilt U (F.obj (T i))) : TestBuilt U (F.obj X) := by
  intro P _ _ _ _ hU
  have hr : (P.inverseImage F).IsStableUnderRetracts :=
    ⟨fun r hy => P.prop_of_retract (r.map F) hy⟩
  exact h (P.inverseImage F) fun i => hT i P hU

end Transport

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum
