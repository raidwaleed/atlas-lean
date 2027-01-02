/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.StableLineMapComparisonQuotientBaseChange

/-!
# Tests for base change of the degree-one direct image

The theorem is applied to a one-parameter family over the affine line and its member at a complex
number, to two successive base changes, to two pullbacks of the same family along the same map, and to the
base-change data that an isomorphism of families provides.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.StableLineMapComparisonQuotientBaseChange

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry
open MathlibExt.AlgebraicGeometry.StableLineMaps
open WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted

/-- The complex affine line, as a base of one-parameter families. -/
private def affineLine : ComplexScheme :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))

private instance : IsNoetherian affineLine.left :=
  inferInstanceAs (IsNoetherian (Spec (.of (Polynomial ℂ))))

private instance : IsNoetherian Point.left :=
  inferInstanceAs (IsNoetherian (Spec (.of ℂ)))

/-- The inclusion of the complex number `a` into the affine line. -/
private def valueAt (a : ℂ) : Point ⟶ affineLine :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))) <| by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext z
    exact Polynomial.eval_C

/-- For a one-parameter family of degree-one maps to the projective line, the restriction of the
direct image to a parameter `a` is the direct image for the member at `a`. -/
example (X : ProjectiveBundle Point 0 1 (targetGenerators 1)) (F : StableLineFamily 1 X affineLine)
    (a : ℂ) (Fa : StableLineFamily 1 X Point) (b : FamilyBaseChange F (valueAt a) Fa) :
    Nonempty ((Scheme.Modules.pullback (valueAt a).left).obj (quotientModule F) ≅
      quotientModule Fa) :=
  have := quotient_base_change 1 X affineLine Nat.one_pos F Point (valueAt a) Fa b
  ⟨asIso (quotientBaseChange F b)⟩

/-- For degree-one maps to the projective plane, two successive base changes compose to an
isomorphism from the iterated pullback of the direct image. -/
example (X : ProjectiveBundle Point 0 2 (targetGenerators 2)) {T T' T'' : ComplexScheme}
    [IsNoetherian T.left] [IsNoetherian T'.left] [IsNoetherian T''.left] {h : T' ⟶ T}
    {h' : T'' ⟶ T'} (F : StableLineFamily 2 X T) (F' : StableLineFamily 2 X T')
    (F'' : StableLineFamily 2 X T'') (b : FamilyBaseChange F h F')
    (b' : FamilyBaseChange F' h' F'') :
    IsIso ((Scheme.Modules.pullback h'.left).map (quotientBaseChange F b) ≫
      quotientBaseChange F' b') :=
  have := quotient_base_change 2 X T two_pos F T' h F' b
  have := quotient_base_change 2 X T' two_pos F' T'' h' F'' b'
  inferInstance

/-- Two families over `T'` that are pullbacks of the same family have isomorphic direct images,
compatibly with the base-change maps. -/
example {r : ℕ} (hr : 0 < r) (X : ProjectiveBundle Point 0 r (targetGenerators r))
    {T T' : ComplexScheme} [IsNoetherian T.left] [IsNoetherian T'.left] {h : T' ⟶ T}
    (F : StableLineFamily r X T) (G G' : StableLineFamily r X T') (b : FamilyBaseChange F h G)
    (b' : FamilyBaseChange F h G') :
    ∃ e : quotientModule G ≅ quotientModule G',
      quotientBaseChange F b ≫ e.hom = quotientBaseChange F b' :=
  have := quotient_base_change r X T hr F T' h G b
  have := quotient_base_change r X T hr F T' h G' b'
  ⟨(asIso (quotientBaseChange F b)).symm ≪≫ asIso (quotientBaseChange F b'), by simp⟩

/-- The direct image of the pulled-back family vanishes exactly when the pullback of the direct
image does. -/
example {r : ℕ} (hr : 0 < r) (X : ProjectiveBundle Point 0 r (targetGenerators r))
    {T T' : ComplexScheme} [IsNoetherian T.left] [IsNoetherian T'.left] {h : T' ⟶ T}
    (F : StableLineFamily r X T) (F' : StableLineFamily r X T') (b : FamilyBaseChange F h F') :
    IsZero (quotientModule F') ↔
      IsZero ((Scheme.Modules.pullback h.left).obj (quotientModule F)) :=
  have := quotient_base_change r X T hr F T' h F' b
  (asIso (quotientBaseChange F b)).isZero_iff.symm

/-- An isomorphism of families over `T` is base-change data along the identity of `T`. -/
private def baseChangeOfHom {r : ℕ} {X : ProjectiveBundle Point 0 r (targetGenerators r)}
    {T : ComplexScheme} {F G : StableLineFamily r X T} (e : F ⟶ G) :
    FamilyBaseChange F (𝟙 T) G where
  curveMap := e.iso.inv
  square := IsPullback.of_horiz_isIso ⟨by rw [← e.over]; simp⟩
  map := by rw [← e.map]; simp
  marking := by rw [← e.marking]; simp

/-- For the base-change data of an isomorphism of families, the base-change map is an
isomorphism. -/
example (X : ProjectiveBundle Point 0 3 (targetGenerators 3))
    (F G : StableLineFamily 3 X affineLine) (e : F ⟶ G) :
    IsIso (quotientBaseChange F (baseChangeOfHom e)) :=
  quotient_base_change 3 X affineLine three_pos F affineLine (𝟙 _) G (baseChangeOfHom e)

end MathlibExtTest.AlgebraicGeometry.StableLineMapComparisonQuotientBaseChange
