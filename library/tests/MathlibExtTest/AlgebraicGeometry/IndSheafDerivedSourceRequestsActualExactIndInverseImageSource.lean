/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualExactIndInverseImageSource
import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualCompactPushforwardSource
import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualCompactSheafSource
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Topology.UnitInterval

/-!
# Tests for the exact inverse image of ind-sheaves

All structural data are the proved ones, over the field `ℚ`.

* Along the projection of the plane to the line, the
  inverse image of an acyclic complex of ind-sheaves is acyclic.
* Along the squaring map from the unit interval to the line, the derived inverse image supplied by
  the theorem does not vanish on the direct image of a skyscraper sheaf.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualExactIndInverseImageSource

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite ZeroObject
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafPushforwardModels
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafInverseImageModels
open MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageAdditive
  (indPointwise ordinaryToIndCompInclusion actual_ind_inverse_image_additive)
open WantedExt.AlgebraicGeometry.IndSheafSourceRequests
open WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

attribute [local instance] sourceAbelianPreadditive HasDerivedCategory.standard

private instance compactSource (X : TopCat.{0}) : CompactSheafSource ℚ X :=
  actual_compact_sheaf_source ℚ X

section Data

variable {X Y : TopCat.{0}} [LocallyCompactSpace X] [T2Space X] (f : X ⟶ Y)

private theorem ordinarySource (X : TopCat.{0}) [LocallyCompactSpace X] [T2Space X] :
    OrdinaryIndSource ℚ X := actual_ordinary_ind_source ℚ X

private theorem inverseSource : IndInverseImageSource ℚ f (ordinarySource X) :=
  actual_ind_inverse_image_source ℚ X Y f _

private abbrev inverseImage : IndSheaf ℚ Y ⥤ IndSheaf ℚ X :=
  indInverseImage ℚ f (ordinarySource X) (inverseSource f)

private instance inverseImage_additive : (inverseImage f).Additive :=
  actual_ind_inverse_image_additive ℚ X Y f _ _

private theorem inverseImage_exact [LocallyCompactSpace Y] [T2Space Y] :
    ExactIndInverseImageSource ℚ f (ordinarySource X) (inverseSource f) :=
  actual_exact_ind_inverse_image_source ℚ X Y f _ _

end Data

/-- The real line. -/
private def Line : TopCat.{0} := TopCat.of ℝ

/-- The real plane. -/
private def Plane : TopCat.{0} := TopCat.of (ℝ × ℝ)

/-- The unit interval. -/
private def Interval : TopCat.{0} := TopCat.of unitInterval

private instance : LocallyCompactSpace Line := inferInstanceAs (LocallyCompactSpace ℝ)
private instance : T2Space Line := inferInstanceAs (T2Space ℝ)
private instance : LocallyCompactSpace Plane := inferInstanceAs (LocallyCompactSpace (ℝ × ℝ))
private instance : T2Space Plane := inferInstanceAs (T2Space (ℝ × ℝ))
private instance : CompactSpace Interval := inferInstanceAs (CompactSpace unitInterval)
private instance : T2Space Interval := inferInstanceAs (T2Space unitInterval)

/-- The projection of the plane to the line. -/
private def planeToLine : Plane ⟶ Line := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

-- Compare an acyclic complex with zero: the inverse image keeps this quasi-isomorphism.
example (K : CochainComplex (IndSheaf ℚ Line) ℤ) (hK : K.Acyclic) :
    (((inverseImage planeToLine).mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  let F := (inverseImage planeToLine).mapHomologicalComplex (.up ℤ)
  let z : K ⟶ 0 := 0
  have h0 : (0 : CochainComplex (IndSheaf ℚ Line) ℤ).Acyclic :=
    HomologicalComplex.acyclic_of_isZero _ (isZero_zero _)
  have hz : QuasiIso z := ⟨fun i ↦ (quasiIsoAt_iff_exactAt' z i (h0 i)).2 (hK i)⟩
  have hi : IsIso (DerivedCategory.Q.map (F.map z)) := (inverseImage_exact planeToLine).inverts z hz
  have hF : QuasiIso (F.map z) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 hi
  have h0' : (F.obj 0).Acyclic :=
    HomologicalComplex.acyclic_of_isZero _ (F.map_isZero (isZero_zero _))
  exact fun i ↦ (quasiIsoAt_iff_exactAt' (F.map z) i (h0' i)).1 inferInstance

/-- The squaring map from the unit interval to the line. -/
private def square : Interval ⟶ Line :=
  TopCat.ofHom ⟨fun t ↦ (t : ℝ) ^ 2, by fun_prop⟩

private theorem compact_on_interval (P : OrdinarySheaf ℚ Interval) :
    IsCompactSupported ℚ Interval P :=
  (isCompactSupported_iff ℚ _ P).2 isClosed_closure.isCompact

/-- The skyscraper sheaf with stalk `ℚ` at the origin of the unit interval. -/
private def sky : OrdinarySheaf ℚ Interval :=
  open scoped Classical in skyscraperSheaf (X := Interval) (0 : unitInterval) (ModuleCat.of ℚ ℚ)

/-- Its direct image on the line, as a compactly supported sheaf. -/
private def lineSheaf : CompactSheaf ℚ Line :=
  (compactPushforward ℚ square (actual_compact_pushforward_source ℚ Interval Line square)).obj
    ⟨sky, compact_on_interval sky⟩

private theorem lineSheaf_ne_zero : ¬ IsZero lineSheaf.obj := by
  classical
  intro h
  have h' : IsZero (lineSheaf.obj.presheaf.obj (op ⊤)) :=
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⊤)).map_isZero h
  have e : lineSheaf.obj.presheaf.obj (op ⊤) = ModuleCat.of ℚ ℚ := ite_eq_left trivial
  rw [e] at h'
  exact one_ne_zero ((ModuleCat.subsingleton_of_isZero h').elim (1 : ℚ) 0)

-- By adjunction, a zero inverse image would force the identity of the direct image to be zero.
private theorem pullback_ne_zero :
    ¬ IsZero ((TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) square).obj lineSheaf.obj) := by
  intro h
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) square
  apply lineSheaf_ne_zero
  rw [IsZero.iff_id_eq_zero]
  exact (adj.homEquiv lineSheaf.obj sky).symm.injective (h.eq_of_src _ _)

-- Restricted Yoneda recovers the identity of a compactly supported sheaf.
private theorem embedding_ne_zero (P : OrdinarySheaf ℚ Interval)
    (hP : ¬ IsZero P) : ¬ IsZero ((ordinaryToInd ℚ _ (ordinarySource _)).obj P) := by
  intro h
  apply hP
  let T := ordinaryToInd ℚ Interval (ordinarySource _)
  let e := ordinaryToIndCompInclusion ℚ Interval (ordinarySource _)
  have hT : T.map (𝟙 P) = T.map 0 := h.eq_of_src _ _
  have he := (e.inv.naturality (𝟙 P)).trans
    ((congrArg (fun a ↦ e.inv.app P ≫ (Ind.inclusion _).map a) hT).trans
      (e.inv.naturality 0).symm)
  have hy := congrArg (fun a ↦ a.app (op ⟨P, compact_on_interval P⟩) (𝟙 P))
    ((cancel_mono (e.inv.app P)).1 he)
  have h0 : 𝟙 P ≫ 𝟙 P = 𝟙 P ≫ 0 := hy
  rw [IsZero.iff_id_eq_zero]
  rwa [Category.id_comp, comp_zero] at h0

private theorem inverseImage_ne_zero :
    ¬ IsZero ((inverseImage square).obj (Ind.yoneda.obj lineSheaf)) := by
  intro h
  let η := inverseImageGeneratorUnit ℚ square (ordinarySource _) (inverseSource square)
  have := indPointwise (inverseImageGenerators ℚ square (ordinarySource _))
  have := indInverseImage_isLeftKanExtension ℚ square (ordinarySource _) (inverseSource square)
  have : IsIso (η.app lineSheaf) :=
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension (inverseImage square) η
      (Ind.yoneda.obj lineSheaf)).isIso_hom_app
  exact embedding_ne_zero _ pullback_ne_zero (h.of_iso (asIso (η.app lineSheaf)))

-- The localization comparison identifies the derived inverse image of an ind-sheaf in degree
-- zero with its inverse image in degree zero.
example : ¬ IsZero ((derivedIndInverseImage ℚ square (ordinarySource _) (inverseSource square)
    (inverseImage_exact square)).obj ((DerivedCategory.singleFunctor (IndSheaf ℚ Line) 0).obj
      (Ind.yoneda.obj lineSheaf))) := by
  intro h
  let A := Ind.yoneda.obj lineSheaf
  let e₁ := (derivedInverseImageComparison ℚ square (ordinarySource _) (inverseSource square)
    (inverseImage_exact square)).app ((HomologicalComplex.single _ (.up ℤ) 0).obj A)
  let e₂ := DerivedCategory.Q.mapIso
    ((HomologicalComplex.singleMapHomologicalComplex (inverseImage square) (.up ℤ) 0).app A)
  have hz : IsZero ((DerivedCategory.singleFunctor (IndSheaf ℚ Interval) 0).obj
      ((inverseImage square).obj A)) := h.of_iso (e₁ ≪≫ e₂).symm
  apply inverseImage_ne_zero
  rw [IsZero.iff_id_eq_zero]
  exact (DerivedCategory.singleFunctor _ 0).map_injective (hz.eq_of_src _ _)

end MathlibExtTest.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualExactIndInverseImageSource
