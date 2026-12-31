/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DerivedSumTransport

/-!
# Restriction to an open condition

Restriction and extension by zero for an open condition, on modules and on the derived category.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## Restricting a presheaf of modules to an open condition

For a condition on the tests which is preserved by precomposition, keep all sections on
tests satisfying the condition and just zero elsewhere. This operation preserves local
bijections, even if the condition itself is only specified on a basis of tests.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v w

/- A condition on objects that passes along maps to their sources. -/
structure Open (C : Type v) [Category.{w} C] where
  /- The condition. -/
  holds : C → Prop
  /- The condition passes to the source of a map. -/
  pre : ∀ {X Y : C}, (X ⟶ Y) → holds Y → holds X

variable {C : Type v} [Category.{w} C] (U : Open C) {R : Cᵒᵖ ⥤ RingCat.{u}}
    (M : PresheafOfModules.{u} R)

/- The sections over `X` that are zero unless the condition holds at `X`. -/
def sections (X : Cᵒᵖ) : Submodule (R.obj X) (M.obj X) where
  carrier := {s | ¬ U.holds X.unop → s = 0}
  zero_mem' _ := rfl
  add_mem' := by
    intro a b ha hb h
    rw [ha h, hb h, zero_add]
  smul_mem' := by
    intro r a ha h
    rw [ha h, smul_zero]

/- The subpresheaf of sections that are zero where the condition fails. -/
def sub : M.Submodule where
  obj := sections U M
  map {X Y} f := by
    intro x hx h
    rw [show x = 0 from hx (fun he => h (U.pre f.unop he)), map_zero]

/- The part of `M` cut down to the condition `U`. -/
abbrev cut := (sub U M).toPresheafOfModules
/- The inclusion of the cut-down part into `M`. -/
abbrev inclusion : cut U M ⟶ M := (sub U M).ι

/- Where `U` holds, the inclusion of the cut-down part is an isomorphism. -/
theorem interior (X : Cᵒᵖ) (h : U.holds X.unop) : IsIso ((inclusion U M).app X) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨Subtype.val_injective, fun y => ⟨⟨y, fun hn => (hn h).elim⟩, rfl⟩⟩

/- Where `U` fails, the cut-down part is zero. -/
theorem exterior (X : Cᵒᵖ) (h : ¬ U.holds X.unop) : IsZero ((cut U M).obj X) := by
  rw [IsZero.iff_id_eq_zero]
  exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (x.property h))

variable {M} {N : PresheafOfModules.{u} R}

/- The map of cut-down parts induced by a map of modules. -/
def onMap (f : M ⟶ N) : cut U M ⟶ cut U N where
  app X := ModuleCat.ofHom ((f.app X).hom.restrict (p := sections U M X) (q := sections U N X)
    (by intro x hx h; rw [hx h, map_zero]))
  naturality {X Y} g := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => Subtype.ext (PresheafOfModules.naturality_apply f g x.val)

/- Cutting down to `U`, as a functor on presheaves of modules. -/
def trim (R : Cᵒᵖ ⥤ RingCat.{u}) : PresheafOfModules.{u} R ⥤ PresheafOfModules.{u} R where
  obj := cut U
  map := onMap U
  map_id _ := by rfl
  map_comp _ _ := by rfl

/- Cutting presheaves of modules down to `U` is additive. -/
instance trim_additive (R : Cᵒᵖ ⥤ RingCat.{u}) : (trim U R).Additive where
  map_add := by intros; rfl

/- The inclusion of the cut-down part, as a natural transformation. -/
def trimTo (R : Cᵒᵖ ⥤ RingCat.{u}) : trim U R ⟶ 𝟭 _ where
  app := inclusion U
  naturality _ _ _ := rfl

private abbrev underlying (f : M ⟶ N) := (PresheafOfModules.toPresheaf R).map f

variable (J : GrothendieckTopology C) (f : M ⟶ N)

private theorem trim_local_injective [Presheaf.IsLocallyInjective J (underlying f)] :
    Presheaf.IsLocallyInjective J (underlying (onMap U f)) := by
  constructor
  intro X x y e
  change (cut U M).obj X at x y
  have he : (underlying f).app X x.val = (underlying f).app X y.val := congrArg Subtype.val e
  refine J.superset_covering ?_ (Presheaf.equalizerSieve_mem J (underlying f) x.val y.val he)
  exact fun _ _ h => Subtype.ext h

private theorem trim_local_surjective [Presheaf.IsLocallySurjective J (underlying f)] :
    Presheaf.IsLocallySurjective J (underlying (onMap U f)) := by
  constructor
  intro X x
  change (cut U N).obj (op X) at x
  by_cases hx : U.holds X
  · refine J.superset_covering ?_ (Presheaf.imageSieve_mem J (underlying f) (U := op X) x.val)
    rintro Y g ⟨y, hy⟩
    exact ⟨⟨y, fun hn => (hn (U.pre g hx)).elim⟩, Subtype.ext hy⟩
  · have he : x = 0 := Subtype.ext (x.property hx)
    rw [he]
    exact J.superset_covering (fun Y g _ => ⟨0, (map_zero ((onMap U f).app (op Y)).hom).trans
      (map_zero ((cut U N).map g.op).hom).symm⟩) (J.top_mem X)

private theorem trim_local [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (h : J.W (underlying f)) : J.W (underlying ((trim U R).map f)) := by
  obtain ⟨hi, hs⟩ := (J.W_iff_isLocallyBijective _).mp h
  exact (J.W_iff_isLocallyBijective _).mpr ⟨trim_local_injective U J f, trim_local_surjective U J f⟩

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

end

/-!
## Exact extension by zero for an open condition

The operation on presheaves preserves colimits, since after each evaluation it is either
evaluation itself or the zero functor. Its compatibility with local equivalences lets this
descend to sheaves. The resulting endofunctor is exact and has a monic comparison with the
identity functor.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v w

variable {C : Type v} [Category.{w} C] (U : Open C)

section Presheaves

variable (R : Cᵒᵖ ⥤ RingCat.{u}) {I : Type*} [Category* I] [HasColimitsOfShape I AddCommGrpCat.{u}]

private def interiorIso (X : Cᵒᵖ) (hx : U.holds X.unop) :
    trim U R ⋙ PresheafOfModules.evaluation.{u} R X ≅ PresheafOfModules.evaluation R X := by
  let n := Functor.whiskerRight (trimTo U R) (PresheafOfModules.evaluation.{u} R X)
  have : IsIso n := (NatTrans.isIso_iff_isIso_app _).mpr fun M => interior U M X hx
  exact asIso n

private theorem trim_eval_colimits (X : Cᵒᵖ) : PreservesColimitsOfShape I
    (trim U R ⋙ PresheafOfModules.evaluation.{u} R X) := by
  by_cases h : U.holds X.unop
  · exact preservesColimitsOfShape_of_natIso (interiorIso U R X h).symm
  · let F := trim U R ⋙ PresheafOfModules.evaluation.{u} R X
    exact F.preservesColimitsOfShape_of_isZero (F.isZero fun M => exterior U M X h) I

private instance trim_colimits : PreservesColimitsOfShape I (trim U R) where
  preservesColimit {K} := by
    refine ⟨fun {c} hc => ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _ ?_⟩⟩
    intro X
    have := trim_eval_colimits (I := I) U R X
    exact isColimitOfPreserves (trim U R ⋙ PresheafOfModules.evaluation R X) hc

end Presheaves

section Adjunction

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] {F : A ⥤ B} {G : B ⥤ A}
    (adj : F ⊣ G) [IsIso adj.counit] (H : B ⥤ D)

include adj in
private theorem descend_colimits (I : Type*) [Category* I] [HasColimitsOfShape I A]
    [PreservesColimitsOfShape I (F ⋙ H)] : PreservesColimitsOfShape I H where
  preservesColimit {K} := by
    have := adj.isLeftAdjoint
    let V := K ⋙ G
    have : PreservesColimit (V ⋙ F) H := preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves F (colimit.isColimit V)) (isColimitOfPreserves (F ⋙ H)
        (colimit.isColimit V))
    exact preservesColimit_of_iso_diagram H (Functor.associator K G F ≪≫
      Functor.isoWhiskerLeft K (asIso adj.counit) ≪≫ K.rightUnitor)

end Adjunction

variable {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/- Sheafification of presheaves of modules. -/
abbrev associated := PresheafOfModules.sheafification.{u} (R := R) (𝟙 R.obj)
/- Sheafification is left adjoint to the forgetful functor. -/
abbrev adjunction := PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj)

/- The presheaf of modules underlying a sheaf of modules. -/
abbrev underlyingModules := SheafOfModules.forget.{u} R ⋙ PresheafOfModules.restrictScalars
    (𝟙 R.obj)

/- The functor cutting sheaves of modules down to `U`. -/
def extend : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R :=
  underlyingModules R ⋙ trim U R.obj ⋙ associated R

/- The natural map from the cut-down module to the module. -/
def toId : extend U R ⟶ 𝟭 _ := Functor.whiskerLeft (underlyingModules R)
  (Functor.whiskerRight (trimTo U R.obj) (associated R)) ≫ (adjunction R).counit

private instance toId_mono (M : SheafOfModules.{u} R) : Mono ((toId U R).app M) := by
  have hh := (associated R).map_mono (inclusion U ((underlyingModules R).obj M))
  exact inferInstanceAs (Mono ((associated R).map (inclusion U ((underlyingModules R).obj M)) ≫
    (adjunction R).counit.app M))

/- The cut-down sheafification unit becomes an isomorphism after sheafification. -/
theorem invert_unit (M : PresheafOfModules.{u} R.obj) :
    IsIso ((associated R).map ((trim U R.obj).map ((adjunction R).unit.app M))) := by
  have he : J.W (underlying ((adjunction R).unit.app M)) := by
    change J.W (toSheafify J M.presheaf)
    exact J.W_toSheafify _
  have h := trim_local U J _ he
  change (J.W.inverseImage (PresheafOfModules.toPresheaf R.obj)) _ at h
  rw [PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms (R := R) (𝟙 R.obj)]
    at h
  exact h

/- Cutting down to `U` commutes with sheafification. -/
def commute : trim U R.obj ⋙ associated R ≅ associated R ⋙ extend U R := by
  let f := Functor.whiskerRight (adjunction R).unit (trim U R.obj ⋙ associated R)
  have : IsIso f := (NatTrans.isIso_iff_isIso_app _).mpr (invert_unit U R)
  exact asIso f

private instance extend_colimits (I : Type*) [Category* I]
    [HasColimitsOfShape I AddCommGrpCat.{u}] :
    PreservesColimitsOfShape I (extend U R) := by
  have : PreservesColimitsOfShape I (associated R ⋙ extend U R) :=
    preservesColimitsOfShape_of_natIso (commute U R)
  exact descend_colimits (adjunction R) (extend U R) I

private instance extend_mono : (extend U R).PreservesMonomorphisms where
  preserves {M N} f hf := by
    have h : Mono ((extend U R).map f ≫ (toId U R).app N) := by
      rw [(toId U R).naturality]
      exact inferInstanceAs (Mono ((toId U R).app M ≫ f))
    exact mono_of_mono ((extend U R).map f) ((toId U R).app N)

/- Cutting sheaves of modules down to `U` is right exact. -/
instance extend_finite : PreservesFiniteColimits (extend U R) := ⟨fun _ => by infer_instance⟩

/- Cutting sheaves of modules down to `U` is additive. -/
instance extend_additive : (extend U R).Additive := by
  have : PreservesBinaryBiproducts (extend U R) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/- Cutting sheaves of modules down to `U` is left exact. -/
instance extend_limits : PreservesFiniteLimits (extend U R) := by
  have := (extend U R).preservesHomology_of_preservesMonos_and_cokernels
  exact (extend U R).preservesFiniteLimits_of_preservesHomology

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

end

/-!
## The comparison with the identity on an open condition

The extension map is invertible on each test satisfying the condition. Conversely, being
invertible on such tests suffices for a map to induce an isomorphism on the extensions.
In particular restricting twice to nested conditions agrees with the smaller restriction.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v w

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} (U : Open C)
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/- The natural map from the cut-down module to `M`. -/
abbrev into (M : SheafOfModules.{u} R) : (extend U R).obj M ⟶ M := (toId U R).app M

private abbrev unit (M : SheafOfModules.{u} R) : cut U M.val ⟶ ((extend U R).obj M).val :=
  (adjunction R).unit.app (cut U M.val)

private theorem unit_into (M : SheafOfModules.{u} R) (X : Cᵒᵖ) :
    (unit U R M).app X ≫ (into U R M).val.app X = (inclusion U M.val).app X :=
  congrArg (fun a => a.app X) (((adjunction R).homEquiv (cut U ((underlyingModules R).obj M)) M)
    |>.apply_symm_apply (inclusion U ((underlyingModules R).obj M)))

/- Where `U` holds, the map `into U R M` is an isomorphism. -/
theorem into_inside (M : SheafOfModules.{u} R) {X : Cᵒᵖ} (hX : U.holds X.unop) :
    IsIso ((into U R M).val.app X) := by
  have hm : Mono ((into U R M).val.app X) :=
    (SheafOfModules.evaluation.{u} R X).map_mono (into U R M)
  have he : Epi ((unit U R M).app X ≫ (into U R M).val.app X) := by
    rw [unit_into U R M X]
    have := interior U M.val X hX
    infer_instance
  have := epi_of_epi ((unit U R M).app X) ((into U R M).val.app X)
  exact isIso_of_mono_of_epi _

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
/- A map that is an isomorphism where `U` holds is one on the cut-down parts. -/
theorem iso_on_cut {M N : PresheafOfModules.{u} R.obj} (f : M ⟶ N)
    (h : ∀ X : Cᵒᵖ, U.holds X.unop → IsIso (f.app X)) : IsIso (onMap U f) := by
  have hi (X : Cᵒᵖ) : IsIso ((onMap U f).app X) := by
    by_cases hx : U.holds X.unop
    · have := h X hx
      have := interior U M X hx
      have := interior U N X hx
      have e : (onMap U f).app X ≫ (inclusion U N).app X = (inclusion U M).app X ≫ f.app X := rfl
      exact IsIso.of_isIso_fac_right e
    · exact isIso_of_source_target_iso_zero _ (exterior U M X hx).isoZero
        (exterior U N X hx).isoZero
  let e : cut U M ≅ cut U N := PresheafOfModules.isoMk (fun X => asIso ((onMap U f).app X))
    (fun ⦃_ _⦄ g => (onMap U f).naturality g)
  exact inferInstanceAs (IsIso e.hom)

/- A map of sheaves that is an isomorphism where `U` holds is one on the extensions. -/
theorem iso_on_extension {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : ∀ X : Cᵒᵖ, U.holds X.unop → IsIso (f.val.app X)) : IsIso ((extend U R).map f) := by
  let g := (underlyingModules R).map f
  have hf : IsIso ((trim U R.obj).map g) := iso_on_cut U R g h
  exact (associated R).map_isIso ((trim U R.obj).map g)

variable {U} {V : Open C} (h : ∀ X, U.holds X → V.holds X)

include h in
private theorem nested_map (M : SheafOfModules.{u} R) : IsIso ((extend U R).map (into V R M)) :=
  iso_on_extension U R _ fun _ hx => into_inside V R M (h _ hx)

private instance twice (U : Open C) (M : SheafOfModules.{u} R) :
    IsIso ((extend U R).map (into U R M)) := nested_map R (fun _ a => a) M

private theorem twice_eq (U : Open C) (M : SheafOfModules.{u} R) :
    into U R ((extend U R).obj M) = (extend U R).map (into U R M) := by
  rw [← cancel_mono (into U R M)]
  exact ((toId U R).naturality (into U R M)).symm

/- If `U` implies `V`, modules cut down to `U` are unchanged by cutting down to `V`. -/
theorem nested_into (M : SheafOfModules.{u} R) (h : ∀ X, U.holds X → V.holds X) :
    IsIso (into V R ((extend U R).obj M)) := by
  let L := (extend U R).obj M
  have t := nested_map R h L
  have hj : IsIso (into U R L) := by unfold L; rw [twice_eq]; infer_instance
  let s := inv (into U R L) ≫ inv ((extend U R).map (into V R L)) ≫ into U R ((extend V R).obj L)
  have e : s ≫ into V R L = 𝟙 L := by
    unfold s
    rw [Category.assoc, Category.assoc, ← show (extend U R).map (into V R L) ≫ into U R L =
        into U R ((extend V R).obj L) ≫ into V R L from (toId U R).naturality (into V R L),
      IsIso.inv_hom_id_assoc, IsIso.inv_hom_id]
  have : Epi (into V R L) := epi_of_epi_fac e
  exact isIso_of_mono_of_epi (into V R L)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

end

/-!
## Open restriction on the unbounded derived category

Extension by zero after restriction to an open condition is a triangulated colocalization.
Nested restrictions absorb one another, and, when sums preserve quasi-isomorphisms of
complexes, the colocalization preserves those sums.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v w
attribute [local instance] HasDerivedCategory.standard

section Exact

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F : A ⥤ A} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (a : F ⟶ 𝟭 A) (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/- A natural transformation to the identity, on derived categories. -/
def derivedToId : F.mapDerivedCategory ⟶ 𝟭 _ :=
  a.mapDerivedCategory ≫ (Functor.mapDerivedCategoryIdIso A).hom

/- The map `derivedToId a` commutes with shifts. -/
instance derivedToId_shift : NatTrans.CommShift (derivedToId a) ℤ := by
  unfold derivedToId
  infer_instance

/- The value of `derivedToId a` at a complex is the map induced by `a`. -/
theorem derivedToId_app (X : CochainComplex A ℤ) : (derivedToId a).app (DerivedCategory.Q.obj X) =
    F.mapDerivedCategoryFactors.hom.app X ≫ DerivedCategory.Q.map ((a.mapHomologicalComplex
      (.up ℤ)).app X) := by
  rw [derivedToId, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj,
    Functor.mapDerivedCategoryIdIso_hom_app, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  have e : (Functor.mapHomologicalComplexIdIso A (.up ℤ)).hom.app X = 𝟙 X := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  erw [e, DerivedCategory.Q.map_id, Category.comp_id]

/- If `T` inverts `b` at `X`, it does so at an isomorphic object `Y`. -/
theorem transfer_iso {D E : Type*} [Category* D] [Category* E] {H : D ⥤ D}
    (b : H ⟶ 𝟭 _) (T : D ⥤ E) {X Y : D} (e : X ≅ Y) (h : IsIso (T.map (b.app X))) :
    IsIso (T.map (b.app Y)) := by
  have hh : T.map (b.app Y) = T.map (H.map e.inv) ≫ T.map (b.app X) ≫ T.map e.hom := by
    rw [← T.map_comp, ← T.map_comp, ← Category.assoc, b.naturality]
    simp
  rw [hh]
  infer_instance

/- If `G` inverts `a`, its derived functor inverts `derivedToId a`. -/
theorem map_derived_toId (h : ∀ M, IsIso (G.map (a.app M))) (Y : DerivedCategory A) :
    IsIso (G.mapDerivedCategory.map ((derivedToId a).app Y)) := by
  refine transfer_iso (derivedToId a) G.mapDerivedCategory
    (DerivedCategory.Q.objObjPreimageIso Y) ?_
  let X := DerivedCategory.Q.objPreimage Y
  let f := (a.mapHomologicalComplex (.up ℤ)).app X
  have hi : IsIso ((G.mapHomologicalComplex (.up ℤ)).map f) := by
    have hc (i : ℤ) : IsIso (((G.mapHomologicalComplex (.up ℤ)).map f).f i) := h (X.X i)
    exact HomologicalComplex.Hom.isIso_of_components _
  have hj : IsIso (G.mapDerivedCategory.map (DerivedCategory.Q.map f)) := by
    have e := G.mapDerivedCategoryFactors.hom.naturality f
    have : IsIso ((G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).map f) :=
      DerivedCategory.Q.map_isIso ((G.mapHomologicalComplex (.up ℤ)).map f)
    exact IsIso.of_isIso_fac_right e
  rw [derivedToId_app, G.mapDerivedCategory.map_comp]
  exact inferInstanceAs (IsIso (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
    G.mapDerivedCategory.map (DerivedCategory.Q.map f)))

/- If `a` is invertible on objects `H.obj M`, `derivedToId a` is so after deriving `H`. -/
theorem derived_toId_map (H : B ⥤ A) [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H]
    (h : ∀ M, IsIso (a.app (H.obj M))) (Y : DerivedCategory B) :
    IsIso ((derivedToId a).app (H.mapDerivedCategory.obj Y)) := by
  let X := DerivedCategory.Q.objPreimage Y
  let V := (H.mapHomologicalComplex (.up ℤ)).obj X
  let e : DerivedCategory.Q.obj V ≅ H.mapDerivedCategory.obj Y :=
    (H.mapDerivedCategoryFactors.app X).symm ≪≫ H.mapDerivedCategory.mapIso
      (DerivedCategory.Q.objObjPreimageIso Y)
  refine transfer_iso (derivedToId a) (𝟭 _) e ?_
  have hi : IsIso ((a.mapHomologicalComplex (.up ℤ)).app V) := by
    have hc (i : ℤ) : IsIso (((a.mapHomologicalComplex (.up ℤ)).app V).f i) := h (X.X i)
    exact HomologicalComplex.Hom.isIso_of_components _
  rw [derivedToId_app]
  infer_instance

end Exact

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} (U : Open C)
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/- The derived functor cutting modules down to `U`. -/
abbrev derived := (extend U R).mapDerivedCategory
/- The natural map from `derived U R` to the identity. -/
abbrev counit := derivedToId (toId U R)

/- `X` is unchanged by cutting down to `U`. -/
def Inside (X : DerivedCategory (SheafOfModules.{u} R)) : Prop := IsIso ((counit U R).app X)

variable {U} {V : Open C} (h : ∀ X, U.holds X → V.holds X)
    (X : DerivedCategory (SheafOfModules.{u} R))

include h in
/- If `U` implies `V`, `derived U R` inverts the map `counit V R`. -/
theorem nested_derived : IsIso ((derived U R).map ((counit V R).app X)) :=
  map_derived_toId (toId V R) (extend U R) (nested_map R h) X

include h in
/- If `U` implies `V`, objects cut down to `U` are inside `V`. -/
theorem derived_inside : Inside V R ((derived U R).obj X) :=
  derived_toId_map (toId V R) (extend U R) (fun M => nested_into R M h) X

variable (U)

/- Objects cut down to `U` are inside `U`. -/
theorem inside : Inside U R ((derived U R).obj X) := derived_inside R (fun _ a => a) X

/- The functor `derived U R` preserves coproducts. -/
theorem sums {I : Type u} [HasColimitsOfShape (Discrete I) (SheafOfModules.{u} R)]
    (h : DerivedSum.ExactSums (SheafOfModules.{u} R) I) :
    PreservesColimitsOfShape (Discrete I) (derived U R) := DerivedSum.preserves (extend U R) h h

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

end

/-!
## A local criterion for extension by zero

Sections of an extension by zero vanish locally outside the given condition,
in the sense that they can be covered by tests where the condition holds or
the section is zero. Conversely this property makes the open counit invertible.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v w

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} (U : Open C)
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/- Locally, a section is zero or lives where the condition holds. -/
def LocallyInside (M : SheafOfModules.{u} R) : Prop := ∀ (X : C) (x : M.val.obj (op X)),
  ∃ S ∈ J X, ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g → U.holds Y ∨ (M.val.map g.op).hom x = 0

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
private theorem inside_of_surjective (M N : SheafOfModules.{u} R) (f : cut U M.val ⟶ N.val)
    [Presheaf.IsLocallySurjective J (underlying f)] : LocallyInside U R N := by
  intro X x
  refine ⟨_, Presheaf.imageSieve_mem J (underlying f) (U := op X) x, ?_⟩
  rintro Y g ⟨y, hy⟩
  by_cases h : U.holds Y
  · exact Or.inl h
  right
  have hz : (show (cut U M.val).obj (op Y) from y) = 0 := Subtype.ext (y.property h)
  change (f.app (op Y)).hom y = (N.val.map g.op).hom x at hy
  rw [hz, map_zero] at hy
  exact hy.symm

private theorem unit_surjective (P : PresheafOfModules.{u} R.obj) :
    Presheaf.IsLocallySurjective J (underlying ((adjunction R).unit.app P)) := by
  change Presheaf.IsLocallySurjective J (toSheafify J P.presheaf)
  infer_instance

/- Modules cut down to `U` are locally inside `U`. -/
theorem locally_inside (M : SheafOfModules.{u} R) : LocallyInside U R ((extend U R).obj M) := by
  have hu : Presheaf.IsLocallySurjective J (underlying (unit U R M)) := unit_surjective R
    (cut U M.val)
  exact inside_of_surjective U R M _ (unit U R M)

/- If `M` is locally inside `U`, the map `into U R M` is an isomorphism. -/
theorem iso_of_inside (M : SheafOfModules.{u} R) (h : LocallyInside U R M) : IsIso
    (into U R M) := by
  have he : Epi (into U R M) := by
    constructor
    intro N f g e
    apply SheafOfModules.hom_ext
    ext X x
    have hs : Presieve.IsSheaf J (N.val.presheaf ⋙ forget AddCommGrpCat) :=
      (isSheaf_iff_isSheaf_of_type _ _).mp (((sheafCompose J (forget AddCommGrpCat.{u})).obj
        ((SheafOfModules.toSheaf R).obj N)).property)
    obtain ⟨S, hS, hc⟩ := h X.unop x
    apply (hs _ hS).isSeparatedFor.ext (t₁ := (f.val.app X).hom x) (t₂ := (g.val.app X).hom x)
    intro Y a ha
    change (N.val.map a.op).hom ((f.val.app X).hom x) = (N.val.map a.op).hom ((g.val.app X).hom x)
    rw [← PresheafOfModules.naturality_apply f.val, ← PresheafOfModules.naturality_apply g.val]
    rcases hc a ha with hy | hy
    · have hi : IsIso ((into U R M).val.app (op Y)) := into_inside U R M hy
      have eq : f.val.app (op Y) = g.val.app (op Y) :=
        (cancel_epi ((into U R M).val.app (op Y))).mp (congrArg (fun b => b.val.app (op Y)) e)
      rw [eq]
    · rw [hy, map_zero, map_zero]
  exact isIso_of_mono_of_epi _

variable {D : Type*} [Category* D] {K : GrothendieckTopology D} (V : Open D)
    (S : Sheaf K RingCat.{u}) (F : C ⥤ D) [F.IsContinuous J K] [F.IsCocontinuous J K]
    (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj S)

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
/- Pushforward along `F` sends modules locally inside `V` to ones locally inside `U`. -/
theorem restrict_inside (hv : ∀ X, V.holds (F.obj X) → U.holds X) (M : SheafOfModules.{u} S)
    (h : LocallyInside V S M) : LocallyInside U R ((SheafOfModules.pushforward φ).obj M) := by
  intro X x
  obtain ⟨T, ht, hc⟩ := h (F.obj X) x
  refine ⟨T.functorPullback F, F.cover_lift J K ht, ?_⟩
  intro Y g hg
  exact (hc (F.map g) hg).imp (hv Y) (fun a => a)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

end
