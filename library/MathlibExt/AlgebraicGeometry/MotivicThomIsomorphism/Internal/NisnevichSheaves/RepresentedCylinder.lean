/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Correspondences.ProductMaps
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.FreeCylinder
public import MathlibExt.AlgebraicGeometry.MotivicFinitePowerCycles
public import MathlibExt.AlgebraicGeometry.PointedMotivicQuotients

/-!
# Pointed smooth schemes and their cylinders

Products with a smooth scheme `T` satisfy the axioms of `ProductWith`. The pointed scheme
`(U × T)₊` is a cylinder over `U₊`. Its reduced free sheaves are constant in the simplicial
direction, and the sheaves of all `U₊` form a separating class.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.SpectraSource MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open PointedMotivicModels PointedMotivicQuotients ReducedMotivicCohomologyModels
open MotivicFinitePowerCycles MotivicRealizationComparisons

variable {k : Type} [Field k] (P : SmoothProductSystem k)

/- Products with a smooth scheme. -/
def smoothProduct (T : SmoothScheme k) : ProductWith T where
  functor := P.tensor.flip.obj T
  fst :=
    { app U := (P.geometry U T).fst
      naturality U V f := by
        have e := P.map_fst U V T T f (𝟙 T)
        rw [CategoryTheory.Functor.map_id, Category.id_comp] at e
        exact e }
  snd U := (P.geometry U T).snd
  map_snd {U V} f := by
    have e := P.map_snd U V T T f (𝟙 T)
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at e
    exact e
  lift a b := productLift P a b
  lift_fst := productLift_fst P
  lift_snd := productLift_snd P
  hom_ext a b := smooth_ext P a b

/- **The pointed scheme of a product is a cylinder.** -/
def representedCylinder (U T : SmoothScheme k) :
    PointedCylinder T (representedMap (P.geometry U T).fst) where
  c _ V x f := (Option.map (fun g : ULift.{1} (V.unop ⟶ U) => ULift.up (productLift P g.down f))
    (x : Option (ULift.{1} (V.unop ⟶ U))) : Option (ULift.{1} (V.unop ⟶ P.obj U T)))
  isCyl n V :=
    { base := fun _ => rfl
      surj := fun (x : Option (ULift.{1} (V.unop ⟶ P.obj U T))) hx => by
        obtain _ | g := x
        · exact absurd rfl hx
        · refine ⟨(some (ULift.up (g.down ≫ (P.geometry U T).fst)) : Option _),
            g.down ≫ (P.geometry U T).snd, ?_⟩
          refine congrArg (fun a => (some (ULift.up a) : Option _)) (smooth_ext P _ _ ?_ ?_)
          · exact productLift_fst P _ _
          · exact productLift_snd P _ _
      inj := fun (x : Option (ULift.{1} (V.unop ⟶ U))) f (x' : Option (ULift.{1} (V.unop ⟶ U))) f'
          e hx => by
        obtain _ | g := x
        · exact absurd rfl hx
        obtain _ | g' := x'
        · exact absurd e hx
        have e' : productLift P g.down f = productLift P g'.down f' :=
          congrArg ULift.down (Option.some.inj e)
        have h₁ := congrArg (· ≫ (P.geometry U T).fst) e'
        have h₂ := congrArg (· ≫ (P.geometry U T).snd) e'
        simp only [productLift_fst, productLift_snd] at h₁ h₂
        exact ⟨congrArg (fun a => (some (ULift.up a) : Option (ULift.{1} (V.unop ⟶ U)))) h₁, h₂⟩
      ne := fun (x : Option (ULift.{1} (V.unop ⟶ U))) f e => by
        obtain _ | g := x
        · rfl
        · exact absurd e (Option.some_ne_none _) }
  restrict n {V V'} a (x : Option (ULift.{1} (V.unop ⟶ U))) f := by
    obtain _ | g := x
    · rfl
    · exact congrArg (fun a => (some (ULift.up a) : Option _))
        ((smoothProduct P T).comp_lift a.unop g.down f)
  simplex _ _ _ _ := rfl
  proj n V (x : Option (ULift.{1} (V.unop ⟶ U))) f := by
    obtain _ | g := x
    · rfl
    · exact congrArg (fun a => (some (ULift.up a) : Option _)) (productLift_fst P g.down f)

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] (F : ReducedFreeNisSystem k)

/- The reduced free presheaf of a pointed scheme is constant in the simplicial direction. -/
lemma represented_isIso (U : SmoothScheme k) {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) :
    IsIso ((F.functor.obj (representedPointed U)).map a) := by
  have (V : (SmoothScheme k)ᵒᵖ) :
      IsIso (((F.functor.obj (representedPointed U)).map a).app V) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have hb : Function.Bijective fun u => (F.valueIso (representedPointed U) m V PUnit.unit).hom
        (((F.functor.obj (representedPointed U)).map a).app V u) := by
      have e : (fun u => (F.valueIso (representedPointed U) m V PUnit.unit).hom
          (((F.functor.obj (representedPointed U)).map a).app V u)) =
          (F.valueIso (representedPointed U) n V PUnit.unit).hom := by
        funext u
        refine (val_simplex F V a u).trans ?_
        exact (reducedMap_congr (g := fun x => x) rfl _ rfl _).trans
          (LinearMap.congr_fun (ReducedFreeModule.map_id ℤ) _)
      rw [e]
      exact ConcreteCategory.bijective_of_isIso _
    exact ((ConcreteCategory.bijective_of_isIso
      (F.valueIso (representedPointed U) m V PUnit.unit).hom).of_comp_iff' _).1 hb
  exact NatIso.isIso_of_isIso_app _

/- The reduced free sheaf of a pointed scheme, in simplicial degree `0`. -/
def testSheaf (U : SmoothScheme k) : NisModules (k := k) :=
  ((reducedSimplicialFunctor F).obj (representedPointed U)).obj (op (SimplexCategory.mk 0))

section Separating
variable {F} {U : SmoothScheme k} (L : NisModules (k := k)) (x : L.obj.obj (op U))

/- The value of the map given by a section on a generator. -/
def sectionValue (V : (SmoothScheme k)ᵒᵖ) (o : Option (ULift.{1} (V.unop ⟶ U))) : L.obj.obj V :=
  o.elim 0 fun a => L.obj.map a.down.op x

variable (F) in
/- The map of presheaves given by a section. -/
def sectionMap : (F.functor.obj (representedPointed U)).obj (op (SimplexCategory.mk 0)) ⟶ L.obj
    where
  app V := ModuleCat.ofHom ((ReducedFreeModule.lift ℤ (sectionValue L x V) rfl).comp
    (F.valueIso (representedPointed U) (op (SimplexCategory.mk 0)) V PUnit.unit).hom.hom)
  naturality V V' a := by
    ext u
    change ReducedFreeModule.lift ℤ (sectionValue L x V') rfl
      ((F.valueIso (representedPointed U) (op (SimplexCategory.mk 0)) V' PUnit.unit).hom
        (((F.functor.obj (representedPointed U)).obj (op (SimplexCategory.mk 0))).map a u)) =
        L.obj.map a (ReducedFreeModule.lift ℤ (sectionValue L x V) rfl
          ((F.valueIso (representedPointed U) _ V PUnit.unit).hom u))
    have e : (ReducedFreeModule.lift ℤ (sectionValue L x V') rfl).comp
        (ReducedFreeModule.map ℤ (((representedPointed U).right.map a).app
          (op (SimplexCategory.mk 0))) (basePt_restrict (W := representedPointed U) _ a)) =
        (L.obj.map a).hom.comp (ReducedFreeModule.lift ℤ (sectionValue L x V) rfl) := by
      refine ReducedFreeModule.linearMap_ext fun o => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ReducedFreeModule.map_mk]
      refine (ReducedFreeModule.lift_mk ℤ _ _ _).trans (Eq.trans ?_ (congrArg (L.obj.map a).hom
        (ReducedFreeModule.lift_mk ℤ (sectionValue L x V) rfl o)).symm)
      change sectionValue L x V' ((representedSets U).map a o) = _
      obtain _ | b := (o : Option (ULift.{1} (V.unop ⟶ U)))
      · exact (map_zero (L.obj.map a).hom).symm
      · change L.obj.map (a.unop ≫ b.down).op x = L.obj.map a (L.obj.map b.down.op x)
        rw [← ConcreteCategory.comp_apply, ← L.obj.map_comp]
        rfl
    exact (congrArg _ (val_restrict F _ a u)).trans (LinearMap.congr_fun e _)

variable (U) in
/- The generator given by the identity map. -/
def generator : ReducedFreeModule ℤ
    (basePt (representedPointed U) (op (SimplexCategory.mk 0)) (op U)) :=
  ReducedFreeModule.mk ℤ (some (ULift.up (𝟙 U)) : Option (ULift.{1} (U ⟶ U)))

variable (F) in
lemma sectionMap_generator : (sectionMap F L x).app (op U)
    ((F.valueIso (representedPointed U) (op (SimplexCategory.mk 0)) (op U) PUnit.unit).inv
      (generator U)) = x := by
  have e : (F.valueIso (representedPointed U) (op (SimplexCategory.mk 0)) (op U) PUnit.unit).hom
      ((F.valueIso (representedPointed U) (op (SimplexCategory.mk 0)) (op U) PUnit.unit).inv
        (generator U)) = generator U := Iso.inv_hom_id_apply _ _
  change ReducedFreeModule.lift ℤ (sectionValue L x (op U)) rfl
    ((F.valueIso (representedPointed U) (op (SimplexCategory.mk 0)) (op U) PUnit.unit).hom
      ((F.valueIso (representedPointed U) (op (SimplexCategory.mk 0)) (op U) PUnit.unit).inv
        (generator U))) = x
  rw [e]
  refine (ReducedFreeModule.lift_mk ℤ _ _ _).trans ?_
  exact ConcreteCategory.congr_hom (L.obj.map_id (op U)) x

variable (F) in
/- **The sheaves of pointed schemes form a separating class.** -/
theorem testSheaf_isSeparating : (ObjectProperty.ofObj (testSheaf F)).IsSeparating := by
  intro L L' f g h
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  ext x
  let adj := sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)
  let φ := sectionMap F (U := V.unop) L x
  have e := h _ (ObjectProperty.ofObj_apply _ V.unop) ((adj.homEquiv _ _).symm φ)
  have e' : φ ≫ (sheafToPresheaf _ _).map f = φ ≫ (sheafToPresheaf _ _).map g := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_right_symm]
    exact e
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app e' V)
    ((F.valueIso (representedPointed V.unop) (op (SimplexCategory.mk 0)) V PUnit.unit).inv
      (generator V.unop))
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at e₁
  have e₂ := sectionMap_generator F (U := V.unop) L x
  exact (congrArg (f.hom.app V) e₂).symm.trans (e₁.trans (congrArg (g.hom.app V) e₂))

end Separating

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
