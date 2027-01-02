/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPathFactorization
public import MathlibExt.CategoryTheory.DGSource.DGFunctorHomComplex
public import MathlibExt.CategoryTheory.Enriched.OfObjectFunction

/-!
# DG categories induced along maps of objects

Two elementary constructions of DG categories on a prescribed set of objects `S`:

* `DGInduced o`: for `o : S → E`, the morphisms from `s` to `s'` are those from `o s` to `o s'`.
* `DGInducedProd o₁ o₂`: for `o₁ : S → D` and `o₂ : S → E`, the morphisms are pairs of morphisms
  of the same degree in `D` and in `E`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex

namespace MathlibExt.DGSource

open MathlibExt.CategoryTheory.DGFibrations

universe v u u' w w'

variable {R : Type v} [CommRing R] {S : Type u}

section Induced

variable {E : Type w} [DGCategory R E]

/-- The set `S` regarded as the objects of the DG category induced from `E` along `o : S → E`. -/
@[nolint unusedArguments]
def DGInduced (_o : S → E) : Type u := S

variable (o : S → E)

/-- The DG category structure induced along a map of objects. -/
instance DGInduced.instDGCategory : DGCategory R (DGInduced o) :=
  EnrichedCategory.ofObjectFunction o

/-- The fully faithful DG functor from an induced DG category. -/
def DGInduced.ι : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) (DGInduced o) E where
  obj := o
  map _ _ := 𝟙 _

@[simp]
private theorem DGInduced.ι_obj (X : DGInduced o) : (DGInduced.ι (R := R) o).obj X = o X := rfl

private theorem DGInduced.ι_dgMap {X Y : DGInduced o} {n : ℤ} (f : DGHom R n X Y) :
    (DGInduced.ι o).dgMap n f = (show DGHom R n (o X) (o Y) from f) := by
  rw [EnrichedFunctor.dgMap_apply]
  rfl

variable {A : Type u'} [DGCategory R A]

/-- A DG functor to `E` whose values on objects factor through `o` factors through the induced
DG category. -/
theorem DGInduced.exists_lift (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A E)
    (τ : A → S) (hτ : ∀ x, o (τ x) = F.obj x) :
    ∃ G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A (DGInduced o),
      G.comp _ (DGInduced.ι o) = F ∧ ∀ x, G.obj x = τ x := by
  obtain ⟨F₀, F₁, h₁, h₂⟩ := F
  obtain rfl : (fun x ↦ o (τ x)) = F₀ := funext hτ
  refine ⟨⟨τ, F₁, h₁, h₂⟩, dgFunctor_ext (fun _ ↦ rfl) fun X Y n f ↦ heq_of_eq ?_, fun _ ↦ rfl⟩
  rw [EnrichedFunctor.comp_dgMap, DGInduced.ι_dgMap, EnrichedFunctor.dgMap_apply,
    EnrichedFunctor.dgMap_apply]
  rfl

/-- DG functors to an induced DG category are determined by their values on objects and by their
composites with the functor to `E`. -/
theorem DGInduced.functor_ext
    {F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A (DGInduced o)}
    (hobj : ∀ x, F.obj x = G.obj x)
    (h : F.comp _ (DGInduced.ι o) = G.comp _ (DGInduced.ι o)) : F = G := by
  obtain ⟨F₀, F₁, h₁, h₂⟩ := F
  obtain ⟨G₀, G₁, h₁', h₂'⟩ := G
  obtain rfl : F₀ = G₀ := funext hobj
  refine dgFunctor_ext (fun _ ↦ rfl) fun X Y n f ↦ ?_
  have := dgMap_heq_of_eq h f
  rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap, DGInduced.ι_dgMap,
    DGInduced.ι_dgMap] at this
  exact this

end Induced

section Prod

variable {D : Type w'} {E : Type w} [DGCategory R D] [DGCategory R E]

/-- The set `S` regarded as the objects of the DG category of pairs of morphisms. -/
@[nolint unusedArguments]
def DGInducedProd (_o₁ : S → D) (_o₂ : S → E) : Type u := S

namespace DGInducedProd

variable (o₁ : S → D) (o₂ : S → E)

/-- The Hom complex of pairs. -/
def homComplex (X Y : S) : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (DGHom R n (o₁ X) (o₁ Y) × DGHom R n (o₂ X) (o₂ Y)))
    (fun n ↦ ModuleCat.ofHom ((dgDifferential R n).prodMap (dgDifferential R n)))
    (fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦ Prod.ext
      (dgDifferential_dgDifferential R f.1) (dgDifferential_dgDifferential R f.2)))

/-- The differential of the induced product hom-complex acts componentwise. -/
theorem homComplex_d (X Y : S) (n : ℤ) :
    ((homComplex (R := R) o₁ o₂ X Y).d n (n + 1)).hom =
      (dgDifferential R n).prodMap (dgDifferential R n) := by
  simp only [homComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]

/-- Componentwise composition. -/
def comp {X Y Z : S} (p q n : ℤ) (e : p + q = n) :
    (DGHom R p (o₁ X) (o₁ Y) × DGHom R p (o₂ X) (o₂ Y)) →ₗ[R]
      (DGHom R q (o₁ Y) (o₁ Z) × DGHom R q (o₂ Y) (o₂ Z)) →ₗ[R]
        (DGHom R n (o₁ X) (o₁ Z) × DGHom R n (o₂ X) (o₂ Z)) :=
  LinearMap.mk₂ R (fun f g ↦ (dgComp R f.1 g.1 e, dgComp R f.2 g.2 e))
    (fun _ _ _ ↦ Prod.ext (add_dgComp R _ _ _ _) (add_dgComp R _ _ _ _))
    (fun _ _ _ ↦ Prod.ext (smul_dgComp R _ _ _ _) (smul_dgComp R _ _ _ _))
    (fun _ _ _ ↦ Prod.ext (dgComp_add R _ _ _ _) (dgComp_add R _ _ _ _))
    (fun _ _ _ ↦ Prod.ext (dgComp_smul R _ _ _ _) (dgComp_smul R _ _ _ _))

/-- The Hom-complex data of the DG category of pairs. -/
def homComplexData : DGCategoryData R (DGInducedProd o₁ o₂) where
  hom := homComplex o₁ o₂
  comp := comp o₁ o₂
  id X := (dgId R (o₁ X), dgId R (o₂ X))
  d_comp e f g := by
    rw [homComplex_d, homComplex_d, homComplex_d]
    exact Prod.ext (dgDifferential_dgComp R f.1 g.1 e) (dgDifferential_dgComp R f.2 g.2 e)
  comp_assoc hpq hqr hn f g h := Prod.ext (dgComp_assoc R f.1 g.1 h.1 hpq hqr hn)
    (dgComp_assoc R f.2 g.2 h.2 hpq hqr hn)
  id_comp g := Prod.ext (dgId_dgComp R g.1) (dgId_dgComp R g.2)
  comp_id f := Prod.ext (dgComp_dgId R f.1) (dgComp_dgId R f.2)

/-- The DG category structure given by componentwise operations. -/
instance instDGCategory : DGCategory R (DGInducedProd o₁ o₂) :=
  (homComplexData o₁ o₂).toDGCategory

variable {o₁ o₂}

/-- The first component. -/
def fst {X Y : DGInducedProd o₁ o₂} {n : ℤ} :
    DGHom R n X Y →ₗ[R] DGHom R n (o₁ X) (o₁ Y) := LinearMap.fst R _ _

/-- The second component. -/
def snd {X Y : DGInducedProd o₁ o₂} {n : ℤ} :
    DGHom R n X Y →ₗ[R] DGHom R n (o₂ X) (o₂ Y) := LinearMap.snd R _ _

/-- A morphism given by its components. -/
def homMk (X Y : DGInducedProd o₁ o₂) {n : ℤ} (f : DGHom R n (o₁ X) (o₁ Y))
    (g : DGHom R n (o₂ X) (o₂ Y)) : DGHom R n X Y :=
  show DGHom R n (o₁ X) (o₁ Y) × DGHom R n (o₂ X) (o₂ Y) from (f, g)

variable {X Y Z : DGInducedProd o₁ o₂}

private theorem fst_homMk {n : ℤ} (f : DGHom R n (o₁ X) (o₁ Y)) (g : DGHom R n (o₂ X) (o₂ Y)) :
    fst (homMk X Y f g) = f := rfl

private theorem snd_homMk {n : ℤ} (f : DGHom R n (o₁ X) (o₁ Y)) (g : DGHom R n (o₂ X) (o₂ Y)) :
    snd (homMk X Y f g) = g := rfl

/-- A morphism in the induced product is determined by its two components. -/
theorem hom_ext {n : ℤ} {f g : DGHom R n X Y} (h₁ : fst f = fst g) (h₂ : snd f = snd g) : f = g :=
  Prod.ext h₁ h₂

/-- The first projection commutes with the differential on homogeneous morphisms. -/
theorem fst_d {n : ℤ} (f : DGHom R n X Y) :
    fst (dgDifferential R n f) = dgDifferential R n (fst f) :=
  congrArg Prod.fst (LinearMap.congr_fun (homComplex_d o₁ o₂ X Y n) f)

/-- The second projection commutes with the differential on homogeneous morphisms. -/
theorem snd_d {n : ℤ} (f : DGHom R n X Y) :
    snd (dgDifferential R n f) = dgDifferential R n (snd f) :=
  congrArg Prod.snd (LinearMap.congr_fun (homComplex_d o₁ o₂ X Y n) f)

/-- In consecutive degrees the first projection commutes with the hom-complex differential. -/
theorem fst_d' {n m : ℤ} (e : n + 1 = m) (f : DGHom R n X Y) :
    fst (((dgHomComplex R X Y).d n m).hom f) =
      ((dgHomComplex R (o₁ X) (o₁ Y)).d n m).hom (fst f) := by
  subst e
  exact fst_d f

/-- In consecutive degrees the second projection commutes with the hom-complex differential. -/
theorem snd_d' {n m : ℤ} (e : n + 1 = m) (f : DGHom R n X Y) :
    snd (((dgHomComplex R X Y).d n m).hom f) =
      ((dgHomComplex R (o₂ X) (o₂ Y)).d n m).hom (snd f) := by
  subst e
  exact snd_d f

/-- The first projection preserves composition of homogeneous morphisms. -/
theorem fst_comp {p q n : ℤ} (f : DGHom R p X Y) (g : DGHom R q Y Z) (e : p + q = n) :
    fst (dgComp R f g e) = dgComp R (fst f) (fst g) e :=
  congrArg Prod.fst ((homComplexData o₁ o₂).dgComp_toDGCategory f g e)

/-- The second projection preserves composition of homogeneous morphisms. -/
theorem snd_comp {p q n : ℤ} (f : DGHom R p X Y) (g : DGHom R q Y Z) (e : p + q = n) :
    snd (dgComp R f g e) = dgComp R (snd f) (snd g) e :=
  congrArg Prod.snd ((homComplexData o₁ o₂).dgComp_toDGCategory f g e)

/-- The first component of an identity is the identity of the first object. -/
theorem fst_dgId : fst (dgId R X) = dgId R (o₁ X) :=
  congrArg Prod.fst ((homComplexData o₁ o₂).dgId_toDGCategory X)

/-- The second component of an identity is the identity of the second object. -/
theorem snd_dgId : snd (dgId R X) = dgId R (o₂ X) :=
  congrArg Prod.snd ((homComplexData o₁ o₂).dgId_toDGCategory X)

variable (o₁ o₂)

/-- The projection to the first factor. -/
def projFst : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) (DGInducedProd o₁ o₂) D :=
  EnrichedFunctor.ofDGMap o₁ (fun _ ↦ fst) (fun _ f ↦ fst_d f) (fun _ ↦ fst_dgId)
    (fun f g e ↦ fst_comp f g e)

/-- The projection to the second factor. -/
def projSnd : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) (DGInducedProd o₁ o₂) E :=
  EnrichedFunctor.ofDGMap o₂ (fun _ ↦ snd) (fun _ f ↦ snd_d f) (fun _ ↦ snd_dgId)
    (fun f g e ↦ snd_comp f g e)

variable {o₁ o₂}

/-- On homogeneous morphisms the first projection functor takes the first component. -/
theorem projFst_dgMap {n : ℤ} (f : DGHom R n X Y) : (projFst o₁ o₂).dgMap n f = fst f :=
  EnrichedFunctor.dgMap_ofDGMap (C := DGInducedProd o₁ o₂) o₁ (fun _ ↦ fst) (fun _ f ↦ fst_d f)
    (fun _ ↦ fst_dgId) (fun f g e ↦ fst_comp f g e) n f

/-- On homogeneous morphisms the second projection functor takes the second component. -/
theorem projSnd_dgMap {n : ℤ} (f : DGHom R n X Y) : (projSnd o₁ o₂).dgMap n f = snd f :=
  EnrichedFunctor.dgMap_ofDGMap (C := DGInducedProd o₁ o₂) o₂ (fun _ ↦ snd) (fun _ f ↦ snd_d f)
    (fun _ ↦ snd_dgId) (fun f g e ↦ snd_comp f g e) n f

section Lift

variable {A : Type u'} [DGCategory R A]
  (F₁ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A D)
  (F₂ : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A E)

/-- The action on homogeneous morphisms of the DG functor with two given components. -/
def liftMap {x y : A} (n : ℤ) :
    DGHom R n x y →ₗ[R] DGHom R n (C := DGInducedProd F₁.obj F₂.obj) x y :=
  (F₁.dgMap n).prod (F₂.dgMap n)

/-- Pairing the two functors on morphisms commutes with the differential. -/
theorem liftMap_d {x y : A} (n : ℤ) (f : DGHom R n x y) :
    liftMap F₁ F₂ (n + 1) (dgDifferential R n f) = dgDifferential R n (liftMap F₁ F₂ n f) :=
  hom_ext (o₁ := F₁.obj) (o₂ := F₂.obj)
    ((F₁.dgMap_dgDifferential f).trans (fst_d (liftMap F₁ F₂ n f)).symm)
    ((F₂.dgMap_dgDifferential f).trans (snd_d (liftMap F₁ F₂ n f)).symm)

/-- Pairing the two functors on morphisms preserves identities. -/
theorem liftMap_dgId (x : A) :
    liftMap F₁ F₂ 0 (dgId R x) = dgId R (C := DGInducedProd F₁.obj F₂.obj) x :=
  hom_ext (o₁ := F₁.obj) (o₂ := F₂.obj) ((F₁.dgMap_dgId x).trans fst_dgId.symm)
    ((F₂.dgMap_dgId x).trans snd_dgId.symm)

/-- Pairing the two functors on morphisms preserves homogeneous composition. -/
theorem liftMap_dgComp {x y z : A} {p q n : ℤ} (f : DGHom R p x y) (g : DGHom R q y z)
    (e : p + q = n) : liftMap F₁ F₂ n (dgComp R f g e) =
      dgComp R (liftMap F₁ F₂ p f) (liftMap F₁ F₂ q g) e :=
  hom_ext (o₁ := F₁.obj) (o₂ := F₂.obj)
    ((F₁.dgMap_dgComp f g e).trans (fst_comp (liftMap F₁ F₂ p f) (liftMap F₁ F₂ q g) e).symm)
    ((F₂.dgMap_dgComp f g e).trans (snd_comp (liftMap F₁ F₂ p f) (liftMap F₁ F₂ q g) e).symm)

/-- The DG functor with two given components; it is the identity on objects. -/
def lift : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A
    (DGInducedProd F₁.obj F₂.obj) :=
  EnrichedFunctor.ofDGMap (C := A) (D := DGInducedProd F₁.obj F₂.obj) (fun x ↦ x)
    (liftMap F₁ F₂) (liftMap_d F₁ F₂) (liftMap_dgId F₁ F₂) (liftMap_dgComp F₁ F₂)

/-- The lifted functor acts on homogeneous morphisms by pairing the two given maps. -/
theorem lift_dgMap {x y : A} {n : ℤ} (f : DGHom R n x y) :
    (lift F₁ F₂).dgMap n f = liftMap F₁ F₂ n f :=
  EnrichedFunctor.dgMap_ofDGMap (C := A) (D := DGInducedProd F₁.obj F₂.obj) (fun x ↦ x)
    (liftMap F₁ F₂) (liftMap_d F₁ F₂) (liftMap_dgId F₁ F₂) (liftMap_dgComp F₁ F₂) n f

/-- Composing the lift with the first projection recovers the first functor. -/
theorem lift_projFst : (lift F₁ F₂).comp _ (projFst F₁.obj F₂.obj) = F₁ := by
  refine dgFunctor_ext (fun _ ↦ rfl) fun X Y n f ↦ heq_of_eq ?_
  exact (EnrichedFunctor.comp_dgMap _ _ _).trans
    ((projFst_dgMap _).trans (congrArg _ (lift_dgMap F₁ F₂ f)))

/-- Composing the lift with the second projection recovers the second functor. -/
theorem lift_projSnd : (lift F₁ F₂).comp _ (projSnd F₁.obj F₂.obj) = F₂ := by
  refine dgFunctor_ext (fun _ ↦ rfl) fun X Y n f ↦ heq_of_eq ?_
  exact (EnrichedFunctor.comp_dgMap _ _ _).trans
    ((projSnd_dgMap _).trans (congrArg _ (lift_dgMap F₁ F₂ f)))

end Lift

end DGInducedProd

end Prod

end MathlibExt.DGSource
