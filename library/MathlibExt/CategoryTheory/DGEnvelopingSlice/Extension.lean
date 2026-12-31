/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGEnvelopingSlice.Maps
public import MathlibExt.CategoryTheory.DGModuleAcyclicHom
import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ProjectiveReplacement
import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ResolvedDiagram
import MathlibExt.CategoryTheory.CofibrantDGModuleScalarExtension
import MathlibExt.CategoryTheory.DGScalarExtensionUnit

/-!
# Cofibrant slices and extension of scalars in one variable

Let `C`, `D` and `D'` be DG categories over a commutative ring, with no flatness assumption, and let
`g : D ⟶ D'` be a DG functor.

* `isCofibrantModule_slice`: if `C` is cofibrant, then the slices of a cofibrant module over
  `C^op ⊗ D` are cofibrant modules over `D`.
* `exists_slicewise_extension`: a module over `C^op ⊗ D` with cofibrant slices has an extension of
  scalars along `1 ⊗ g` whose slices are the extensions of scalars of its slices along `g`.

Both statements are derived here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.CategoryTheory.DGModuleConeShiftModels (moduleCycle)
open MathlibExt.CategoryTheory.DGModuleAcyclicHom (ofCycle moduleCycle_ofCycle moduleCycle_comp
  moduleCycle_id)
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGEnvelopingSlice

open Internal

universe u

variable {k : Type u} [CommRing k] {A B C D D' : DGCat k}

/-- The full inclusion of cofibrant modules, with literal values. -/
private def rawInclusion (D : DGCat k) :
    EnrichedFunctor (Cochains k) (DGDerivedModules k D) (RightModule k D) where
  obj M := M.obj
  map _ _ := 𝟙 _

/-! ### Slices of cofibrant modules -/

private theorem moduleCycle_injective {M N : RightModule k A} {a b : M ⟶ N}
    (h : moduleCycle a = moduleCycle b) : a = b :=
  (DGFunctor.homEquivDGCycles k M N).injective (Subtype.ext h)

namespace Internal

-- Restriction of a morphism of right DG modules along a DG functor.
@[nolint docBlame]
def restrictMap (f : A ⟶ B) {M N : RightModule k B} (a : M ⟶ N) :
    restrictModule f M ⟶ restrictModule f N :=
  ofCycle (restrictHom f (moduleCycle a))
    (restrictHom_closed f (DGModuleHomogeneousMaps.dgDifferential_moduleCycle a))

-- The closed homogeneous map of a restricted morphism.
theorem moduleCycle_restrictMap (f : A ⟶ B) {M N : RightModule k B} (a : M ⟶ N) :
    moduleCycle (restrictMap f a) = restrictHom f (moduleCycle a) := moduleCycle_ofCycle _ _

-- The components of a restricted morphism.
theorem moduleComponent_restrictMap (f : A ⟶ B) {M N : RightModule k B} (a : M ⟶ N) (x : Aᵒᵖ) :
    moduleComponent (restrictMap f a) x = moduleComponent a (op (f.obj x.unop)) := by
  ext1 i
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  have e := (mapAt_moduleCycle (restrictMap f a) x i m).symm
  rw [moduleCycle_restrictMap, mapAt_restrictHom] at e
  exact e.trans (mapAt_moduleCycle a (op (f.obj x.unop)) i m)

end Internal

private theorem restrictMap_comp (f : A ⟶ B) {M N P : RightModule k B} (a : M ⟶ N) (b : N ⟶ P) :
    restrictMap f (a ≫ b) = restrictMap f a ≫ restrictMap f b := by
  apply moduleCycle_injective
  rw [moduleCycle_comp, moduleCycle_restrictMap, moduleCycle_restrictMap, moduleCycle_restrictMap,
    moduleCycle_comp, restrictHom_comp]

private theorem restrictMap_id (f : A ⟶ B) (M : RightModule k B) : restrictMap f (𝟙 M) = 𝟙 _ := by
  apply moduleCycle_injective
  rw [moduleCycle_restrictMap, moduleCycle_id, moduleCycle_id]
  exact EnrichedFunctor.dgMap_dgId _ _

/-- **Slices of cofibrant modules.** Let `C` be a cofibrant DG category and let `P` be a cofibrant
right DG module over `C^op ⊗ D`. Then, for every object `x` of `C`, the slice `P(x, -)` is a
cofibrant right DG module over `D`. -/
theorem isCofibrantModule_slice (hC : IsCofibrant C) {P : RightModule k (enveloping C D)}
    (hP : IsCofibrantModule P) (x : C) : IsCofibrantModule (slice P x) := by
  have hI : rawInclusion D = DGFullSubcategory.inclusion k := by
    apply EnrichedFunctor.ext _ (fun X ↦ (DGFullSubcategory.inclusion_obj _ X).symm)
    intro X Y
    rw [DGFullSubcategory.inclusion_map]
    exact Category.id_comp _
  -- Resolve the slices of `P` by cofibrant modules, functorially in `C`.
  let F : EnrichedFunctor (Cochains k) C (RightModule k D) := (curry P).toEnrichedFunctor
  let Z : DGReplacementIndex.Resolved F (rawInclusion D) := by
    rw [hI]
    exact DGReplacementIndex.resolve F
      (fun x => DGModuleCells.projectiveReplacement (slice P x)) hC
  let B : Bimodule k C D := ⟨Z.functor.comp (Cochains k) (rawInclusion D)⟩
  let s (x : C) : DGHom k 0 (B.toEnrichedFunctor.obj x) (slice P x) := Z.augmentation.dgApp x
  have hs (x : C) : dgDifferential k 0 (s x) = 0 :=
    (mem_dgCycles k).1 (Z.augmentation.dgApp_mem_dgCycles x)
  have hf : ∀ {x x' : C} {p r : ℤ} (a : DGHom k p x x') (h₁ : p + 0 = r) (h₂ : 0 + p = r),
      dgComp k (B.toEnrichedFunctor.dgMap p a) (s x') h₁ =
        (p * 0).negOnePow • dgComp k (s x) (sliceAction P a) h₂ := by
    intro x x' p r a h₁ h₂
    obtain rfl : r = p := by omega
    rw [mul_zero, Int.negOnePow_zero, one_smul, ← curry_dgMap]
    exact DGNatTrans.dgComp_dgMap_dgApp Z.augmentation a
  -- The resulting trivial fibration onto `P` has a section, since `P` is cofibrant.
  obtain ⟨q, hq⟩ := exists_moduleCycle_eq (homOfSlices s hf) (homOfSlices_closed s hf hs)
  have hcomp (x : C) (y : Dᵒᵖ) : moduleComponent q (moduleIndex C D x y) =
      moduleComponent (ofCycle (s x) (hs x)) y := by
    ext1 i
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    refine (mapAt_moduleCycle q (moduleIndex C D x y) i m).symm.trans
      (Eq.trans ?_ (mapAt_moduleCycle (ofCycle (s x) (hs x)) y i m))
    rw [hq, moduleCycle_ofCycle]
    exact mapAt_homOfSlices s hf x y (add_zero i) m
  have hq' : IsModuleTrivialFibration q := by
    rintro ⟨⟨⟨x⟩, y⟩⟩
    have h := Z.trivial x (op y)
    change QuasiIso (moduleComponent q (moduleIndex C D x (op y))) ∧
      ∀ n, Function.Surjective ((moduleComponent q (moduleIndex C D x (op y))).f n)
    rw [hcomp]
    exact h
  obtain ⟨r, hr⟩ := hP _ _ q hq' (𝟙 P)
  -- So each slice of `P` is a retract of a cofibrant module.
  have hZ : IsCofibrantModule (slice (uncurry B) x) := by
    rw [slice_uncurry]
    exact (Z.functor.obj x).property
  intro N N' t ht f
  obtain ⟨l, hl⟩ := hZ N N' t ht (restrictMap (inclRight C D x) q ≫ f)
  refine ⟨restrictMap (inclRight C D x) r ≫ l, ?_⟩
  rw [Category.assoc, hl, ← Category.assoc, ← restrictMap_comp, hr, restrictMap_id,
    Category.id_comp]

/-! ### Extension of scalars slice by slice -/

/-- A degree-zero homogeneous map `u : M ⟶ f^* L` exhibits `L` as an extension of scalars of `M`
along the DG functor `f` if every homogeneous map `M ⟶ f^* N`, of any degree, is the composite of
`u` with `f^* a` for a unique homogeneous map `a : L ⟶ N`. -/
def IsExtension (f : A ⟶ B) {M : RightModule k A} {L : RightModule k B}
    (u : DGHom k 0 M (restrictModule f L)) : Prop :=
  ∀ (N : RightModule k B) (n : ℤ),
    Function.Bijective fun a : DGHom k n L N => dgComp k u (restrictHom f a) (zero_add n)

namespace Internal

-- The unit of a model of the extension of scalars of cofibrant modules is an extension of scalars.
theorem isExtension_unit {f : A ⟶ B} (X : ExtensionModel f (enriched_dg_module_restriction k A B f))
    (M : DGDerivedModules k A) : IsExtension f (L := (X.functor.obj M).obj) (X.unit M) := by
  intro N n
  have h : (fun a : DGHom k n (X.functor.obj M).obj N =>
      dgComp k (X.unit M) (restrictHom f a) (zero_add n)) = fun a => (X.homIso M N).hom.f n a :=
    funext fun a => (X.hom_formula M N n a).symm
  exact (congrArg Function.Bijective h).mpr
    (ConcreteCategory.bijective_of_isIso ((X.homIso M N).hom.f n))

-- A natural family of closed extensions of scalars along `g` from the slices of `P` to the values
-- of a bimodule `B`.
@[nolint docBlame]
structure ExtensionFamily (g : D ⟶ D') (P : RightModule k (enveloping C D))
    (B : Bimodule k C D') where
  /-- The extension of scalars of the slice at `x`. -/
  unitAt : ∀ x, DGHom k 0 (slice P x) (restrictModule g (B.toEnrichedFunctor.obj x))
  -- Each member of the family is closed.
  closed : ∀ x, dgDifferential k 0 (unitAt x) = 0
  -- The family commutes with the arrows of the first variable.
  natural : ∀ {x x' : C} {p : ℤ} (a : DGHom k p x x'),
    dgComp k (sliceAction P a) (unitAt x') (add_zero p) =
      dgComp k (unitAt x) (restrictHom g (B.toEnrichedFunctor.dgMap p a)) (zero_add p)
  -- Each member of the family is an extension of scalars.
  isExtension : ∀ x, IsExtension g (unitAt x)

namespace ExtensionFamily

variable {g : D ⟶ D'} {P : RightModule k (enveloping C D)} {B : Bimodule k C D'}
  (U : ExtensionFamily g P B)

private theorem mapAt_left {x x' : C} {p : ℤ} (a : DGHom k p x x') (y : Dᵒᵖ) {i j i' j' : ℤ}
    (h : i + p = i') (e : i' + 0 = j') (f : i + 0 = j) (r : j + p = j')
    (m : Fiber P (moduleIndex C D x y) i) :
    mapAt (U.unitAt x') y e (act P (leftArrow a y) h m) = (p * 0).negOnePow •
      act (restrictModule (mapRight g C) (uncurry B)) (leftArrow a y) r
        (mapAt (U.unitAt x) y f m) := by
  have h₁ := congrArg (fun z => mapAt z y (show i + p = j' by omega) m) (U.natural a)
  rw [mapAt_dgComp _ _ _ _ _ h e, mapAt_dgComp _ _ _ _ _ f r, mapAt_sliceAction, mapAt_restrictHom,
    zero_mul, mul_zero, Int.negOnePow_zero, one_smul, one_smul] at h₁
  rw [act_restrict_leftArrow, mul_zero, Int.negOnePow_zero, one_smul]
  exact h₁.trans (act_uncurry_leftArrow B a (opObj g y) r _).symm

private theorem mapAt_right (x : C) {y y' : Dᵒᵖ} {q : ℤ} (b : DGHom k q y y') {i j i' j' : ℤ}
    (h : i + q = i') (e : i' + 0 = j') (f : i + 0 = j) (r : j + q = j')
    (m : Fiber P (moduleIndex C D x y) i) :
    mapAt (U.unitAt x) y' e (act P (rightArrow x b) h m) = (q * 0).negOnePow •
      act (restrictModule (mapRight g C) (uncurry B)) (rightArrow x b) r
        (mapAt (U.unitAt x) y f m) := by
  have h₁ := mapAt_act (U.unitAt x) b h e f r m
  rw [act_slice] at h₁
  refine h₁.trans (congrArg ((q * 0).negOnePow • ·) ?_)
  rw [act_restrict_rightArrow]
  exact (DGScalarExtensionUnit.act_restrictModule g _ b r _).trans
    (act_uncurry_rightArrow B x (opMap g b) r _).symm

/-- The map `P ⟶ (1 ⊗ g)^* B` assembled from the extensions of the slices. -/
private def unit : DGHom k 0 P (restrictModule (mapRight g C) (uncurry B)) :=
  homOfGenerators (fun Z _ _ h => mapAt (U.unitAt Z.unop.1.unop) (op Z.unop.2) h)
    U.mapAt_left U.mapAt_right

private theorem mapAt_unit (x : C) (y : Dᵒᵖ) {i j : ℤ} (h : i + 0 = j)
    (m : Fiber P (moduleIndex C D x y) i) :
    mapAt U.unit (moduleIndex C D x y) h m = mapAt (U.unitAt x) y h m :=
  mapAt_homOfGenerators (M := P) (N := restrictModule (mapRight g C) (uncurry B)) (n := 0)
    (fun Z _ _ h => mapAt (U.unitAt Z.unop.1.unop) (op Z.unop.2) h)
    U.mapAt_left U.mapAt_right (moduleIndex C D x y) h m

private theorem unit_closed : dgDifferential k 0 U.unit = 0 := by
  refine ext_mapAt fun Z i j h m => ?_
  rcases Z with ⟨⟨⟨x⟩, y⟩⟩
  have e := congrArg (fun z => mapAt z (op y) h m) (U.closed x)
  rw [mapAt_dgDifferential _ _ h rfl (show i + 1 + 0 = j by omega)] at e
  rw [mapAt_dgDifferential _ _ h rfl (show i + 1 + 0 = j by omega)]
  have e₁ := U.mapAt_unit x (op y) rfl m
  have e₂ := U.mapAt_unit x (op y) (show i + 1 + 0 = j by omega)
    ((P.toEnrichedFunctor.obj (moduleIndex C D x (op y))).d i (i + 1) m)
  exact (congrArg₂ (fun a b => ((uncurry B).toEnrichedFunctor.obj
    (moduleIndex C D' x (opObj g (op y)))).d (i + 0) j a + ((0 : ℤ) + 1).negOnePow • b) e₁ e₂).trans
      (e.trans ((mapAt_zero (M := slice P x)
        (N := restrictModule g (B.toEnrichedFunctor.obj x)) (op y) h m).trans
          (mapAt_zero (M := P) (N := restrictModule (mapRight g C) (uncurry B))
            (moduleIndex C D x (op y)) h m).symm))

private theorem isExtension_sliceHom_unit (x : C) : IsExtension g (sliceHom g x U.unit) := by
  have key : ∀ (S : RightModule k D') (_ : S = B.toEnrichedFunctor.obj x)
      (v : DGHom k 0 (slice P x) (restrictModule g S)) (_ : HEq v (U.unitAt x)),
      IsExtension g v := by
    rintro _ rfl v hv
    obtain rfl := eq_of_heq hv
    exact U.isExtension x
  refine key _ (slice_uncurry B x) _ (heq_of_mapAt rfl
    (congrArg (restrictModule g) (slice_uncurry B x)) _ _ fun y _ _ h m m' hm => ?_)
  obtain rfl := eq_of_heq hm
  exact heq_of_eq ((mapAt_sliceHom g x _ y h m).trans (U.mapAt_unit x y h m))

private theorem isExtension_unit : IsExtension (mapRight g C) U.unit := by
  intro N n
  constructor
  · intro s s' h
    refine ext_mapAt fun Z i j e m => ?_
    rcases Z with ⟨⟨⟨x⟩, y⟩⟩
    have h₁ := congrArg (sliceHom g x) h
    dsimp only at h₁
    rw [sliceHom_comp, sliceHom_comp] at h₁
    have h₂ := (U.isExtension_sliceHom_unit x (slice N x) n).1 h₁
    have h₃ := congrArg (fun z : DGHom k n (slice (uncurry B) x) (slice N x) =>
      mapAt z (op y) e m) h₂
    rw [mapAt_restrictHom, mapAt_restrictHom] at h₃
    exact h₃
  · intro t
    choose s hs using fun x : C => (U.isExtension x (slice N x) n).2 (sliceHom g x t)
    have hf : ∀ {x x' : C} {p r : ℤ} (a : DGHom k p x x') (h₁ : p + n = r) (h₂ : n + p = r),
        dgComp k (B.toEnrichedFunctor.dgMap p a) (s x') h₁ =
          (p * n).negOnePow • dgComp k (s x) (sliceAction N a) h₂ := by
      intro x x' p r a h₁ h₂
      apply (U.isExtension x (slice N x') r).1
      dsimp only
      rw [restrictHom_comp, ← dgComp_assoc k _ _ _ (zero_add p) h₁ (by omega),
        ← U.natural, dgComp_assoc k _ _ _ (add_zero p) (zero_add n) (by omega)]
      have e₁ := hs x'
      have e₂ := hs x
      dsimp only at e₁ e₂
      rw [e₁, restrictHom_units_smul, dgComp_units_smul, restrictHom_comp,
        ← dgComp_assoc k _ _ _ (zero_add n) h₂ (by omega), e₂]
      exact sliceAction_comp_sliceHom g t a h₁ h₂
    refine ⟨homOfSlices s hf, ext_mapAt fun Z i j e m => ?_⟩
    rcases Z with ⟨⟨⟨x⟩, y⟩⟩
    have h₃ := congrArg (fun z => mapAt z (op y) e m) (hs x)
    dsimp only at h₃
    rw [mapAt_dgComp _ _ _ _ _ (add_zero i) e, mapAt_restrictHom, mapAt_sliceHom] at h₃
    dsimp only
    rw [mapAt_dgComp _ _ _ _ _ (add_zero i) e, mapAt_restrictHom]
    have h₄ := U.mapAt_unit x (op y) (add_zero i) m
    have h₅ := mapAt_homOfSlices s hf x (opObj g (op y)) e
      (mapAt (U.unitAt x) (op y) (add_zero i) m)
    exact ((congrArg (fun z => (0 * n).negOnePow • mapAt (homOfSlices s hf)
      (moduleIndex C D' x (opObj g (op y))) e z) h₄).trans
        (congrArg ((0 * n).negOnePow • ·) h₅)).trans h₃

end ExtensionFamily

end Internal

section Slicewise

variable {g : D ⟶ D'} (X : ExtensionModel g (enriched_dg_module_restriction k D D' g))
  (P : RightModule k (enveloping C D)) (hP : ∀ x, IsCofibrantModule (slice P x))

private abbrev cofibrantSlice (x : C) : DGDerivedModules k D := ⟨slice P x, hP x⟩

/-- The DG functor `x ↦ P(x, -)` into cofibrant modules. -/
private def curryCofibrant : EnrichedFunctor (Cochains k) C (DGDerivedModules k D) where
  obj := cofibrantSlice P hP
  map x x' := (curry P).toEnrichedFunctor.map x x'
  map_id x := (curry P).toEnrichedFunctor.map_id x
  map_comp x x' x'' := (curry P).toEnrichedFunctor.map_comp x x' x''

/-- The bimodule obtained by extending every slice along `g`. -/
private def extendedBimodule : Bimodule k C D' :=
  ⟨((curryCofibrant P hP).comp (Cochains k) X.functor).comp (Cochains k) (rawInclusion D')⟩

private theorem extendedBimodule_dgMap {x x' : C} {p : ℤ} (a : DGHom k p x x') :
    (extendedBimodule X P hP).toEnrichedFunctor.dgMap p a = X.functor.dgMap p
      (X := cofibrantSlice P hP x) (Y := cofibrantSlice P hP x') (sliceAction P a) := by
  have e : (curryCofibrant P hP).dgMap p a = sliceAction P a := by
    rw [← curry_dgMap, EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply]
    rfl
  rw [← e]
  refine (EnrichedFunctor.comp_dgMap _ (rawInclusion D') a).trans ?_
  rw [EnrichedFunctor.dgMap_apply]
  exact EnrichedFunctor.comp_dgMap _ X.functor a

/-- The extensions of the slices of `P`. -/
private def extensionFamily : ExtensionFamily g P (extendedBimodule X P hP) where
  unitAt x := X.unit (cofibrantSlice P hP x)
  closed x := X.unit_closed (cofibrantSlice P hP x)
  natural {x x' p} a := by
    have h := X.source_naturality (cofibrantSlice P hP x) (cofibrantSlice P hP x')
      (X.functor.obj (cofibrantSlice P hP x')).obj p 0 p (sliceAction P a) (dgId k _) (add_zero p)
    rw [X.hom_formula, X.hom_formula, EnrichedFunctor.dgMap_dgId, dgComp_dgId, dgComp_dgId] at h
    rw [extendedBimodule_dgMap]
    exact h.symm
  isExtension x := Internal.isExtension_unit X (cofibrantSlice P hP x)

end Slicewise

/-- **Extension of scalars in one variable is computed slice by slice.** Let `g : D ⟶ D'` be a DG
functor, and let `P` be a right DG module over `C^op ⊗ D` whose slices `P(x, -)` are cofibrant. Then
there are a right DG module `E` over `C^op ⊗ D'` and a closed homogeneous map `P ⟶ (1 ⊗ g)^* E` of
degree zero which exhibits `E` as an extension of scalars of `P` along `1 ⊗ g`, and whose slice at
every object `x` of `C` exhibits `E(x, -)` as an extension of scalars of `P(x, -)` along `g`. -/
theorem exists_slicewise_extension (g : D ⟶ D') (P : RightModule k (enveloping C D))
    (hP : ∀ x, IsCofibrantModule (slice P x)) :
    ∃ (E : RightModule k (enveloping C D')) (u : DGHom k 0 P (restrictModule (mapRight g C) E)),
      dgDifferential k 0 u = 0 ∧ IsExtension (mapRight g C) u ∧
        ∀ x, IsExtension g (sliceHom g x u) :=
  let U := extensionFamily (cofibrant_dg_module_scalar_extension k D D' g
    (enriched_dg_module_restriction k D D' g)) P hP
  ⟨_, U.unit, U.unit_closed, U.isExtension_unit, U.isExtension_sliceHom_unit⟩

namespace Internal

-- A natural family of extensions of scalars between the values of two bimodules gives a closed map
-- between the modules of these bimodules whose slices are extensions of scalars.
theorem exists_uncurry_extension {g : D ⟶ D'} (R : RestrictionModel g) {B : Bimodule k C D}
    {B' : Bimodule k C D'}
    (u : ∀ x, DGHom k 0 (B.toEnrichedFunctor.obj x)
      (R.functor.obj (B'.toEnrichedFunctor.obj x)))
    (closed : ∀ x, dgDifferential k 0 (u x) = 0)
    (natural : ∀ {x x' : C} {p : ℤ} (a : DGHom k p x x'),
      dgComp k (B.toEnrichedFunctor.dgMap p a) (u x') (add_zero p) =
        dgComp k (u x) (R.functor.dgMap p (B'.toEnrichedFunctor.dgMap p a)) (zero_add p))
    (bijective : ∀ (x : C) (N : RightModule k D') (n : ℤ),
      Function.Bijective fun a : DGHom k n (B'.toEnrichedFunctor.obj x) N =>
        dgComp k (u x) (R.functor.dgMap n a) (zero_add n)) :
    ∃ v : DGHom k 0 (uncurry B) (restrictModule (mapRight g C) (uncurry B')),
      dgDifferential k 0 v = 0 ∧ ∀ x, IsExtension g (sliceHom g x v) := by
  obtain rfl := DGScalarExtension.unique_res R
  -- Transport each map along the identification of the slice of `uncurry B` with a value of `B`.
  have key : ∀ x, ∃ v : DGHom k 0 (slice (uncurry B) x)
      (restrictModule g (B'.toEnrichedFunctor.obj x)), dgDifferential k 0 v = 0 ∧
        IsExtension g v ∧ ∀ (y : Dᵒᵖ) {i j : ℤ} (h : i + 0 = j) (m : Fiber (uncurry B)
          (moduleIndex C D x y) i), mapAt v y h m = mapAt (u x) y h m := by
    intro x
    have nat : ∀ {y y' : Dᵒᵖ} {q : ℤ} (b : DGHom k q y y') {i j i' j' : ℤ} (h : i + q = i')
        (e : i' + 0 = j') (f : i + 0 = j) (r : j + q = j') (m : Fiber (slice (uncurry B) x) y i),
        mapAt (u x) y' e (act (slice (uncurry B) x) b h m) = (q * 0).negOnePow •
          act (restrictModule g (B'.toEnrichedFunctor.obj x)) b r (mapAt (u x) y f m) := by
      intro y y' q b i j i' j' h e f r m
      rw [act_slice, act_uncurry_rightArrow]
      exact mapAt_act (u x) b h e f r m
    let v : DGHom k 0 (slice (uncurry B) x) (restrictModule g (B'.toEnrichedFunctor.obj x)) :=
      ofMapAt (fun y _ _ h => mapAt (u x) y h) nat
    have hv : ∀ (y : Dᵒᵖ) {i j : ℤ} (h : i + 0 = j) (m : Fiber (uncurry B)
        (moduleIndex C D x y) i), mapAt v y h m = mapAt (u x) y h m := fun y _ _ h m =>
      mapAt_ofMapAt (M := slice (uncurry B) x) (fun y _ _ h => mapAt (u x) y h) nat y h m
    have e : HEq v (u x) := heq_of_mapAt (slice_uncurry B x) rfl _ _ fun y i j h m m' hm => by
      obtain rfl := eq_of_heq hm
      exact heq_of_eq (hv y h m)
    have transfer : ∀ (S : RightModule k D) (_ : S = B.toEnrichedFunctor.obj x)
        (w : DGHom k 0 S (restrictModule g (B'.toEnrichedFunctor.obj x))) (_ : HEq w (u x)),
        dgDifferential k 0 w = 0 ∧ IsExtension g w := by
      rintro _ rfl w hw
      obtain rfl := eq_of_heq hw
      exact ⟨closed x, bijective x⟩
    obtain ⟨h₁, h₂⟩ := transfer _ (slice_uncurry B x) v e
    exact ⟨v, h₁, h₂, hv⟩
  choose v h₁ h₂ h₃ using key
  let U : ExtensionFamily g (uncurry B) B' :=
    { unitAt := v
      closed := h₁
      natural := by
        intro x x' p a
        refine ext_mapAt fun y i j e m => ?_
        have h := congrArg (fun z : DGHom k p (B.toEnrichedFunctor.obj x)
          (restrictModule g (B'.toEnrichedFunctor.obj x')) => mapAt z y e m) (natural a)
        rw [mapAt_dgComp _ _ _ _ _ e (add_zero j), mapAt_dgComp _ _ _ _ _ (add_zero i) e] at h ⊢
        rw [mapAt_sliceAction, act_uncurry_leftArrow, h₃, h₃]
        exact h
      isExtension := h₂ }
  exact ⟨U.unit, U.unit_closed, U.isExtension_sliceHom_unit⟩

end Internal

end MathlibExt.CategoryTheory.DGEnvelopingSlice
