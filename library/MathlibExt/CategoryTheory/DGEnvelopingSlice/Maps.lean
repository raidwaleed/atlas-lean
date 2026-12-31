/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGEnvelopingSlice.Basic
import MathlibExt.CategoryTheory.DGScalarExtensionUnit

/-!
# Homogeneous maps on slices of modules over an enveloping DG category

`restrictHom f a` is the restriction of a homogeneous map `a` of right DG modules along a DG functor
`f`. For a DG functor `g : D ⟶ D'` and an object `x` of `C`, `sliceHom g x a` is the slice at `x` of
a homogeneous map `a` from a module over `C^op ⊗ D` to the restriction along `1 ⊗ g` of a module
over `C^op ⊗ D'`.

The `Internal` namespace holds the formulas for the components of these maps, and the homogeneous
map given by a natural family of maps between slices.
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
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGEnvelopingSlice

open Internal

universe u

variable {k : Type u} [CommRing k] {A B C D D' : DGCat k}

/-- The restriction `f^* a : f^* M ⟶ f^* N` of a homogeneous map `a : M ⟶ N` of right DG modules
along a DG functor `f`. -/
abbrev restrictHom (f : A ⟶ B) {M N : RightModule k B} {n : ℤ} (a : DGHom k n M N) :
    DGHom k n (restrictModule f M) (restrictModule f N) :=
  (enriched_dg_module_restriction k A B f).functor.dgMap n a

namespace Internal

/-! ### Restriction of homogeneous maps -/

section Restriction

variable (f : A ⟶ B) {M N P : RightModule k B} {n : ℤ}

-- The components of the restriction of a homogeneous map.
theorem mapAt_restrictHom (a : DGHom k n M N) (x : Aᵒᵖ) {i j : ℤ} (h : i + n = j)
    (m : Fiber (restrictModule f M) x i) :
    mapAt (restrictHom f a) x h m = mapAt a (op (f.obj x.unop)) h m :=
  congrArg (fun z : Cochain ((restrictModule f M).toEnrichedFunctor.obj x)
    ((restrictModule f N).toEnrichedFunctor.obj x) n => (z.v i j h).hom m)
      (eq_of_heq ((enriched_dg_module_restriction k A B f).component_eq M N n a x))

-- Restriction commutes with the differential.
theorem restrictHom_d (a : DGHom k n M N) :
    restrictHom f (dgDifferential k n a) = dgDifferential k n (restrictHom f a) :=
  EnrichedFunctor.dgMap_dgDifferential _ a

-- Restriction commutes with composition.
theorem restrictHom_comp {p q r : ℤ} (a : DGHom k p M N) (b : DGHom k q N P) (h : p + q = r) :
    restrictHom f (dgComp k a b h) = dgComp k (restrictHom f a) (restrictHom f b) h :=
  EnrichedFunctor.dgMap_dgComp _ a b h

-- Restriction preserves zero.
theorem restrictHom_zero : restrictHom f (0 : DGHom k n M N) = 0 :=
  map_zero ((enriched_dg_module_restriction k A B f).functor.dgMap n)

-- Restriction preserves differences.
theorem restrictHom_sub (a b : DGHom k n M N) :
    restrictHom f (a - b) = restrictHom f a - restrictHom f b :=
  map_sub ((enriched_dg_module_restriction k A B f).functor.dgMap n) a b

-- Restriction preserves signs.
theorem restrictHom_units_smul (c : ℤˣ) (a : DGHom k n M N) :
    restrictHom f (c • a) = c • restrictHom f a :=
  map_zsmul_unit ((enriched_dg_module_restriction k A B f).functor.dgMap n) c a

-- Restriction preserves closed maps: a case of `EnrichedFunctor.dgDifferential_dgMap_eq_zero`.
theorem restrictHom_closed {a : DGHom k n M N} (ha : dgDifferential k n a = 0) :
    dgDifferential k n (restrictHom f a) = 0 :=
  (enriched_dg_module_restriction k A B f).functor.dgDifferential_dgMap_eq_zero ha

-- Homogeneous maps with equal sources, equal targets and equal components are equal up to these
-- identifications.
theorem heq_of_mapAt {M M' N N' : RightModule k A} (e : M = M') (e' : N = N') {n : ℤ}
    (a : DGHom k n M N) (b : DGHom k n M' N')
    (h : ∀ (X : Aᵒᵖ) (i j : ℤ) (hij : i + n = j) (m : Fiber M X i) (m' : Fiber M' X i),
      HEq m m' → HEq (mapAt a X hij m) (mapAt b X hij m')) : HEq a b := by
  subst e e'
  exact heq_of_eq (ext_mapAt fun X i j hij m => eq_of_heq (h X i j hij m m HEq.rfl))

end Restriction

/-! ### Slices of the module of a bimodule -/

section Uncurry

variable (B : Bimodule k C D)

-- The slices of the module of a bimodule are the values of the bimodule.
theorem slice_uncurry (x : C) : slice (uncurry B) x = B.toEnrichedFunctor.obj x := by
  refine DGFunctor.ext (EnrichedFunctor.ext (Cochains k) (fun _ => rfl) fun y y' => ?_)
  rw [eqToHom_refl, Category.comp_id]
  ext1 q
  refine ModuleCat.hom_ext (LinearMap.ext fun (b : DGHom k q y y') => ?_)
  refine Cochain.ext _ _ fun i j h => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  have e := (act_slice (uncurry B) x b h m).trans (act_uncurry_rightArrow B x b h m)
  unfold act at e
  rw [EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply] at e
  exact e

variable {B} {N : RightModule k (enveloping C D)} {n : ℤ}

private theorem homOfSlices_left (f : ∀ x, DGHom k n (B.toEnrichedFunctor.obj x) (slice N x))
    (hf : ∀ {x x' : C} {p r : ℤ} (a : DGHom k p x x') (h₁ : p + n = r) (h₂ : n + p = r),
      dgComp k (B.toEnrichedFunctor.dgMap p a) (f x') h₁ =
        (p * n).negOnePow • dgComp k (f x) (sliceAction N a) h₂)
    {x x' : C} {p : ℤ} (a : DGHom k p x x') (y : Dᵒᵖ) {i j i' j' : ℤ} (h : i + p = i')
    (e : i' + n = j') (f' : i + n = j) (g : j + p = j')
    (m : Fiber (uncurry B) (moduleIndex C D x y) i) :
    mapAt (f x') y e (act (uncurry B) (leftArrow a y) h m) =
      (p * n).negOnePow • act N (leftArrow a y) g (mapAt (f x) y f' m) := by
  rw [act_uncurry_leftArrow]
  have e₁ := congrArg (fun z => mapAt z y (show i + (p + n) = j' by omega) m)
    (hf a rfl (add_comm n p))
  have e₂ : mapAt ((p * n).negOnePow • dgComp k (f x) (sliceAction N a) (add_comm n p)) y
      (show i + (p + n) = j' by omega) m = (p * n).negOnePow •
        mapAt (dgComp k (f x) (sliceAction N a) (add_comm n p)) y (by omega) m := by
    unfold mapAt; rw [map_zsmul_unit]; rfl
  have e₃ := e₁.trans e₂
  rw [mapAt_dgComp _ _ _ _ _ h e, mapAt_dgComp _ _ _ _ _ f' g, mapAt_sliceAction,
    mul_comm n p] at e₃
  exact smul_left_cancel _ e₃

private theorem homOfSlices_right (f : ∀ x, DGHom k n (B.toEnrichedFunctor.obj x) (slice N x))
    (x : C) {y y' : Dᵒᵖ} {q : ℤ} (b : DGHom k q y y') {i j i' j' : ℤ} (h : i + q = i')
    (e : i' + n = j') (f' : i + n = j) (g : j + q = j')
    (m : Fiber (uncurry B) (moduleIndex C D x y) i) :
    mapAt (f x) y' e (act (uncurry B) (rightArrow x b) h m) =
      (q * n).negOnePow • act N (rightArrow x b) g (mapAt (f x) y f' m) := by
  rw [act_uncurry_rightArrow, mapAt_act (f x) b h e f' g, act_slice]

-- The homogeneous map out of the module of a bimodule given by a natural family of maps to the
-- slices of a module.
@[nolint docBlame]
def homOfSlices (f : ∀ x, DGHom k n (B.toEnrichedFunctor.obj x) (slice N x))
    (hf : ∀ {x x' : C} {p r : ℤ} (a : DGHom k p x x') (h₁ : p + n = r) (h₂ : n + p = r),
      dgComp k (B.toEnrichedFunctor.dgMap p a) (f x') h₁ =
        (p * n).negOnePow • dgComp k (f x) (sliceAction N a) h₂) :
    DGHom k n (uncurry B) N :=
  homOfGenerators (fun X _ _ h => mapAt (f X.unop.1.unop) (op X.unop.2) h)
    (by exact homOfSlices_left f hf) (by exact homOfSlices_right f)

-- The components of `homOfSlices`.
theorem mapAt_homOfSlices (f : ∀ x, DGHom k n (B.toEnrichedFunctor.obj x) (slice N x))
    (hf : ∀ {x x' : C} {p r : ℤ} (a : DGHom k p x x') (h₁ : p + n = r) (h₂ : n + p = r),
      dgComp k (B.toEnrichedFunctor.dgMap p a) (f x') h₁ =
        (p * n).negOnePow • dgComp k (f x) (sliceAction N a) h₂)
    (x : C) (y : Dᵒᵖ) {i j : ℤ} (h : i + n = j)
    (m : Fiber (uncurry B) (moduleIndex C D x y) i) :
    mapAt (homOfSlices f hf) (moduleIndex C D x y) h m = mapAt (f x) y h m :=
  mapAt_homOfGenerators (fun X _ _ h => mapAt (f X.unop.1.unop) (op X.unop.2) h)
    (homOfSlices_left f hf) (homOfSlices_right f) (moduleIndex C D x y) h m

-- A family of closed maps gives a closed map.
theorem homOfSlices_closed (f : ∀ x, DGHom k n (B.toEnrichedFunctor.obj x) (slice N x))
    (hf : ∀ {x x' : C} {p r : ℤ} (a : DGHom k p x x') (h₁ : p + n = r) (h₂ : n + p = r),
      dgComp k (B.toEnrichedFunctor.dgMap p a) (f x') h₁ =
        (p * n).negOnePow • dgComp k (f x) (sliceAction N a) h₂)
    (hd : ∀ x, dgDifferential k n (f x) = 0) : dgDifferential k n (homOfSlices f hf) = 0 := by
  refine ext_mapAt fun X i j h m => ?_
  rcases X with ⟨⟨⟨x⟩, y⟩⟩
  have e := congrArg (fun z => mapAt z (op y) h m) (hd x)
  rw [mapAt_dgDifferential _ _ h rfl (show i + 1 + n = j by omega)] at e
  rw [mapAt_dgDifferential _ _ h rfl (show i + 1 + n = j by omega)]
  have e₁ := mapAt_homOfSlices f hf x (op y) rfl m
  have e₂ := mapAt_homOfSlices f hf x (op y) (show i + 1 + n = j by omega)
    (((uncurry B).toEnrichedFunctor.obj (moduleIndex C D x (op y))).d i (i + 1) m)
  exact (congrArg₂ (fun a b => (N.toEnrichedFunctor.obj (moduleIndex C D x (op y))).d (i + n) j a +
    (n + 1).negOnePow • b) e₁ e₂).trans (e.trans ((mapAt_zero (op y) h m).trans
      (mapAt_zero (moduleIndex C D x (op y)) h m).symm))

end Uncurry

/-! ### Slices of maps along a change of the second variable -/

private theorem act_restrict_slice (g : D ⟶ D') (x : C) {N : RightModule k (enveloping C D')}
    {y y' : Dᵒᵖ} {q i j : ℤ} (b : DGHom k q y y') (h : i + q = j)
    (m : Fiber (restrictModule g (slice N x)) y i) :
    act (restrictModule g (slice N x)) b h m =
      act (restrictModule (mapRight g C) N) (rightArrow x b) h m :=
  (DGScalarExtensionUnit.act_restrictModule g (slice N x) b h m).trans
    ((act_slice N x (opMap g b) h m).trans (act_restrict_rightArrow g N x b h m).symm)

private theorem sliceHom_natural (g : D ⟶ D') (x : C) {M : RightModule k (enveloping C D)}
    {N : RightModule k (enveloping C D')} {n : ℤ}
    (a : DGHom k n M (restrictModule (mapRight g C) N)) {y y' : Dᵒᵖ} {q : ℤ}
    (b : DGHom k q y y') {i j i' j' : ℤ} (h : i + q = i') (e : i' + n = j') (f : i + n = j)
    (r : j + q = j') (m : Fiber (slice M x) y i) :
    mapAt a (moduleIndex C D x y') e (act (slice M x) b h m) = (q * n).negOnePow •
      act (restrictModule g (slice N x)) b r (mapAt a (moduleIndex C D x y) f m) := by
  rw [act_slice, act_restrict_slice]
  exact mapAt_act a (rightArrow x b) h e f r m

end Internal

/-- The slice `M(x, -) ⟶ g^* N(x, -)` at `x` of a homogeneous map `M ⟶ (1 ⊗ g)^* N`, for a module
`M` over `C^op ⊗ D`, a module `N` over `C^op ⊗ D'` and a DG functor `g : D ⟶ D'`. -/
def sliceHom (g : D ⟶ D') (x : C) {M : RightModule k (enveloping C D)}
    {N : RightModule k (enveloping C D')} {n : ℤ}
    (a : DGHom k n M (restrictModule (mapRight g C) N)) :
    DGHom k n (slice M x) (restrictModule g (slice N x)) :=
  ofMapAt (fun y _ _ h => mapAt a (moduleIndex C D x y) h) (by exact sliceHom_natural g x a)

namespace Internal

section SliceHom

variable (g : D ⟶ D') (x : C) {M M' : RightModule k (enveloping C D)}
  {N N' : RightModule k (enveloping C D')} {n : ℤ}

-- The components of a slice of a homogeneous map.
theorem mapAt_sliceHom (a : DGHom k n M (restrictModule (mapRight g C) N)) (y : Dᵒᵖ) {i j : ℤ}
    (h : i + n = j) (m : Fiber (slice M x) y i) :
    mapAt (sliceHom g x a) y h m = mapAt a (moduleIndex C D x y) h m :=
  mapAt_ofMapAt _ (sliceHom_natural g x a) y h m

private theorem sliceHom_zero :
    sliceHom g x (0 : DGHom k n M (restrictModule (mapRight g C) N)) = 0 := by
  refine ext_mapAt fun y i j h m => ?_
  rw [mapAt_sliceHom]
  exact (mapAt_zero (M := M) (N := restrictModule (mapRight g C) N) (moduleIndex C D x y) h m).trans
    (mapAt_zero (M := slice M x) (N := restrictModule g (slice N x)) y h m).symm

private theorem sliceHom_d (a : DGHom k n M (restrictModule (mapRight g C) N)) :
    sliceHom g x (dgDifferential k n a) = dgDifferential k n (sliceHom g x a) := by
  refine ext_mapAt fun y i j h m => ?_
  rw [mapAt_sliceHom, mapAt_dgDifferential _ _ h rfl (show i + 1 + n = j by omega),
    mapAt_dgDifferential _ _ h rfl (show i + 1 + n = j by omega), mapAt_sliceHom,
    mapAt_sliceHom]
  rfl

-- The slices of a closed map are closed.
theorem sliceHom_closed {a : DGHom k n M (restrictModule (mapRight g C) N)}
    (ha : dgDifferential k n a = 0) : dgDifferential k n (sliceHom g x a) = 0 := by
  rw [← sliceHom_d, ha, sliceHom_zero]

-- Slices commute with composition by the restriction of a map between the targets.
theorem sliceHom_comp {p q r : ℤ} (a : DGHom k p M (restrictModule (mapRight g C) N))
    (b : DGHom k q N N') (h : p + q = r) :
    sliceHom g x (dgComp k a (restrictHom (mapRight g C) b) h) =
      dgComp k (sliceHom g x a) (restrictHom g (restrictHom (inclRight C D' x) b)) h := by
  refine ext_mapAt fun y i j e m => ?_
  rw [mapAt_sliceHom, mapAt_dgComp _ _ h _ e rfl (show i + p + q = j by omega),
    mapAt_dgComp _ _ h _ e rfl (show i + p + q = j by omega), mapAt_sliceHom, mapAt_restrictHom,
    mapAt_restrictHom, mapAt_restrictHom]
  rfl

-- Slices commute with composition by a map between the sources.
theorem sliceHom_comp_left {p q r : ℤ} (b : DGHom k p M' M)
    (a : DGHom k q M (restrictModule (mapRight g C) N)) (h : p + q = r) :
    sliceHom g x (dgComp k b a h) =
      dgComp k (restrictHom (inclRight C D x) b) (sliceHom g x a) h := by
  refine ext_mapAt fun y i j e m => ?_
  rw [mapAt_sliceHom, mapAt_dgComp _ _ h _ e rfl (show i + p + q = j by omega),
    mapAt_dgComp _ _ h _ e rfl (show i + p + q = j by omega), mapAt_sliceHom, mapAt_restrictHom]
  rfl

-- The slices of a homogeneous map commute with the action of the first variable.
theorem sliceAction_comp_sliceHom {x x' : C} (a : DGHom k n M (restrictModule (mapRight g C) N))
    {p r : ℤ} (b : DGHom k p x x') (h₁ : p + n = r) (h₂ : n + p = r) :
    dgComp k (sliceAction M b) (sliceHom g x' a) h₁ =
      (p * n).negOnePow • dgComp k (sliceHom g x a) (restrictHom g (sliceAction N b)) h₂ := by
  refine ext_mapAt fun y i j e m => ?_
  have e₁ := mapAt_act a (leftArrow b y) (i := i) (j := i + n) (i' := i + p) (j' := j) rfl
    (by omega) rfl (by omega) m
  rw [act_restrict_leftArrow] at e₁
  have e₂ : mapAt ((p * n).negOnePow •
      dgComp k (sliceHom g x a) (restrictHom g (sliceAction N b)) h₂) y e m =
        (p * n).negOnePow •
          mapAt (dgComp k (sliceHom g x a) (restrictHom g (sliceAction N b)) h₂) y e m := by
    unfold mapAt; rw [map_zsmul_unit]; rfl
  refine Eq.trans ?_ e₂.symm
  rw [mapAt_dgComp _ _ h₁ _ e rfl (show i + p + n = j by omega),
    mapAt_dgComp _ _ h₂ _ e rfl (show i + n + p = j by omega), mapAt_sliceHom, mapAt_sliceHom,
    mapAt_restrictHom, mapAt_sliceAction, mapAt_sliceAction, mul_comm n p]
  exact congrArg ((p * n).negOnePow • ·) e₁

end SliceHom

end Internal

end MathlibExt.CategoryTheory.DGEnvelopingSlice
