/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryCoefficientTransport
public import MathlibExt.CategoryTheory.DGEnvelopingSlice.Comparison
import MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients
import MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomNativeLargeModuleEndomorphismIsomorphism
import MathlibExt.CategoryTheory.CofibrantDGModuleScalarExtension
import MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence
import MathlibExt.CategoryTheory.DGScalarExtensionUnit

/-!
# Universe lifts of DG modules and derived extension of scalars

Let `W` be a small DG category over a commutative ring `k`, and let `liftedDGCategory UL W` be its
lift to the next universe. `liftModule UL M` is the lift of a right DG module `M` over `W`: its
values are the lifts of the values of `M`, and lifted arrows act by the lifts of their actions.

`exists_isUniversal_of_liftModule` descends derived extensions of scalars: if a cofibrant lift of a
module `P'` is quasi-isomorphic to the extension of scalars of a cofibrant lift of `P` along the
lift of a DG functor `φ`, then `P'` represents the maps from `P` to restrictions along `φ` in the
homotopy categories of small modules. The statement is derived here.

In the `Internal` namespace, a `ModuleLift` identifies the values of a large module with those of a
small one, and homogeneous maps between such modules correspond.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.CategoryTheory.DGModuleConeShiftModels (moduleCycle)
open MathlibExt.CategoryTheory.DGEnvelopingSlice
open MathlibExt.CategoryTheory.DGEnvelopingSlice.Internal
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
open MathlibExt.AlgebraicGeometry.ProperOrdinaryCoefficientTransport
open CochainComplex.HomComplex
open WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted (homogeneousLift_dgComp)

namespace MathlibExt.AlgebraicGeometry.DGLargeModuleLift

universe u

variable {k : Type u} [CommRing k] (UL : CochainLiftModel k) {W W' : DGCat k}

namespace Internal

-- The object of the lifted category on an object.
@[nolint docBlame]
abbrev upObj (x : Wᵒᵖ) : (liftedDGCategory UL W)ᵒᵖ := op (ULift.up x.unop : liftedDGCategory UL W)

-- The object under an object of the lifted category.
@[nolint docBlame]
abbrev downObj (X : (liftedDGCategory UL W)ᵒᵖ) : Wᵒᵖ := op (X.unop : ULift.{u + 1} W).down

-- The lift of a homogeneous arrow.
@[nolint docBlame]
abbrev upHom {x y : Wᵒᵖ} {p : ℤ} (a : DGHom k p x y) :
    DGHom (LargeScalar k) p (upObj UL x) (upObj UL y) :=
  (ULift.up a : ULift.{u + 1} (DGHom k p x y))

-- The homogeneous arrow under a homogeneous arrow of the lifted category.
@[nolint docBlame]
abbrev downHom {X Y : (liftedDGCategory UL W)ᵒᵖ} {p : ℤ} (a : DGHom (LargeScalar k) p X Y) :
    DGHom k p (downObj UL X) (downObj UL Y) :=
  (a : ULift.{u + 1} (DGHom k p (downObj UL X) (downObj UL Y))).down

/-! ### Lifts of homogeneous maps of complexes -/

-- The lift of a homogeneous map of complexes, as a homogeneous map over the large scalars.
@[nolint docBlame]
def liftCochain {F G : Cochains k} {n : ℤ} (a : DGHom k n F G) :
    DGHom (LargeScalar k) n ((largeCochainLift k).obj F) ((largeCochainLift k).obj G) :=
  homogeneousLift k a

end Internal

open Internal

private theorem liftCochain_ext {F G : Cochains k} {n : ℤ}
    {b b' : DGHom (LargeScalar k) n ((largeCochainLift k).obj F) ((largeCochainLift k).obj G)}
    (h : ∀ (i j : ℤ) (h : i + n = j) (x : F.X i),
      ((b : Cochain _ _ n).v i j h).hom (ULift.up x) =
        ((b' : Cochain _ _ n).v i j h).hom (ULift.up x)) : b = b' :=
  Cochain.ext _ _ fun i j e => ModuleCat.hom_ext (LinearMap.ext fun x => h i j e x.down)

private theorem liftCochain_add {F G : Cochains k} {n : ℤ} (a b : DGHom k n F G) :
    liftCochain (a + b) = liftCochain a + liftCochain b := liftCochain_ext fun _ _ _ _ => rfl

private theorem liftCochain_smul {F G : Cochains k} {n : ℤ} (c : LargeScalar k)
    (a : DGHom k n F G) : liftCochain (c.down • a) = c • liftCochain a :=
  liftCochain_ext fun _ _ _ _ => rfl

private theorem liftCochain_id (F : Cochains k) :
    liftCochain (dgId k F) = dgId (LargeScalar k) ((largeCochainLift k).obj F) := by
  rw [dgId_linearHomComplex, dgId_linearHomComplex]
  refine liftCochain_ext fun i j h x => ?_
  obtain rfl : i = j := by omega
  rfl

private theorem liftCochain_d {F G : Cochains k} {n : ℤ} (a : DGHom k n F G) :
    liftCochain (dgDifferential k n a) = dgDifferential (LargeScalar k) n (liftCochain a) := by
  rw [dgDifferential_linearHomComplex, dgDifferential_linearHomComplex]
  exact (δ_map n (n + 1) (a : Cochain F G n) (coefficientLift k)).symm

private theorem upHom_comp {x y z : Wᵒᵖ} {p q n : ℤ} (a : DGHom k p x y) (b : DGHom k q y z)
    (h : p + q = n) : dgComp (LargeScalar k) (upHom UL a) (upHom UL b) h =
      upHom UL (dgComp k a b h) := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  rcases z with ⟨z⟩
  rw [dgComp_op k (C := W) (X := x) (Y := y) (Z := z) a b h]
  refine (dgComp_op (LargeScalar k) (C := liftedDGCategory UL W) (X := ULift.up x) (Y := ULift.up y)
    (Z := ULift.up z) (ULift.up a) (ULift.up b) h).trans ?_
  refine (congrArg ((p * q).negOnePow • ·)
    (GeometricEnvelopeCoefficients.lift_dgComp UL (x := z) (y := y) (z := x) b a
      (show q + p = n by omega))).trans ?_
  rcases Int.units_eq_one_or (p * q).negOnePow with e | e <;> rw [e] <;> rfl

private theorem upHom_id (x : Wᵒᵖ) : dgId (LargeScalar k) (upObj UL x) = upHom UL (dgId k x) := by
  rcases x with ⟨x⟩
  rw [dgId_op k (C := W) x]
  exact (dgId_op (LargeScalar k) (C := liftedDGCategory UL W) (ULift.up x)).trans
    (GeometricEnvelopeCoefficients.lift_dgId UL x)

/-! ### The lift of a module -/

namespace Internal

-- The value of the lift of a module.
@[nolint docBlame]
abbrev liftValue (M : RightModule k W) (X : (liftedDGCategory UL W)ᵒᵖ) :
    Cochains (LargeScalar k) :=
  (largeCochainLift k).obj (M.toEnrichedFunctor.obj (downObj UL X))

-- The action on the lift of a module.
@[nolint docBlame]
def liftAction (M : RightModule k W) (X Y : (liftedDGCategory UL W)ᵒᵖ) (n : ℤ) :
    DGHom (LargeScalar k) n X Y →ₗ[LargeScalar k]
      DGHom (LargeScalar k) n (liftValue UL M X) (liftValue UL M Y) where
  toFun a := liftCochain (M.toEnrichedFunctor.dgMap n (downHom UL a))
  map_add' a b := by
    exact (congrArg liftCochain (map_add _ (downHom UL a) (downHom UL b))).trans
      (liftCochain_add _ _)
  map_smul' c a := by
    exact (congrArg liftCochain (map_smul _ c.down (downHom UL a))).trans (liftCochain_smul c _)

end Internal

private theorem liftAction_apply (M : RightModule k W) {X Y : (liftedDGCategory UL W)ᵒᵖ} {n : ℤ}
    (a : DGHom (LargeScalar k) n X Y) : liftAction UL M X Y n a =
      liftCochain (M.toEnrichedFunctor.dgMap n (downHom UL a)) := rfl

/-- The lift of a right DG module `M` over a small DG category to the next universe. Its values are
the lifts of the values of `M`, and the lift of a homogeneous arrow acts by the lift of its action
on `M`. -/
def liftModule (M : RightModule k W) : RightModule (LargeScalar k) (liftedDGCategory UL W) :=
  ⟨EnrichedFunctor.ofDGMap (C := (liftedDGCategory UL W)ᵒᵖ) (liftValue UL M)
    (fun {X Y} n => liftAction UL M X Y n)
    (fun {X Y} n a => by
      rw [liftAction_apply, liftAction_apply, ← liftCochain_d,
        ← EnrichedFunctor.dgMap_dgDifferential]
      rfl)
    (fun X => by
      rw [liftAction_apply]
      refine (congrArg (fun a => liftCochain (M.toEnrichedFunctor.dgMap 0 (downHom UL a)))
        (upHom_id UL (downObj UL X))).trans ?_
      exact (congrArg liftCochain (EnrichedFunctor.dgMap_dgId M.toEnrichedFunctor
        (downObj UL X))).trans (liftCochain_id _))
    (fun {X Y Z p q n} a b h => by
      rw [liftAction_apply, liftAction_apply, liftAction_apply]
      refine Eq.trans ?_ (homogeneousLift_dgComp k _ _ _
        (M.toEnrichedFunctor.dgMap p (downHom UL a)) (M.toEnrichedFunctor.dgMap q (downHom UL b)) h)
      rw [← EnrichedFunctor.dgMap_dgComp]
      exact congrArg (fun a => liftCochain (M.toEnrichedFunctor.dgMap n (downHom UL a)))
        (upHom_comp UL (downHom UL a) (downHom UL b) h))⟩

private theorem liftModule_dgMap (M : RightModule k W) {x y : Wᵒᵖ} {n : ℤ} (a : DGHom k n x y) :
    (liftModule UL M).toEnrichedFunctor.dgMap n (upHom UL a) =
      liftCochain (M.toEnrichedFunctor.dgMap n a) := by
  unfold liftModule
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap] <;> first | assumption | rfl

namespace Internal

-- A large module with the values and actions of the lift of `M` is the lift of `M`.
theorem eq_liftModule (M : RightModule k W)
    (M' : RightModule (LargeScalar k) (liftedDGCategory UL W))
    (hv : ∀ x : Wᵒᵖ, M'.toEnrichedFunctor.obj (upObj UL x) =
      (largeCochainLift k).obj (M.toEnrichedFunctor.obj x))
    (ha : ∀ (x y : Wᵒᵖ) (n : ℤ) (a : DGHom k n x y),
      HEq (M'.toEnrichedFunctor.dgMap n (upHom UL a))
        (homogeneousLift k (M.toEnrichedFunctor.dgMap n a))) : M' = liftModule UL M := by
  obtain ⟨⟨o, m, h₁, h₂⟩⟩ := M'
  obtain rfl : o = liftValue UL M := funext fun X => hv (downObj UL X)
  refine DGFunctor.ext (EnrichedFunctor.ext (Cochains (LargeScalar k)) (fun _ => rfl)
    fun X Y => ?_)
  rw [eqToHom_refl, Category.comp_id]
  ext1 n
  refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  have e₁ := eq_of_heq (ha (downObj UL X) (downObj UL Y) n (downHom UL f))
  have e₂ := liftModule_dgMap UL M (downHom UL f)
  rw [EnrichedFunctor.dgMap_apply] at e₁ e₂
  exact e₁.trans e₂.symm

/-! ### Homogeneous maps between lifts -/

-- Identifications of the values of a large module with the values of a small one, compatible with
-- scalars, differentials and actions.
@[nolint docBlame]
structure ModuleLift (M : RightModule k W)
    (M' : RightModule (LargeScalar k) (liftedDGCategory UL W)) where
  /-- The identification of the values. -/
  equiv : ∀ (x : Wᵒᵖ) (i : ℤ), Fiber M x i ≃+ Fiber M' (upObj UL x) i
  -- The identification commutes with the action of scalars.
  equiv_smul : ∀ (x : Wᵒᵖ) (i : ℤ) (c : k) (m : Fiber M x i),
    equiv x i (c • m) = (ULift.up c : LargeScalar k) • equiv x i m
  -- The identification commutes with the differentials.
  equiv_d : ∀ (x : Wᵒᵖ) (i j : ℤ) (m : Fiber M x i),
    equiv x j ((M.toEnrichedFunctor.obj x).d i j m) =
      (M'.toEnrichedFunctor.obj (upObj UL x)).d i j (equiv x i m)
  -- The identification commutes with the actions of homogeneous arrows.
  equiv_act : ∀ {x y : Wᵒᵖ} {p i j : ℤ} (a : DGHom k p x y) (h : i + p = j) (m : Fiber M x i),
    equiv y j (act M a h m) = act M' (upHom UL a) h (equiv x i m)

/-- The values of the lift of a module are identified with the values of the module. -/
private def ModuleLift.liftModule (M : RightModule k W) :
    ModuleLift UL M (DGLargeModuleLift.liftModule UL M) where
  equiv x i := AddEquiv.ulift.symm
  equiv_smul x i c m := rfl
  equiv_d x i j m := rfl
  equiv_act {x y p i j} a h m := by
    have e := liftModule_dgMap UL M a
    unfold act
    rw [e]
    rfl

namespace ModuleLift

variable {UL} {M N P : RightModule k W}
  {M' N' P' : RightModule (LargeScalar k) (liftedDGCategory UL W)}
  (l : ModuleLift UL M M') (l' : ModuleLift UL N N') (l'' : ModuleLift UL P P')

private theorem symm_smul (x : Wᵒᵖ) (i : ℤ) (c : LargeScalar k) (m : Fiber M' (upObj UL x) i) :
    (l.equiv x i).symm (c • m) = c.down • (l.equiv x i).symm m := by
  apply (l.equiv x i).injective
  rw [l.equiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

private theorem equiv_units_smul (x : Wᵒᵖ) (i : ℤ) (c : ℤˣ) (m : Fiber M x i) :
    l.equiv x i (c • m) = c • l.equiv x i m := map_zsmul_unit (l.equiv x i) c m

/-- The components of the lift of a homogeneous map. -/
private def liftAt {n : ℤ} (a : DGHom k n M N) (X : (liftedDGCategory UL W)ᵒᵖ) (i j : ℤ)
    (h : i + n = j) : Fiber M' X i →ₗ[LargeScalar k] Fiber N' X j where
  toFun m := l'.equiv (downObj UL X) j
    (mapAt a (downObj UL X) h ((l.equiv (downObj UL X) i).symm m))
  map_add' m m' := by
    rw [map_add, map_add, map_add]
  map_smul' c m := by
    rw [l.symm_smul, map_smul, l'.equiv_smul]
    rfl

private theorem liftAt_equiv {n : ℤ} (a : DGHom k n M N) (x : Wᵒᵖ) {i j : ℤ} (h : i + n = j)
    (m : Fiber M x i) :
    l.liftAt l' a (upObj UL x) i j h (l.equiv x i m) = l'.equiv x j (mapAt a x h m) :=
  congrArg (fun z => l'.equiv x j (mapAt a x h z)) ((l.equiv x i).symm_apply_apply m)

private theorem liftAt_natural {n : ℤ} (a : DGHom k n M N) {X Y : (liftedDGCategory UL W)ᵒᵖ}
    {p : ℤ} (b : DGHom (LargeScalar k) p X Y) {i j i' j' : ℤ} (h : i + p = i') (e : i' + n = j')
    (f : i + n = j) (g : j + p = j') (m : Fiber M' X i) :
    l.liftAt l' a Y i' j' e (act M' b h m) =
      (p * n).negOnePow • act N' b g (l.liftAt l' a X i j f m) := by
  rcases X with ⟨⟨x⟩⟩
  rcases Y with ⟨⟨y⟩⟩
  obtain ⟨b, rfl⟩ : ∃ b₀ : DGHom k p (op x : Wᵒᵖ) (op y), upHom UL b₀ = b := ⟨downHom UL b, rfl⟩
  obtain ⟨m, rfl⟩ := (l.equiv (op x) i).surjective m
  refine (congrArg _ (l.equiv_act b h m).symm).trans ?_
  refine (l.liftAt_equiv l' a (op y) e _).trans ?_
  rw [mapAt_act a b h e f g m, l'.equiv_units_smul, l'.equiv_act]
  exact congrArg (fun z => (p * n).negOnePow • act N' (upHom UL b) g z)
    (l.liftAt_equiv l' a (op x) f m).symm

/-- The lift of a homogeneous map. -/
private def liftHom {n : ℤ} (a : DGHom k n M N) : DGHom (LargeScalar k) n M' N' :=
  ofMapAt (l.liftAt l' a) (l.liftAt_natural l' a)

private theorem mapAt_liftHom {n : ℤ} (a : DGHom k n M N) (x : Wᵒᵖ) {i j : ℤ} (h : i + n = j)
    (m : Fiber M x i) :
    mapAt (l.liftHom l' a) (upObj UL x) h (l.equiv x i m) = l'.equiv x j (mapAt a x h m) :=
  (mapAt_ofMapAt (l.liftAt l' a) (l.liftAt_natural l' a) (upObj UL x) h _).trans
    (l.liftAt_equiv l' a x h m)

private theorem hom_ext {n : ℤ} {b b' : DGHom (LargeScalar k) n M' N'}
    (h : ∀ (x : Wᵒᵖ) (i j : ℤ) (h : i + n = j) (m : Fiber M x i),
      mapAt b (upObj UL x) h (l.equiv x i m) = mapAt b' (upObj UL x) h (l.equiv x i m)) :
    b = b' := by
  refine ext_mapAt fun X i j e m => ?_
  rcases X with ⟨⟨x⟩⟩
  obtain ⟨m, rfl⟩ := (l.equiv (op x) i).surjective m
  exact h (op x) i j e m

private theorem liftHom_injective {n : ℤ} : Function.Injective (l.liftHom l' (n := n)) := by
  intro a a' h
  refine ext_mapAt fun x i j e m => (l'.equiv x j).injective ?_
  rw [← l.mapAt_liftHom l' a x e m, ← l.mapAt_liftHom l' a' x e m, h]

/-- The components of the descent of a homogeneous map. -/
private def descAt {n : ℤ} (b : DGHom (LargeScalar k) n M' N') (x : Wᵒᵖ) (i j : ℤ)
    (h : i + n = j) : Fiber M x i →ₗ[k] Fiber N x j where
  toFun m := (l'.equiv x j).symm (mapAt b (upObj UL x) h (l.equiv x i m))
  map_add' m m' := by rw [map_add, map_add, map_add]
  map_smul' c m := by
    rw [l.equiv_smul, map_smul, l'.symm_smul]
    rfl

private theorem descAt_natural {n : ℤ} (b : DGHom (LargeScalar k) n M' N') {x y : Wᵒᵖ} {p : ℤ}
    (a : DGHom k p x y) {i j i' j' : ℤ} (h : i + p = i') (e : i' + n = j')
    (f : i + n = j) (g : j + p = j') (m : Fiber M x i) :
    l.descAt l' b y i' j' e (act M a h m) =
      (p * n).negOnePow • act N a g (l.descAt l' b x i j f m) := by
  apply (l'.equiv y j').injective
  rw [l'.equiv_units_smul, l'.equiv_act]
  refine ((l'.equiv y j').apply_symm_apply _).trans ?_
  rw [l.equiv_act, mapAt_act b (upHom UL a) h e f g]
  exact congrArg (fun z => (p * n).negOnePow • act N' (upHom UL a) g z)
    ((l'.equiv x j).apply_symm_apply _).symm

private theorem liftHom_surjective {n : ℤ} : Function.Surjective (l.liftHom l' (n := n)) := by
  intro b
  refine ⟨ofMapAt (l.descAt l' b) (l.descAt_natural l' b), l.hom_ext fun x i j h m => ?_⟩
  rw [l.mapAt_liftHom, mapAt_ofMapAt (l.descAt l' b) (l.descAt_natural l' b)]
  exact (l'.equiv x j).apply_symm_apply _

private theorem liftHom_sub {n : ℤ} (a a' : DGHom k n M N) :
    l.liftHom l' (a - a') = l.liftHom l' a - l.liftHom l' a' :=
  l.hom_ext fun x i j h m => by
    rw [mapAt_sub, l.mapAt_liftHom, l.mapAt_liftHom, l.mapAt_liftHom, mapAt_sub, map_sub]

private theorem liftHom_zero {n : ℤ} : l.liftHom l' (0 : DGHom k n M N) = 0 :=
  l.hom_ext fun x i j h m => by
    rw [mapAt_zero, l.mapAt_liftHom, mapAt_zero, map_zero]

private theorem liftHom_d {n : ℤ} (a : DGHom k n M N) :
    l.liftHom l' (dgDifferential k n a) = dgDifferential (LargeScalar k) n (l.liftHom l' a) :=
  l.hom_ext fun x i j h m => by
    rw [l.mapAt_liftHom, mapAt_dgDifferential _ _ h rfl (show i + 1 + n = j by omega),
      mapAt_dgDifferential _ _ h rfl (show i + 1 + n = j by omega), l.mapAt_liftHom, ← l.equiv_d,
      l.mapAt_liftHom, map_add, l'.equiv_units_smul, l'.equiv_d]

private theorem liftHom_comp {p q r : ℤ} (a : DGHom k p M N) (b : DGHom k q N P)
    (h : p + q = r) : l.liftHom l'' (dgComp k a b h) =
      dgComp (LargeScalar k) (l.liftHom l' a) (l'.liftHom l'' b) h :=
  l.hom_ext fun x i j e m => by
    rw [l.mapAt_liftHom, mapAt_dgComp _ _ h _ e rfl (show i + p + q = j by omega),
      mapAt_dgComp _ _ h _ e rfl (show i + p + q = j by omega), l.mapAt_liftHom, l'.mapAt_liftHom,
      l''.equiv_units_smul]

private theorem liftHom_closed_iff {n : ℤ} (a : DGHom k n M N) :
    dgDifferential (LargeScalar k) n (l.liftHom l' a) = 0 ↔ dgDifferential k n a = 0 := by
  rw [← l.liftHom_d, ← l.liftHom_zero l']
  exact (l.liftHom_injective l').eq_iff

private theorem closedClass_liftHom_eq_iff {a b : DGHom k 0 M N} (ha : dgDifferential k 0 a = 0)
    (hb : dgDifferential k 0 b = 0) :
    closedClass (l.liftHom l' a) ((l.liftHom_closed_iff l' a).2 ha) =
      closedClass (l.liftHom l' b) ((l.liftHom_closed_iff l' b).2 hb) ↔
        closedClass a ha = closedClass b hb := by
  rw [closedClass_eq_iff, closedClass_eq_iff]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨t, rfl⟩ := l.liftHom_surjective l' t
    exact ⟨t, l.liftHom_injective l' (by rw [l.liftHom_d, ht, l.liftHom_sub])⟩
  · rintro ⟨t, ht⟩
    exact ⟨l.liftHom l' t, by rw [← l.liftHom_d, ht, l.liftHom_sub]⟩

end ModuleLift

end Internal

/-! ### Restriction of lifts -/

section Restriction

variable {UL} (φ : W ⟶ W') {N N₁ : RightModule k W'}
  {N' N₁' : RightModule (LargeScalar k) (liftedDGCategory UL W')}

private theorem liftSmallDGMap_dgMap {x y : W} {p : ℤ} (a : DGHom k p x y) :
    EnrichedFunctor.dgMap (liftSmallDGMap UL φ) p (X := (ULift.up x : liftedDGCategory UL W))
      (Y := (ULift.up y : liftedDGCategory UL W)) (ULift.up a : ULift.{u + 1} (DGHom k p x y)) =
        (ULift.up (EnrichedFunctor.dgMap φ p a) :
          ULift.{u + 1} (DGHom k p (φ.obj x) (φ.obj y))) := by
  rw [EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply]
  rfl

namespace Internal

/-- The restriction of a lift along the lift of a DG functor. -/
private def ModuleLift.restrict (l : ModuleLift UL N N') :
    ModuleLift UL (restrictModule φ N) (restrictModule (liftSmallDGMap UL φ) N') where
  equiv x i := l.equiv (op (φ.obj x.unop)) i
  equiv_smul x i c m := l.equiv_smul (op (φ.obj x.unop)) i c m
  equiv_d x i j m := l.equiv_d (op (φ.obj x.unop)) i j m
  equiv_act {x y p i j} a h m := by
    refine (congrArg _
      (CategoryTheory.DGScalarExtensionUnit.act_restrictModule φ N a h m)).trans ?_
    refine (l.equiv_act _ h m).trans ?_
    refine Eq.trans ?_ (CategoryTheory.DGScalarExtensionUnit.act_restrictModule
      (liftSmallDGMap UL φ) N' (upHom UL a) h _).symm
    exact congrArg (fun z => act N' z h (l.equiv (op (φ.obj x.unop)) i m))
      (liftSmallDGMap_dgMap φ (a : DGHom k p y.unop x.unop)).symm

end Internal

private theorem liftHom_restrictHom (l : ModuleLift UL N N') (l₁ : ModuleLift UL N₁ N₁') {n : ℤ}
    (a : DGHom k n N N₁) : (l.restrict φ).liftHom (l₁.restrict φ) (restrictHom φ a) =
      restrictHom (liftSmallDGMap UL φ) (l.liftHom l₁ a) :=
  (l.restrict φ).hom_ext fun x i j h m => by
    rw [ModuleLift.mapAt_liftHom, mapAt_restrictHom, mapAt_restrictHom]
    exact (l.mapAt_liftHom l₁ a (op (φ.obj x.unop)) h m).symm

end Restriction

/-! ### Descent of derived extensions of scalars -/

section Descent

variable {UL} (φ : W ⟶ W') {P : RightModule k W} {P' : RightModule k W'}

/-- A closed map is universal on homotopy categories of small modules if its lift is universal on
homotopy categories of large modules. -/
private theorem isUniversal_of_liftHom {PL : RightModule (LargeScalar k) (liftedDGCategory UL W)}
    {PL' : RightModule (LargeScalar k) (liftedDGCategory UL W')} (l : ModuleLift UL P PL)
    (l' : ModuleLift UL P' PL') (c : DGHom k 0 P (restrictModule φ P'))
    (hc : dgDifferential k 0 c = 0)
    (h : Nonempty (StructuredArrow.mk (T := homotopyRestriction (liftSmallDGMap UL φ))
      (Y := DGHomotopyCategory.of (LargeScalar k) PL')
      (closedClass (l.liftHom (l'.restrict φ) c)
        ((l.liftHom_closed_iff _ c).2 hc))).IsUniversal) :
    Nonempty (StructuredArrow.mk (T := homotopyRestriction φ)
      (Y := DGHomotopyCategory.of k P') (closedClass c hc)).IsUniversal := by
  rw [nonempty_isUniversal_iff] at h ⊢
  rintro ⟨Z⟩
  let z := ModuleLift.liftModule UL Z
  have key (a : DGHom k 0 P' Z) (ha : dgDifferential k 0 a = 0) :
      closedClass (l.liftHom (l'.restrict φ) c) ((l.liftHom_closed_iff _ c).2 hc) ≫
        (homotopyRestriction (liftSmallDGMap UL φ)).map
          (closedClass (l'.liftHom z a) ((l'.liftHom_closed_iff z a).2 ha)) =
      closedClass (l.liftHom (z.restrict φ) (dgComp k c (restrictHom φ a) (add_zero 0)))
        ((l.liftHom_closed_iff _ _).2 (dgComp_closed hc (restrictHom_closed φ ha))) := by
    refine (closedClass_comp_homotopyRestriction _ _ _ _ _).trans ?_
    congr 1
    rw [l.liftHom_comp (l'.restrict φ), liftHom_restrictHom]
  constructor
  · intro s s' e
    obtain ⟨a, ha, rfl⟩ := exists_closedClass s
    obtain ⟨b, hb, rfl⟩ := exists_closedClass s'
    refine (l'.closedClass_liftHom_eq_iff z ha hb).1
      ((h (DGHomotopyCategory.of (LargeScalar k) (liftModule UL Z))).1
        ((key a ha).trans (Eq.trans ?_ (key b hb).symm)))
    exact (l.closedClass_liftHom_eq_iff (z.restrict φ) _ _).2
      ((closedClass_comp_homotopyRestriction φ c hc a ha).symm.trans
        (e.trans (closedClass_comp_homotopyRestriction φ c hc b hb)))
  · intro s
    obtain ⟨a, ha, rfl⟩ := exists_closedClass (N := restrictModule φ Z) s
    obtain ⟨t, ht⟩ := (h (DGHomotopyCategory.of (LargeScalar k) (liftModule UL Z))).2
      (closedClass (l.liftHom (z.restrict φ) a) ((l.liftHom_closed_iff _ a).2 ha))
    obtain ⟨b, hb, rfl⟩ := exists_closedClass t
    obtain ⟨b, rfl⟩ := l'.liftHom_surjective z b
    have hb' := (l'.liftHom_closed_iff z b).1 hb
    refine ⟨closedClass b hb', (closedClass_comp_homotopyRestriction φ c hc b hb').trans ?_⟩
    exact (l.closedClass_liftHom_eq_iff (z.restrict φ) _ _).1 ((key b hb').symm.trans ht)

/-- **Descent of derived extensions of scalars along a universe lift.** Let `φ : W ⟶ W'` be a DG
functor between small DG categories, and let `P` and `P'` be right DG modules over `W` and `W'` with
cofibrant lifts `PL` and `PL'`. Suppose that the extension of scalars of `PL` along the lift of `φ`
has a quasi-isomorphism to `PL'`. Then there is a closed homogeneous map `P ⟶ φ^* P'` of degree zero
whose homotopy class is a universal arrow to the restriction functor along `φ` on homotopy
categories of right DG modules. -/
theorem exists_isUniversal_of_liftModule (R : RestrictionModel (liftSmallDGMap UL φ))
    (E : ExtensionModel (liftSmallDGMap UL φ) R)
    (PL : DGDerivedModules (LargeScalar k) (liftedDGCategory UL W))
    (PL' : DGDerivedModules (LargeScalar k) (liftedDGCategory UL W'))
    (hP : PL.obj = liftModule UL P) (hP' : PL'.obj = liftModule UL P')
    (c : (E.functor.obj PL).obj ⟶ PL'.obj) (hc : ∀ x, QuasiIso (moduleComponent c x)) :
    ∃ (d : DGHom k 0 P (restrictModule φ P')) (hd : dgDifferential k 0 d = 0),
      Nonempty (StructuredArrow.mk (T := homotopyRestriction φ)
        (Y := DGHomotopyCategory.of k P') (closedClass d hd)).IsUniversal := by
  obtain rfl := DGScalarExtension.unique_res R
  let l : ModuleLift UL P PL.obj := hP ▸ ModuleLift.liftModule UL P
  let l' : ModuleLift UL P' PL'.obj := hP' ▸ ModuleLift.liftModule UL P'
  have hu := isUniversal_of_isExtension (isExtension_unit E PL) (E.unit_closed PL)
  have hi : IsIso (closedClass (moduleCycle c) (dgDifferential_moduleCycle c)) :=
    CategoryTheory.DGModuleHomotopyEquivalence.isIso_homOf_homEquivDGCycles
      (E.functor.obj PL).property PL'.property c hc
  have h := isUniversal_comp_iso hu (closedClass _ (dgDifferential_moduleCycle c))
  obtain ⟨d, hd⟩ := l.liftHom_surjective (l'.restrict φ) (dgComp (LargeScalar k)
    (Y := restrictModule (liftSmallDGMap UL φ) (E.functor.obj PL).obj) (E.unit PL)
    (restrictHom (liftSmallDGMap UL φ) (moduleCycle c)) (add_zero 0))
  have hd' : dgDifferential k 0 d = 0 := (l.liftHom_closed_iff _ d).1 ((congrArg _ hd).trans
    (dgComp_closed (E.unit_closed PL) (restrictHom_closed _ (dgDifferential_moduleCycle c))))
  refine ⟨d, hd', isUniversal_of_liftHom φ l l' d hd' ?_⟩
  refine Eq.mp (congrArg (fun t => Nonempty (StructuredArrow.mk t).IsUniversal) ?_) h
  refine (closedClass_comp_homotopyRestriction _ _ (E.unit_closed PL) _
    (dgDifferential_moduleCycle c)).trans ?_
  congr 1
  exact hd.symm

end Descent

end MathlibExt.AlgebraicGeometry.DGLargeModuleLift
