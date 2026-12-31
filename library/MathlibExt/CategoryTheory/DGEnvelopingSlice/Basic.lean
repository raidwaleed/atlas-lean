/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBimoduleEnvelopingModule
public import MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
public import MathlibExt.CategoryTheory.EnrichedDGModuleRestriction
import MathlibExt.CategoryTheory.DGScalarExtensionUnit

/-!
# Slices of modules over an enveloping DG category

Let `C` and `D` be DG categories over a commutative ring `k`, and let `M` be a right DG module over
the enveloping DG category `C^op ⊗ D`. For an object `x` of `C`, the slice `slice M x` is the right
DG module `M(x, -)` over `D`: it is the restriction of `M` along the DG functor `inclRight C D x`,
which sends `y` to `(x, y)`. A DG functor `g : D ⟶ D'` gives the DG functor `mapRight g C`, which is
`1 ⊗ g`, from `C^op ⊗ D` to `C^op ⊗ D'`.

The `Internal` namespace holds the arrows `a ⊗ 1` and `1 ⊗ b` of the enveloping category and the
passage between modules over it and DG bimodules.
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
open WantedExt.AlgebraicGeometry.DGBimoduleEnvelopingModelsWanted (comp_tensor tensor_induction
  dg_bimodule_enveloping_module)
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGEnvelopingSlice

universe u

variable {k : Type u} [CommRing k] {C D D' : DGCat k}

namespace Internal

/-! ### The two families of generating arrows -/

section Arrows

variable {x x' x'' : C} {y y' y'' : Dᵒᵖ} {p q p' q' r s t : ℤ}

private theorem tensorArrow_add_left (a a' : DGHom k p x x') (b : DGHom k q y y') (h : p + q = r) :
    tensorArrow (C := C) (D := D) (a + a') b h = tensorArrow a b h + tensorArrow a' b h := by
  unfold tensorArrow
  rw [TensorProduct.add_tmul, map_add]

private theorem tensorArrow_smul_left (c : k) (a : DGHom k p x x') (b : DGHom k q y y')
    (h : p + q = r) : tensorArrow (C := C) (D := D) (c • a) b h = c • tensorArrow a b h := by
  unfold tensorArrow
  rw [← TensorProduct.smul_tmul', map_smul]

private theorem dgDifferential_tensorArrow (a : DGHom k p x x') (b : DGHom k q y y')
    (h : p + q = r) : dgDifferential k r (tensorArrow (C := C) (D := D) a b h) =
      tensorArrow (dgDifferential k p a) b (show p + 1 + q = r + 1 by omega) +
        p.negOnePow • tensorArrow a (dgDifferential k q b) (show p + (q + 1) = r + 1 by omega) := by
  have e := dgDifferential_dgTensorHom k (C := Cᵒᵖ) (D := D) (X := (op x', y'.unop))
    (Y := (op x, y.unop)) a b h
  simp only [dgTensorHom_def] at e
  exact e

private theorem dgId_moduleIndex (x : C) (y : Dᵒᵖ) : dgId k (moduleIndex C D x y) =
    tensorArrow (C := C) (D := D) (dgId k x) (dgId k y) (add_zero 0) := by
  obtain ⟨y⟩ := y
  have e := dgId_tensor k (C := Cᵒᵖ) (D := D) (op x, y)
  dsimp only at e
  rw [dgTensorHom_def, dgId_op k x] at e
  change dgId k (op (op x, y)) = _
  rw [dgId_op k (op x, y), dgId_op k y]
  exact e

-- Composition of pure tensors with prescribed total degrees of the two factors.
private theorem tensorArrow_comp (a : DGHom k p x x') (b : DGHom k q y y') (a' : DGHom k p' x' x'')
    (b' : DGHom k q' y' y'') (h : p + q = r) (h' : p' + q' = s) (ht : r + s = t) {P Q : ℤ}
    (hP : p + p' = P) (hQ : q + q' = Q) :
    dgComp k (tensorArrow (C := C) (D := D) a b h) (tensorArrow a' b' h') ht =
      (q * p').negOnePow • tensorArrow (dgComp k a a' hP) (dgComp k b b' hQ) (by omega) := by
  obtain rfl : P = p' + p := by omega
  obtain rfl : Q = q' + q := by omega
  exact comp_tensor a b a' b' h h' ht

-- The arrow `a ⊗ 1` of the opposite enveloping category.
@[nolint docBlame]
abbrev leftArrow (a : DGHom k p x x') (y : Dᵒᵖ) :
    DGHom k p (moduleIndex C D x y) (moduleIndex C D x' y) :=
  tensorArrow a (dgId k y) (add_zero p)

-- The arrow `1 ⊗ b` of the opposite enveloping category.
@[nolint docBlame]
abbrev rightArrow (x : C) (b : DGHom k q y y') :
    DGHom k q (moduleIndex C D x y) (moduleIndex C D x y') :=
  tensorArrow (dgId k x) b (zero_add q)

private theorem leftArrow_comp_rightArrow (a : DGHom k p x x') (b : DGHom k q y y')
    (h : p + q = r) :
    dgComp k (leftArrow (D := D) a y) (rightArrow (D := D) x' b) h = tensorArrow a b h := by
  rw [tensorArrow_comp _ _ _ _ _ _ _ (add_zero p) (zero_add q), dgComp_dgId, dgId_dgComp, mul_zero,
    Int.negOnePow_zero, one_smul]

private theorem rightArrow_comp_leftArrow (a : DGHom k p x x') (b : DGHom k q y y')
    (h : q + p = r) : dgComp k (rightArrow (D := D) x b) (leftArrow (D := D) a y') h =
      (q * p).negOnePow • tensorArrow a b (by omega) := by
  rw [tensorArrow_comp _ _ _ _ _ _ _ (zero_add p) (add_zero q), dgComp_dgId, dgId_dgComp]

end Arrows

/-! ### Actions of the generating arrows -/

section Action

variable (M : RightModule k (enveloping C D)) {x x' : C} {y y' : Dᵒᵖ} {p q r i j l : ℤ}

private theorem act_tensorArrow (a : DGHom k p x x') (b : DGHom k q y y') (h : p + q = r)
    (h' : i + r = l) (e : i + p = j) (f : j + q = l) (m : Fiber M (moduleIndex C D x y) i) :
    act M (tensorArrow a b h) h' m =
      (p * q).negOnePow • act M (rightArrow x' b) f (act M (leftArrow a y) e m) := by
  rw [← leftArrow_comp_rightArrow]
  exact StablePart.act_comp _ _ h e f m

private theorem act_leftArrow_rightArrow (a : DGHom k p x x') (b : DGHom k q y y')
    (e : i + q = j) (f : j + p = l) {j' : ℤ} (e' : i + p = j') (f' : j' + q = l)
    (m : Fiber M (moduleIndex C D x y) i) :
    act M (leftArrow a y') f (act M (rightArrow x b) e m) =
      (p * q).negOnePow • act M (rightArrow x' b) f' (act M (leftArrow a y) e' m) := by
  have h := StablePart.act_comp (M := M) (rightArrow x b) (leftArrow a y') rfl e f m
  rw [rightArrow_comp_leftArrow a b rfl] at h
  have h' : act M ((q * p).negOnePow • tensorArrow a b (show p + q = q + p by omega))
      (show i + (q + p) = l by omega) m = (q * p).negOnePow •
        act M (tensorArrow a b (show p + q = q + p by omega))
          (show i + (q + p) = l by omega) m := by
    unfold act
    rw [map_zsmul_unit]
    rfl
  rw [h'] at h
  rw [← smul_left_cancel _ h]
  exact act_tensorArrow M a b _ _ e' f' m

end Action

-- A family of maps between two modules over an enveloping category commutes with the action of
-- every arrow if it commutes with the actions of `a ⊗ 1` and `1 ⊗ b`.
private theorem natural_of_generators {M N : RightModule k (enveloping C D)} {n : ℤ}
    (ψ : ∀ (X : (enveloping C D)ᵒᵖ) (i j : ℤ), i + n = j → (Fiber M X i →ₗ[k] Fiber N X j))
    (hl : ∀ {x x' : C} {p : ℤ} (a : DGHom k p x x') (y : Dᵒᵖ) {i j i' j' : ℤ} (h : i + p = i')
      (e : i' + n = j') (f : i + n = j) (g : j + p = j') (m : Fiber M (moduleIndex C D x y) i),
      ψ (moduleIndex C D x' y) i' j' e (act M (leftArrow a y) h m) =
        (p * n).negOnePow • act N (leftArrow a y) g (ψ (moduleIndex C D x y) i j f m))
    (hr : ∀ (x : C) {y y' : Dᵒᵖ} {q : ℤ} (b : DGHom k q y y') {i j i' j' : ℤ} (h : i + q = i')
      (e : i' + n = j') (f : i + n = j) (g : j + q = j') (m : Fiber M (moduleIndex C D x y) i),
      ψ (moduleIndex C D x y') i' j' e (act M (rightArrow x b) h m) =
        (q * n).negOnePow • act N (rightArrow x b) g (ψ (moduleIndex C D x y) i j f m))
    {X Y : (enveloping C D)ᵒᵖ} {p : ℤ} (a : DGHom k p X Y) {i j i' j' : ℤ} (h : i + p = i')
    (e : i' + n = j') (f : i + n = j) (g : j + p = j') (m : Fiber M X i) :
    ψ Y i' j' e (act M a h m) = (p * n).negOnePow • act N a g (ψ X i j f m) := by
  rcases X with ⟨⟨⟨x⟩, y⟩⟩
  rcases Y with ⟨⟨⟨x'⟩, y'⟩⟩
  induction a using tensor_induction (C := C) (D := D) x x' (op y) (op y') with
  | pure r s t a b =>
    obtain rfl : p = r + s := t.symm
    have h₁ := act_tensorArrow M a b rfl h rfl (show i + r + s = i' by omega) m
    have h₂ := act_tensorArrow N a b rfl g rfl (show j + r + s = j' by omega)
      (ψ (moduleIndex C D x (op y)) i j f m)
    refine (congrArg (ψ _ i' j' e) h₁).trans ?_
    refine Eq.trans ?_ (congrArg ((((r + s) * n).negOnePow) • ·) h₂).symm
    rw [map_zsmul_unit, hr x' b _ e (show i + r + n = j + r by omega) (by omega),
      hl a (op y) rfl _ f rfl, map_zsmul_unit]
    simp only [smul_smul, ← Int.negOnePow_add]
    congr 2
    ring
  | add a b ha hb =>
    rw [act_add, map_add, ha, hb, act_add, smul_add]

-- A homogeneous map between modules over an enveloping category from a family of maps commuting
-- with the actions of `a ⊗ 1` and `1 ⊗ b`.
@[nolint docBlame]
def homOfGenerators {M N : RightModule k (enveloping C D)} {n : ℤ}
    (ψ : ∀ (X : (enveloping C D)ᵒᵖ) (i j : ℤ), i + n = j → (Fiber M X i →ₗ[k] Fiber N X j))
    (hl : ∀ {x x' : C} {p : ℤ} (a : DGHom k p x x') (y : Dᵒᵖ) {i j i' j' : ℤ} (h : i + p = i')
      (e : i' + n = j') (f : i + n = j) (g : j + p = j') (m : Fiber M (moduleIndex C D x y) i),
      ψ (moduleIndex C D x' y) i' j' e (act M (leftArrow a y) h m) =
        (p * n).negOnePow • act N (leftArrow a y) g (ψ (moduleIndex C D x y) i j f m))
    (hr : ∀ (x : C) {y y' : Dᵒᵖ} {q : ℤ} (b : DGHom k q y y') {i j i' j' : ℤ} (h : i + q = i')
      (e : i' + n = j') (f : i + n = j) (g : j + q = j') (m : Fiber M (moduleIndex C D x y) i),
      ψ (moduleIndex C D x y') i' j' e (act M (rightArrow x b) h m) =
        (q * n).negOnePow • act N (rightArrow x b) g (ψ (moduleIndex C D x y) i j f m)) :
    DGHom k n M N :=
  ofMapAt ψ (by exact natural_of_generators ψ hl hr)

-- The components of `homOfGenerators`.
theorem mapAt_homOfGenerators {M N : RightModule k (enveloping C D)} {n : ℤ}
    (ψ : ∀ (X : (enveloping C D)ᵒᵖ) (i j : ℤ), i + n = j → (Fiber M X i →ₗ[k] Fiber N X j))
    (hl : ∀ {x x' : C} {p : ℤ} (a : DGHom k p x x') (y : Dᵒᵖ) {i j i' j' : ℤ} (h : i + p = i')
      (e : i' + n = j') (f : i + n = j) (g : j + p = j') (m : Fiber M (moduleIndex C D x y) i),
      ψ (moduleIndex C D x' y) i' j' e (act M (leftArrow a y) h m) =
        (p * n).negOnePow • act N (leftArrow a y) g (ψ (moduleIndex C D x y) i j f m))
    (hr : ∀ (x : C) {y y' : Dᵒᵖ} {q : ℤ} (b : DGHom k q y y') {i j i' j' : ℤ} (h : i + q = i')
      (e : i' + n = j') (f : i + n = j) (g : j + q = j') (m : Fiber M (moduleIndex C D x y) i),
      ψ (moduleIndex C D x y') i' j' e (act M (rightArrow x b) h m) =
        (q * n).negOnePow • act N (rightArrow x b) g (ψ (moduleIndex C D x y) i j f m))
    (X : (enveloping C D)ᵒᵖ) {i j : ℤ} (h : i + n = j) (m : Fiber M X i) :
    mapAt (homOfGenerators ψ hl hr) X h m = ψ X i j h m :=
  mapAt_ofMapAt ψ (natural_of_generators ψ hl hr) X h m

/-! ### The inclusion of a slice -/

-- The arrow `1 ⊗ b` between two objects `(x, y)` and `(x, y')`, linear in `b`.
@[nolint docBlame]
def inclRightMap (x : C) (y y' : D) (q : ℤ) :
    DGHom k q y y' →ₗ[k] DGHom k q ((op x, y) : Cᵒᵖ × D) ((op x, y') : Cᵒᵖ × D) where
  toFun b := dgTensorHom k (X := (op x, y)) (Y := (op x, y')) (dgId k (op x)) b (zero_add q)
  map_add' b b' :=
    dgTensorHom_add (X := (op x, y)) (Y := (op x, y')) (dgId k (op x)) b b' (zero_add q)
  map_smul' c b :=
    dgTensorHom_smul (X := (op x, y)) (Y := (op x, y')) c (dgId k (op x)) b (zero_add q)

private theorem inclRightMap_apply (x : C) (y y' : D) (q : ℤ) (b : DGHom k q y y') :
    inclRightMap x y y' q b =
      dgTensorHom k (X := (op x, y)) (Y := (op x, y')) (dgId k (op x)) b (zero_add q) := rfl

end Internal

open Internal

/-- The DG functor `y ↦ (x, y)` into the enveloping category. -/
def inclRight (C D : DGCat k) (x : C) : D ⟶ enveloping C D :=
  EnrichedFunctor.ofDGMap (C := D) (D := Cᵒᵖ × D) (fun y : D => ((op x, y) : Cᵒᵖ × D))
    (fun {y y'} q => inclRightMap x y y' q)
    (fun {y y'} q b => by
      rw [inclRightMap_apply, inclRightMap_apply, dgDifferential_dgTensorHom, dgDifferential_dgId,
        zero_dgTensorHom, zero_add, Int.negOnePow_zero, one_smul])
    (fun y => by
      exact (inclRightMap_apply x y y 0 (dgId k y)).trans
        (dgId_tensor k ((op x, y) : Cᵒᵖ × D)).symm)
    (fun {y y' y'' q q' n} b b' h => by
      subst h
      rw [inclRightMap_apply, inclRightMap_apply, inclRightMap_apply, dgComp_dgTensorHom, mul_zero,
        Int.negOnePow_zero, one_smul]
      exact congrArg (fun z => dgTensorHom k (X := (op x, y)) (Y := (op x, y'')) z
        (dgComp k b b' rfl) (zero_add _)) (dgId_dgComp k (dgId k (op x))).symm)

/-- The slice `M(x, -)` at `x` of a right DG module `M` over `C^op ⊗ D`, a right DG module over
`D`. -/
abbrev slice (M : RightModule k (enveloping C D)) (x : C) : RightModule k D :=
  restrictModule (inclRight C D x) M

/-- The DG functor `1 ⊗ g` between enveloping categories. -/
def mapRight (g : D ⟶ D') (C : DGCat k) : enveloping C D ⟶ enveloping C D' :=
  { obj := fun X : Cᵒᵖ × D => ((X.1, g.obj X.2) : Cᵒᵖ × D')
    map := fun X Y : Cᵒᵖ × D => 𝟙 (X.1 ⟶[Cochains k] Y.1) ⊗ₘ g.map X.2 Y.2
    map_id := fun X => by
      change eId (C := Cᵒᵖ × D) (Cochains k) X ≫ _ = eId (C := Cᵒᵖ × D') (Cochains k) _
      rw [eId_tensor_eq_assoc, eId_tensor_eq, tensorHom_comp_tensorHom, g.map_id,
        Category.comp_id]
    map_comp := fun X Y Z => by
      change eComp (C := Cᵒᵖ × D) (Cochains k) X Y Z ≫ _ =
        _ ≫ eComp (C := Cᵒᵖ × D') (Cochains k) _ _ _
      rw [eComp_tensor_eq_assoc, eComp_tensor_eq]
      erw [tensorμ_natural_assoc (𝟙 (X.1 ⟶[Cochains k] Y.1)) (g.map X.2 Y.2)
        (𝟙 (Y.1 ⟶[Cochains k] Z.1)) (g.map Y.2 Z.2)]
      simp only [tensorHom_comp_tensorHom, g.map_comp, id_tensorHom_id, Category.comp_id,
        Category.id_comp] }

namespace Internal

/-! ### The bimodule of slices -/

section Slice

private theorem inclRight_dgMap (x : C) {y y' : Dᵒᵖ} {q : ℤ} (b : DGHom k q y y') :
    (EnrichedFunctor.dgMap (inclRight C D x) q (b : DGHom k q y'.unop y.unop) :
      DGHom k q (moduleIndex C D x y) (moduleIndex C D x y')) = rightArrow x b := by
  have e : EnrichedFunctor.dgMap (inclRight C D x) q (b : DGHom k q y'.unop y.unop) =
      inclRightMap x y'.unop y.unop q b := EnrichedFunctor.dgMap_apply _ _
  rw [inclRightMap_apply, dgTensorHom_def, dgId_op k x] at e
  exact e

variable (M : RightModule k (enveloping C D))

-- The action on a slice is the action of the arrows `1 ⊗ b`.
theorem act_slice (x : C) {y y' : Dᵒᵖ} {q i j : ℤ} (b : DGHom k q y y') (h : i + q = j)
    (m : Fiber (slice M x) y i) : act (slice M x) b h m = act M (rightArrow x b) h m :=
  (DGScalarExtensionUnit.act_restrictModule (inclRight C D x) M b h m).trans
    (congrArg (fun z => act M z h m) (inclRight_dgMap x b))

private theorem act_leftArrow_slice {x x' : C} {p : ℤ} (a : DGHom k p x x') {y y' : Dᵒᵖ} {q : ℤ}
    (b : DGHom k q y y') {i j i' j' : ℤ} (h : i + q = i') (e : i' + p = j') (f : i + p = j)
    (g : j + q = j') (m : Fiber (slice M x) y i) :
    act M (leftArrow a y') e (act (slice M x) b h m) =
      (q * p).negOnePow • act (slice M x') b g (act M (leftArrow a y) f m) := by
  rw [act_slice, act_slice, mul_comm q p]
  exact act_leftArrow_rightArrow M a b h e f g m

-- The action of `a : x ⟶ x'` as a homogeneous map `M(x, -) ⟶ M(x', -)`.
@[nolint docBlame]
def sliceAction {x x' : C} {p : ℤ} (a : DGHom k p x x') : DGHom k p (slice M x) (slice M x') :=
  ofMapAt (fun y _ _ h => act M (leftArrow a y) h) (by exact act_leftArrow_slice M a)

-- The components of `sliceAction`.
theorem mapAt_sliceAction {x x' : C} {p : ℤ} (a : DGHom k p x x') (y : Dᵒᵖ) {i j : ℤ}
    (h : i + p = j) (m : Fiber (slice M x) y i) :
    mapAt (sliceAction M a) y h m = act M (leftArrow a y) h m :=
  mapAt_ofMapAt _ (act_leftArrow_slice M a) y h m

-- The bimodule `x ↦ M(x, -)` of a right module over the enveloping category.
@[nolint docBlame]
def curry : Bimodule k C D :=
  ⟨EnrichedFunctor.ofDGMap (slice M)
    (fun {x x'} p =>
      { toFun a := sliceAction M a
        map_add' a a' := by
          refine ext_mapAt fun y i j h m => ?_
          have e : mapAt (sliceAction M a + sliceAction M a') y h m =
              mapAt (sliceAction M a) y h m + mapAt (sliceAction M a') y h m := by
            unfold mapAt; rw [map_add]; rfl
          rw [e, mapAt_sliceAction, mapAt_sliceAction, mapAt_sliceAction, leftArrow,
            tensorArrow_add_left, act_add]
        map_smul' c a := by
          refine ext_mapAt fun y i j h m => ?_
          have e : mapAt (c • sliceAction M a) y h m = c • mapAt (sliceAction M a) y h m := by
            unfold mapAt; rw [map_smul]; rfl
          rw [RingHom.id_apply, e, mapAt_sliceAction, mapAt_sliceAction, leftArrow,
            tensorArrow_smul_left, act_smul] })
    (by
      intro x x' p a
      refine ext_mapAt fun y i j h m => ?_
      change mapAt (sliceAction M (dgDifferential k p a)) y h m =
        mapAt (dgDifferential k p (sliceAction M a)) y h m
      obtain rfl : j = i + p + 1 := by omega
      rw [mapAt_dgDifferential _ y h rfl (show i + 1 + p = i + p + 1 by omega),
        mapAt_sliceAction, mapAt_sliceAction, mapAt_sliceAction]
      have e : leftArrow (dgDifferential k p a) y =
          dgDifferential k p (leftArrow (D := D) a y) := by
        have z : tensorArrow (C := C) (D := D) a (0 : DGHom k (0 + 1) y y)
            (show p + (0 + 1) = p + 1 by omega) = 0 := by
          unfold tensorArrow
          rw [TensorProduct.tmul_zero, map_zero]
        rw [leftArrow, dgDifferential_tensorArrow, dgDifferential_dgId, z, smul_zero, add_zero]
      rw [e]
      exact StablePart.act_d (M := M) (leftArrow a y) rfl m)
    (by
      intro x
      refine ext_mapAt fun y i j h m => ?_
      obtain rfl : i = j := by omega
      change mapAt (sliceAction M (dgId k x)) y h m = mapAt (dgId k (slice M x)) y h m
      rw [mapAt_sliceAction, leftArrow, ← dgId_moduleIndex, act_id]
      unfold mapAt
      rw [DGFunctor.dgApp_dgId, dgId_linearHomComplex]
      rfl)
    (by
      intro x x' x'' p q n a b h
      refine ext_mapAt fun y i j e m => ?_
      change mapAt (sliceAction M (dgComp k a b h)) y e m =
        mapAt (dgComp k (sliceAction M a) (sliceAction M b) h) y e m
      rw [mapAt_dgComp _ _ h y e rfl (show i + p + q = j by omega), mapAt_sliceAction,
        mapAt_sliceAction, mapAt_sliceAction]
      have z : leftArrow (dgComp k a b h) y =
          dgComp k (leftArrow (D := D) a y) (leftArrow b y) h := by
        rw [tensorArrow_comp _ _ _ _ _ _ _ h (add_zero 0), dgId_dgComp, zero_mul,
          Int.negOnePow_zero, one_smul]
      rw [z]
      exact StablePart.act_comp (M := M) _ _ h rfl _ m)⟩

-- The bimodule `curry M` acts by `sliceAction`.
theorem curry_dgMap {x x' : C} {p : ℤ} (a : DGHom k p x x') :
    (curry M).toEnrichedFunctor.dgMap p a = sliceAction M a := by
  unfold curry
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap] <;> first | assumption | rfl

end Slice

/-! ### The module of a bimodule -/

section Values

variable {E : DGCat k} (M : RightModule k E) (o : Eᵒᵖ → Cochains k)
  (h : ∀ X, M.toEnrichedFunctor.obj X = o X)

-- The module `M` with its values replaced by equal complexes.
@[nolint docBlame]
def withValues : RightModule k E :=
  ⟨{ obj := o
     map X Y := M.toEnrichedFunctor.map X Y ≫ eqToHom (by rw [h X, h Y])
     map_id X := by
      obtain rfl : M.toEnrichedFunctor.obj = o := funext h
      simp only [eqToHom_refl, Category.comp_id]
      exact M.toEnrichedFunctor.map_id X
     map_comp X Y Z := by
      obtain rfl : M.toEnrichedFunctor.obj = o := funext h
      simp only [eqToHom_refl, Category.comp_id]
      exact M.toEnrichedFunctor.map_comp X Y Z }⟩

private theorem withValues_eq : withValues M o h = M := by
  obtain rfl : M.toEnrichedFunctor.obj = o := funext h
  refine DGFunctor.ext (EnrichedFunctor.ext (Cochains k) (fun _ => rfl) fun X Y => ?_)
  simp [withValues]

private theorem withValues_dgMap_heq {X Y : Eᵒᵖ} {n : ℤ} (a : DGHom k n X Y) :
    HEq ((withValues M o h).toEnrichedFunctor.dgMap n a) (M.toEnrichedFunctor.dgMap n a) := by
  rw [withValues_eq]

end Values

section Uncurry

variable (B : Bimodule k C D)

-- The value of the module of a bimodule.
@[nolint docBlame]
abbrev bimoduleValue (X : (enveloping C D)ᵒᵖ) : Cochains k :=
  (B.toEnrichedFunctor.obj X.unop.1.unop).toEnrichedFunctor.obj (op X.unop.2)

-- The right module over the enveloping category of a bimodule `B`, with value `B(x)(y)` at
-- `(x, y)`.
@[nolint docBlame]
def uncurry : RightModule k (enveloping C D) :=
  withValues (dg_bimodule_enveloping_module k C D B).module (bimoduleValue B)
    fun X => (dg_bimodule_enveloping_module k C D B).value_eq X.unop.1.unop (op X.unop.2)

private theorem uncurry_dgMap {x x' : C} {y y' : Dᵒᵖ} {p q r : ℤ} (a : DGHom k p x x')
    (b : DGHom k q y y') (h : p + q = r) :
    (uncurry B).toEnrichedFunctor.dgMap r (tensorArrow a b h) =
      dgComp k (DGFunctor.dgApp k p y (B.toEnrichedFunctor.dgMap p a))
        ((B.toEnrichedFunctor.obj x').toEnrichedFunctor.dgMap q b) h :=
  eq_of_heq ((withValues_dgMap_heq _ _ _ _).trans
    ((dg_bimodule_enveloping_module k C D B).action_eq x x' y y' p q r a b h))

-- The arrows `a ⊗ 1` act on `uncurry B` through the bimodule structure of `B`.
theorem act_uncurry_leftArrow {x x' : C} {p i j : ℤ} (a : DGHom k p x x') (y : Dᵒᵖ)
    (h : i + p = j) (m : Fiber (uncurry B) (moduleIndex C D x y) i) :
    act (uncurry B) (leftArrow a y) h m = mapAt (B.toEnrichedFunctor.dgMap p a) y h m := by
  unfold act
  rw [uncurry_dgMap, EnrichedFunctor.dgMap_dgId, dgComp_dgId]
  rfl

-- The arrows `1 ⊗ b` act on `uncurry B` through the values of `B`.
theorem act_uncurry_rightArrow (x : C) {y y' : Dᵒᵖ} {q i j : ℤ} (b : DGHom k q y y')
    (h : i + q = j) (m : Fiber (uncurry B) (moduleIndex C D x y) i) :
    act (uncurry B) (rightArrow x b) h m = act (B.toEnrichedFunctor.obj x) b h m := by
  unfold act
  rw [uncurry_dgMap, EnrichedFunctor.dgMap_dgId, DGFunctor.dgApp_dgId, dgId_dgComp]
  rfl

-- Every model of the module of a bimodule `B` is `uncurry B`.
theorem module_eq_uncurry {B : Bimodule k C D} (U : EnvelopingModuleModel B) :
    U.module = uncurry B := by
  obtain ⟨⟨⟨o, m, h₁, h₂⟩⟩, v, a⟩ := U
  obtain rfl : o = bimoduleValue B := funext fun X => v X.unop.1.unop (op X.unop.2)
  refine DGFunctor.ext (EnrichedFunctor.ext (Cochains k) (fun _ => rfl) fun X Y => ?_)
  rw [eqToHom_refl, Category.comp_id]
  ext1 n
  refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
  rcases X with ⟨⟨⟨x⟩, y⟩⟩
  rcases Y with ⟨⟨⟨x'⟩, y'⟩⟩
  induction f using tensor_induction (C := C) (D := D) x x' (op y) (op y') with
  | pure p q h f g =>
    have e₁ := eq_of_heq (a x x' (op y) (op y') p q n f g h)
    have e₂ := uncurry_dgMap B f g h
    rw [EnrichedFunctor.dgMap_apply] at e₁ e₂
    exact e₁.trans e₂.symm
  | add f g hf hg => rw [map_add, map_add, hf, hg]

end Uncurry

/-! ### Changing the second variable -/

section MapRight

variable (g : D ⟶ D')

-- The image of `y` under `g`, in the opposite category.
@[nolint docBlame]
abbrev opObj (y : Dᵒᵖ) : D'ᵒᵖ := op (g.obj y.unop)

-- The image of an arrow of the opposite category under `g`.
@[nolint docBlame]
abbrev opMap {y y' : Dᵒᵖ} {q : ℤ} (b : DGHom k q y y') : DGHom k q (opObj g y) (opObj g y') :=
  EnrichedFunctor.dgMap g q (b : DGHom k q y'.unop y.unop)

private theorem mapRight_dgMap {x x' : C} {y y' : Dᵒᵖ} {p q r : ℤ} (a : DGHom k p x x')
    (b : DGHom k q y y') (h : p + q = r) :
    (EnrichedFunctor.dgMap (mapRight g C) r (X := (op x', y'.unop)) (Y := (op x, y.unop))
      (tensorArrow a b h) : DGHom k r (moduleIndex C D' x (opObj g y))
        (moduleIndex C D' x' (opObj g y'))) = tensorArrow a (opMap g b) h := by
  have e : opMap g b = ((g.map y'.unop y.unop).f q).hom b :=
    EnrichedFunctor.dgMap_apply g (b : DGHom k q y'.unop y.unop)
  rw [EnrichedFunctor.dgMap_apply, e]
  exact HomologicalComplex.ι_tensorHom_apply (𝟙 ((op x' : Cᵒᵖ) ⟶[Cochains k] op x))
    (g.map y'.unop y.unop) p q r h a b

variable (N : RightModule k (enveloping C D'))

-- The arrows `a ⊗ 1` act on `(1 ⊗ g)^* N` as on `N`.
theorem act_restrict_leftArrow {x x' : C} {p i j : ℤ} (a : DGHom k p x x') (y : Dᵒᵖ)
    (h : i + p = j) (m : Fiber N (moduleIndex C D' x (opObj g y)) i) :
    act (restrictModule (mapRight g C) N) (leftArrow a y) h m =
      act N (leftArrow a (opObj g y)) h m := by
  refine (DGScalarExtensionUnit.act_restrictModule (mapRight g C) N (leftArrow a y) h m).trans ?_
  have e := mapRight_dgMap g a (dgId k y) (add_zero p)
  have e' : opMap g (dgId k y) = dgId k (opObj g y) := by
    obtain ⟨y⟩ := y
    change EnrichedFunctor.dgMap g 0 (dgId k (op y)) = dgId k (op (g.obj y))
    rw [dgId_op k (g.obj y), dgId_op k y, EnrichedFunctor.dgMap_dgId]
  rw [e'] at e
  exact congrArg (fun z => act N z h m) e

-- The arrows `1 ⊗ b` act on `(1 ⊗ g)^* N` as `1 ⊗ g(b)` acts on `N`.
theorem act_restrict_rightArrow (x : C) {y y' : Dᵒᵖ} {q i j : ℤ} (b : DGHom k q y y')
    (h : i + q = j) (m : Fiber N (moduleIndex C D' x (opObj g y)) i) :
    act (restrictModule (mapRight g C) N) (rightArrow x b) h m =
      act N (rightArrow x (opMap g b)) h m :=
  (DGScalarExtensionUnit.act_restrictModule (mapRight g C) N (rightArrow x b) h m).trans
    (congrArg (fun z => act N z h m) (mapRight_dgMap g (dgId k x) b (zero_add q)))

-- Every model of the tensor product of an identity with `g` has the functor `mapRight g C`.
theorem functor_eq_mapRight
    (T : TensorMapModel (A := oppositeCategory C) (B := oppositeCategory C) (C := D) (D := D')
      (𝟙 (oppositeCategory C)) g) : T.functor = mapRight g C :=
  EnrichedFunctor.ext (Cochains k) (fun X => T.object_eq X) T.map_eq

end MapRight

end Internal

end MathlibExt.CategoryTheory.DGEnvelopingSlice
