/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.FreeYoneda

/-!
# The Amitsur complex of an affine étale cover

Let `f : U' ⟶ U` be a surjective morphism between affine schemes which are étale over a scheme `Y`.
The sections over the fibre powers of `U'` over `U` form the Amitsur complex of the faithfully flat
ring homomorphism `Γ(U) ⟶ Γ(U')`. We show that this complex is exact at every term after `Γ(U)`
(`AlgebraicGeometry.EtaleAmitsur.exact_amitsurD`), using the recursive form of the Čech complex of
`MathlibExt.CategoryTheory.Preadditive.AugmentedEndofunctor`: after tensoring with `Γ(U')`, the
complex becomes contractible.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe u

open CategoryTheory Limits Opposite MonoidalCategory TensorProduct

namespace AlgebraicGeometry.EtaleAmitsur

variable {Y : Scheme.{u}} {U U' : Y.Etale}

/-- The restriction of sections along a morphism of schemes étale over `Y`. -/
noncomputable def res {V W : Y.Etale} (g : V ⟶ W) : Γ(W.left, ⊤) →+* Γ(V.left, ⊤) :=
  g.left.appTop.hom

/-- Restricting a section along a composite amounts to two successive restrictions. -/
private theorem res_comp {V W Z : Y.Etale} (g : V ⟶ W) (h : W ⟶ Z) (s : Γ(Z.left, ⊤)) :
    res (g ≫ h) s = res g (res h s) :=
  congrArg (fun φ : Γ(Z.left, ⊤) ⟶ Γ(V.left, ⊤) ↦ φ.hom s) (Scheme.Hom.comp_appTop g.left h.left)

/-- Restricting along the identity fixes every section. -/
private theorem res_id (V : Y.Etale) (s : Γ(V.left, ⊤)) : res (𝟙 V) s = s :=
  congrArg (fun φ : Γ(V.left, ⊤) ⟶ Γ(V.left, ⊤) ↦ φ.hom s) Scheme.Hom.id_appTop

/-- The sections over a scheme étale over `U`, as a module over the sections over `U`. -/
noncomputable def sectionsModule (w : Over U) : ModuleCat.{u} Γ(U.left, ⊤) :=
  (ModuleCat.restrictScalars (res w.hom)).obj (ModuleCat.of Γ(w.left.left, ⊤) Γ(w.left.left, ⊤))

/-- A section over a scheme étale over `U` as an element of `sectionsModule`. -/
noncomputable def toModule (w : Over U) : Γ(w.left.left, ⊤) ≃+ sectionsModule w := AddEquiv.refl _

/-- Scalar multiplication on sections multiplies by the restriction of the scalar. -/
theorem smul_toModule (w : Over U) (r : Γ(U.left, ⊤)) (s : Γ(w.left.left, ⊤)) :
    r • toModule w s = toModule w (res w.hom r * s) := rfl

/-- The restriction of sections, as a linear map. -/
noncomputable def sectionsMap {w w' : Over U} (g : w ⟶ w') : sectionsModule w' ⟶ sectionsModule w :=
  ModuleCat.ofHom (X := sectionsModule w') (Y := sectionsModule w)
    { toFun := fun s ↦ toModule w (res g.left ((toModule w').symm s))
      map_add' := fun s t ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun r s ↦ by
        obtain ⟨s, rfl⟩ := (toModule w').surjective s
        have h : res g.left (res w'.hom r) = res w.hom r := by rw [← res_comp, Over.w]
        rw [RingHom.id_apply, smul_toModule, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
          smul_toModule, map_mul, h] }

private theorem sectionsMap_toModule {w w' : Over U} (g : w ⟶ w') (s : Γ(w'.left.left, ⊤)) :
    sectionsMap g (toModule w' s) = toModule w (res g.left s) := rfl

variable (U) in
/-- The functor of sections on the schemes étale over `U`. -/
noncomputable def sectionsFunctor : Over U ⥤ (ModuleCat.{u} Γ(U.left, ⊤))ᵒᵖ where
  obj w := op (sectionsModule w)
  map g := (sectionsMap g).op
  map_id w := Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun s ↦ by
    obtain ⟨s, rfl⟩ := (toModule w).surjective s
    exact congrArg (toModule w) (res_id _ s)))
  map_comp {w w' w''} g h := Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun s ↦ by
    obtain ⟨s, rfl⟩ := (toModule w'').surjective s
    exact congrArg (toModule w) (res_comp g.left h.left s)))

/-! ### Products with a fixed cover -/

variable (f : U' ⟶ U)

private theorem res_cechFunctor_hom (w : Over U) (r : Γ(U.left, ⊤)) :
    res ((SheafOfModules.cechFunctor f).obj w).hom r = res (pullback.snd w.hom f) (res f r) :=
  res_comp _ _ _

private theorem res_fst_res (w : Over U) (r : Γ(U.left, ⊤)) :
    res (pullback.fst w.hom f) (res w.hom r) = res (pullback.snd w.hom f) (res f r) := by
  rw [← res_comp, ← res_comp, pullback.condition]

/-- The product of the pullbacks of a section over `U'` and of a section over `w` to their fibre
product. -/
noncomputable def mulRes (w : Over U) (a : Γ(U'.left, ⊤)) (b : Γ(w.left.left, ⊤)) :
    Γ(((SheafOfModules.cechFunctor f).obj w).left.left, ⊤) :=
  res (pullback.snd w.hom f) a * res (pullback.fst w.hom f) b

/-- Multiplying the first factor by a base scalar multiplies the product of restrictions by
the same scalar restricted to the pullback. -/
theorem mulRes_mul_left (w : Over U) (r : Γ(U.left, ⊤)) (a : Γ(U'.left, ⊤))
    (b : Γ(w.left.left, ⊤)) : mulRes f w (res f r * a) b =
      res ((SheafOfModules.cechFunctor f).obj w).hom r * mulRes f w a b := by
  rw [res_cechFunctor_hom]
  exact (congrArg (· * res (pullback.fst w.hom f) b) (map_mul _ _ _)).trans (mul_assoc _ _ _)

/-- Multiplying the second factor by a base scalar multiplies the product of restrictions by
the same scalar restricted to the pullback. -/
theorem mulRes_mul_right (w : Over U) (r : Γ(U.left, ⊤)) (a : Γ(U'.left, ⊤))
    (b : Γ(w.left.left, ⊤)) : mulRes f w a (res w.hom r * b) =
      res ((SheafOfModules.cechFunctor f).obj w).hom r * mulRes f w a b := by
  rw [res_cechFunctor_hom, ← res_fst_res]
  exact (congrArg (res (pullback.snd w.hom f) a * ·) (map_mul _ _ _)).trans (mul_left_comm _ _ _)

/-- The multiplication map from the tensor product of the sections over `U'` and over `w` to the
sections over their fibre product. -/
noncomputable def multiply (w : Over U) :
    sectionsModule (Over.mk f) ⊗ sectionsModule w ⟶
      sectionsModule ((SheafOfModules.cechFunctor f).obj w) :=
  ModuleCat.ofHom (X := sectionsModule (Over.mk f) ⊗[Γ(U.left, ⊤)] sectionsModule w)
    (Y := sectionsModule ((SheafOfModules.cechFunctor f).obj w))
    (TensorProduct.lift (LinearMap.mk₂ Γ(U.left, ⊤) (fun a b ↦
      toModule ((SheafOfModules.cechFunctor f).obj w)
        (mulRes f w ((toModule (Over.mk f)).symm a) ((toModule w).symm b)))
      (fun _ _ _ ↦ congrArg (toModule _) ((congrArg (· * res (pullback.fst w.hom f) _)
        (map_add _ _ _)).trans (add_mul _ _ _)))
      (fun r _ _ ↦ congrArg (toModule _) (mulRes_mul_left f w r _ _))
      (fun _ _ _ ↦ congrArg (toModule _) ((congrArg (res (pullback.snd w.hom f) _ * ·)
        (map_add _ _ _)).trans (mul_add _ _ _)))
      (fun r _ _ ↦ congrArg (toModule _) (mulRes_mul_right f w r _ _))))

private theorem multiply_tmul (w : Over U) (a : Γ(U'.left, ⊤)) (b : Γ(w.left.left, ⊤)) :
    multiply f w (toModule (Over.mk f) a ⊗ₜ toModule w b) =
      toModule ((SheafOfModules.cechFunctor f).obj w) (mulRes f w a b) := rfl

private theorem cechFunctor_map_left_snd {w w' : Over U} (g : w ⟶ w') :
    ((SheafOfModules.cechFunctor f).map g).left ≫ pullback.snd w'.hom f = pullback.snd w.hom f :=
  pullback.lift_snd _ _ _

private theorem cechFunctor_map_left_fst {w w' : Over U} (g : w ⟶ w') :
    ((SheafOfModules.cechFunctor f).map g).left ≫ pullback.fst w'.hom f =
      pullback.fst w.hom f ≫ g.left :=
  pullback.lift_fst _ _ _

private theorem res_mulRes {w w' : Over U} (g : w ⟶ w')
    (a : Γ(U'.left, ⊤)) (b : Γ(w'.left.left, ⊤)) :
    res ((SheafOfModules.cechFunctor f).map g).left (mulRes f w' a b) =
      mulRes f w a (res g.left b) := by
  refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (res_comp _ _ a).symm.trans (congrArg (fun φ ↦ res φ a) (cechFunctor_map_left_snd f g))
  · exact (res_comp _ _ b).symm.trans ((congrArg (fun φ ↦ res φ b)
      (cechFunctor_map_left_fst f g)).trans (res_comp _ _ b))

/-- The multiplication maps are natural. -/
theorem multiply_naturality {w w' : Over U} (g : w ⟶ w') :
    sectionsModule (Over.mk f) ◁ sectionsMap g ≫ multiply f w =
      multiply f w' ≫ sectionsMap ((SheafOfModules.cechFunctor f).map g) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  obtain ⟨a, rfl⟩ := (toModule (Over.mk f)).surjective a
  obtain ⟨b, rfl⟩ := (toModule w').surjective b
  exact congrArg (toModule _) (res_mulRes f g a b).symm

/-- The fibre product with `U'` is a fibre product of schemes. -/
theorem isPullback_left (w : Over U) :
    IsPullback (pullback.snd w.hom f).left (pullback.fst w.hom f).left f.left w.hom.left :=
  ((IsPullback.of_hasPullback w.hom f).map (Scheme.Etale.forget Y ⋙ Over.forget Y)).flip

/-- The sections over a fibre product of affine schemes are the tensor product of the sections. -/
theorem bijective_multiply (w : Over U) [IsAffine U.left] [IsAffine U'.left]
    [IsAffine w.left.left] : Function.Bijective (multiply f w) := by
  let A := Γ(U.left, ⊤)
  let B := Γ(U'.left, ⊤)
  let S := Γ(w.left.left, ⊤)
  let T := Γ(((SheafOfModules.cechFunctor f).obj w).left.left, ⊤)
  let : Algebra A B := (res f).toAlgebra
  let : Algebra A S := (res w.hom).toAlgebra
  let : Algebra B T := (res (pullback.snd w.hom f)).toAlgebra
  let : Algebra S T := (res (pullback.fst w.hom f)).toAlgebra
  let : Algebra A T := (res ((SheafOfModules.cechFunctor f).obj w).hom).toAlgebra
  have : IsScalarTower A B T := .of_algebraMap_eq fun r ↦ res_cechFunctor_hom f w r
  have : IsScalarTower A S T := .of_algebraMap_eq fun r ↦
    (res_cechFunctor_hom f w r).trans (res_fst_res f w r).symm
  have : Algebra.IsPushout A B S T :=
    CommRingCat.isPushout_iff_isPushout.1 (isPushout_appTop_of_isPullback (isPullback_left f w))
  let e₁ : sectionsModule (Over.mk f) ≃ₗ[A] B :=
    { (toModule (Over.mk f)).symm with map_smul' := fun _ _ ↦ rfl }
  let e₂ : sectionsModule w ≃ₗ[A] S :=
    { (toModule w).symm with map_smul' := fun _ _ ↦ rfl }
  have h (x : sectionsModule (Over.mk f) ⊗[A] sectionsModule w) : multiply f w x =
      toModule _ (Algebra.IsPushout.equiv A B S T (TensorProduct.congr e₁ e₂ x)) := by
    induction x with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      rw [TensorProduct.congr_tmul, Algebra.IsPushout.equiv_tmul]
      rfl
  have h' : ⇑(multiply f w) = toModule _ ∘ Algebra.IsPushout.equiv A B S T ∘
      TensorProduct.congr e₁ e₂ := funext h
  rw [h']
  exact (toModule _).bijective.comp ((Algebra.IsPushout.equiv A B S T).bijective.comp
    (TensorProduct.congr e₁ e₂).bijective)

/-- The multiplication maps as a natural transformation. -/
noncomputable def multiplyTrans : SheafOfModules.cechFunctor f ⋙ sectionsFunctor U ⟶
    sectionsFunctor U ⋙ (tensorLeft (sectionsModule (Over.mk f))).op where
  app w := (multiply f w).op
  naturality _ _ g := congrArg Quiver.Hom.op (multiply_naturality f g).symm

private theorem isIso_multiplyTrans_app (w : Over U) [IsAffine U.left] [IsAffine U'.left]
    [IsAffine w.left.left] : IsIso ((multiplyTrans f).app w) := by
  have : IsIso (multiply f w) := (ConcreteCategory.isIso_iff_bijective _).2 (bijective_multiply f w)
  exact inferInstanceAs (IsIso (multiply f w).op)

/-! ### The Amitsur complex -/

private theorem isAffine_cechFunctor (w : Over U) [IsAffine U.left] [IsAffine U'.left]
    [IsAffine w.left.left] : IsAffine ((SheafOfModules.cechFunctor f).obj w).left.left :=
  .of_isPullback (isPullback_left f w)

/-- The fibre powers of an affine scheme over an affine scheme are affine. -/
theorem isAffine_cechObj [IsAffine U.left] [IsAffine U'.left] (n : ℕ) :
    IsAffine (SheafOfModules.cechObj f n).left.left := by
  induction n with
  | zero => exact inferInstanceAs (IsAffine U.left)
  | succ n ih => exact isAffine_cechFunctor f (SheafOfModules.cechObj f n)

/-- The differentials of the Amitsur complex. -/
noncomputable def amitsurD (n : ℕ) : sectionsModule (SheafOfModules.cechObj f n) ⟶
    sectionsModule (SheafOfModules.cechObj f (n + 1)) :=
  (AugmentedEndofunctor.diff (SheafOfModules.cechFunctor f) (SheafOfModules.cechCounit f)
    (Over.mk (𝟙 U)) n (sectionsFunctor U)).unop

private theorem amitsurD_comp_amitsurD (n : ℕ) : amitsurD f n ≫ amitsurD f (n + 1) = 0 :=
  congrArg Quiver.Hom.unop (AugmentedEndofunctor.diff_comp_diff (SheafOfModules.cechFunctor f)
    (SheafOfModules.cechCounit f) (Over.mk (𝟙 U)) n (sectionsFunctor U))

private theorem faithfullyFlat_sectionsModule [IsAffine U.left] [IsAffine U'.left]
    [Surjective f.left] :
    Module.FaithfullyFlat Γ(U.left, ⊤) (sectionsModule (Over.mk f)) := by
  have h : f.left.appTop.hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f.left).1
      ⟨inferInstance, inferInstance⟩
  let : Algebra Γ(U.left, ⊤) Γ(U'.left, ⊤) := (res f).toAlgebra
  have : Module.FaithfullyFlat Γ(U.left, ⊤) Γ(U'.left, ⊤) := h
  let e₁ : sectionsModule (Over.mk f) ≃ₗ[Γ(U.left, ⊤)] Γ(U'.left, ⊤) :=
    { (toModule (Over.mk f)).symm with map_smul' := fun _ _ ↦ rfl }
  exact Module.FaithfullyFlat.of_linearEquiv _ _ e₁

/-- **The Amitsur complex of an affine étale cover** is exact at every term after `Γ(U)`. -/
theorem exact_amitsurD [IsAffine U.left] [IsAffine U'.left] [Surjective f.left] (n : ℕ) :
    Function.Exact (amitsurD f n) (amitsurD f (n + 1)) := by
  have hβ (m : ℕ) : IsIso ((multiplyTrans f).app (SheafOfModules.cechObj f m)) := by
    have := isAffine_cechObj f m
    exact isIso_multiplyTrans_app f _
  have h₁ := AugmentedEndofunctor.exact_diff_of_natTrans (SheafOfModules.cechFunctor f)
    (SheafOfModules.cechCounit f) (Over.mk (𝟙 U)) n (multiplyTrans f) hβ
    (AugmentedEndofunctor.exact_diff_comonad (Over.mk (𝟙 U))
      (Over.mapPullbackAdj f).toComonad n (sectionsFunctor U))
  have h₂ := ((AugmentedEndofunctor.exact_diff_comp_iff _ _ _ n (sectionsFunctor U)
    (tensorLeft (sectionsModule (Over.mk f))).op).1 h₁).unop
  have := faithfullyFlat_sectionsModule f
  have h₃ := (ShortComplex.moduleCat_exact_iff _).1 h₂
  refine Module.FaithfullyFlat.lTensor_reflects_exact Γ(U.left, ⊤) (sectionsModule (Over.mk f))
    (amitsurD f n).hom (amitsurD f (n + 1)).hom fun x ↦ ⟨fun hx ↦ h₃ x hx, ?_⟩
  rintro ⟨y, rfl⟩
  have h₄ : (amitsurD f (n + 1)).hom ∘ₗ (amitsurD f n).hom = 0 :=
    congrArg ModuleCat.Hom.hom (amitsurD_comp_amitsurD f n)
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h₄, LinearMap.lTensor_zero,
    LinearMap.zero_apply]

end AlgebraicGeometry.EtaleAmitsur
