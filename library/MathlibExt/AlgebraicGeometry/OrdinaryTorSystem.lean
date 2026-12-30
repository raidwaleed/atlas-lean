/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The tensor differential calculation in `evalHom` adapts the summand argument in
`MathlibExt/CategoryTheory/DGSource/DGFunctorHomComplex.lean`.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Licensed under the Apache License, Version 2.0. Authors: The Tau Ceti contributors.
-/
module

public import MathlibExt.AlgebraicGeometry.OrdinaryConstantRingNormalization

/-!
# Constant coefficients on ordinary module complexes

Degree-zero coefficients act by multiplication on each term of the original complex;
all other coefficient groups vanish. Restricting scalars on cochains gives the homogeneous
maps of the comparison. Evaluation on pure tensors gives the action on any coefficient module.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels

open _root_.CategoryTheory MonoidalCategory Opposite HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open OrdinarySchemeModuleFamilies DerivedCoefficientTensorModels CochainComplex.HomComplex

attribute [local instance 2000] ModuleCat.instLinear

variable (A : OrdinaryAlgebras) (N : ShuffleAlgebraFunctor ℤ) (C : ConstantRingSource A N)

private lemma shuffleZero (r s : A) : rawShuffle (constantCoefficients.obj A) 0 0 r s = r * s := by
  let emptyShuffle : Unique (Shuffle 0 0) :=
    { default := ⟨∅, rfl⟩
      uniq := fun t ↦ Subtype.ext (Finset.card_eq_zero.mp t.property) }
  unfold rawShuffle
  rw [Fintype.sum_unique]
  have hi : inversions (default : Shuffle 0 0) = 0 := by
    unfold inversions
    simp
  rw [hi, pow_zero]
  exact @one_smul ℤ A _ (Algebra.toModule (R := ℤ) (A := A)).toMulAction (r * s)

private lemma coefficientId (x : (ringCategory A N)ᵒᵖ) :
    C.degree_zero.hom.hom (dgId ℤ x) = 1 := by
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} ℤ))
  rw [dgId_def]
  refine (C.coefficient_zero _).symm.trans ?_
  refine ((N.model (constantCoefficients.obj A)).unit (e.inv 1)).trans ?_
  change algebraMap ℤ A ((e.inv ≫ e.hom).hom 1) = 1
  rw [e.inv_hom_id]
  exact map_one _

private lemma coefficientComp {x y z : (ringCategory A N)ᵒᵖ}
    (a : DGHom ℤ 0 x y) (b : DGHom ℤ 0 y z) :
    C.degree_zero.hom.hom (dgComp ℤ a b (zero_add 0)) =
      C.degree_zero.hom.hom b * C.degree_zero.hom.hom a := by
  have hc := dgComp_op ℤ (X := x.unop) (Y := y.unop) (Z := z.unop) a b (zero_add 0)
  have hp := (N.model (constantCoefficients.obj A)).product 0 0 b a
  have he : dgComp ℤ a b (zero_add 0) = multiplyHomogeneous (N.functor.obj _) b a (zero_add 0) := by
    refine hc.trans ?_
    simp only [zero_mul, Int.negOnePow_zero, one_smul]
    rw [← dgCompMap_tmul, dgCompMap_def]
    rfl
  refine (congrArg C.degree_zero.hom.hom he).trans ((C.coefficient_zero _).symm.trans (hp.trans ?_))
  exact (shuffleZero A _ _).trans (congrArg₂ (· * ·) (C.coefficient_zero b) (C.coefficient_zero a))

-- Use additivity to obtain linearity even when the bundled integer actions are not
-- definitionally the canonical actions of the underlying additive groups.
private def intLinear {U V : ModuleCat.{0} ℤ} (f : U →+ V) : U →ₗ[ℤ] V where
  toFun := f
  map_add' := f.map_add
  map_smul' r u := by simpa only [Int.cast_id, RingHom.id_apply] using! map_intCast_smul f ℤ ℤ r u

private local instance integerComplexAdditive : (integerComplex A).Additive := by
  unfold integerComplex
  infer_instance

private def scalarAtZero (F : ModuleComplexes A) :
    (N.functor.obj (constantCoefficients.obj A)).X.X 0 →ₗ[ℤ]
      DGHom ℤ 0 ((integerComplex A).obj F) ((integerComplex A).obj F) :=
  intLinear (V := (dgHomComplex ℤ ((integerComplex A).obj F) ((integerComplex A).obj F)).X 0)
    { toFun := fun a ↦ Cochain.ofHom ((integerComplex A).map (C.degree_zero.hom.hom a • 𝟙 F))
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [add_smul] }

private def degreeAction (F : ModuleComplexes A) (p : ℤ) :
    (N.functor.obj (constantCoefficients.obj A)).X.X p →ₗ[ℤ]
      DGHom ℤ p ((integerComplex A).obj F) ((integerComplex A).obj F) :=
  if hp : p = 0 then hp ▸ scalarAtZero A N C F else 0

private lemma degreeAction_zero (F : ModuleComplexes A) :
    degreeAction A N C F 0 = scalarAtZero A N C F := rfl

private lemma actClosed (F : ModuleComplexes A) {x y : (ringCategory A N)ᵒᵖ} (p : ℤ)
    (a : DGHom ℤ p x y) :
    degreeAction A N C F (p + 1) (dgDifferential ℤ p a) =
      dgDifferential ℤ p (degreeAction A N C F p a) := by
  by_cases hp : p = 0
  · subst p
    rw [degreeAction_zero, dgDifferential_linearHomComplex]
    exact (δ_ofHom ((integerComplex A).map (C.degree_zero.hom.hom a • 𝟙 F)) (p := 1)).symm
  · have ha : a = 0 := @Subsingleton.elim _
      (ModuleCat.isZero_iff_subsingleton.1 (C.off_zero p hp)) a 0
    subst a
    simp only [dgDifferential, map_zero]
    change degreeAction A N C F (p + 1) 0 =
      dgDifferential ℤ p (degreeAction A N C F p 0)
    simp only [dgDifferential, map_zero]

private lemma actComponent (F : ModuleComplexes A)
    (a : (N.functor.obj (constantCoefficients.obj A)).X.X 0) (i : ℤ) (m : F.X i) :
    ((degreeAction A N C F 0 a : Cochain _ _ 0).v i i (add_zero i)).hom m =
      C.degree_zero.hom.hom a • m := by
  change ((Cochain.ofHom ((integerComplex A).map
    (C.degree_zero.hom.hom a • 𝟙 F))).v i i _).hom m = _
  rw [Cochain.ofHom_v]
  rfl

private lemma actUnit (F : ModuleComplexes A) (x : (ringCategory A N)ᵒᵖ) :
    degreeAction A N C F 0 (dgId ℤ x) = dgId ℤ ((integerComplex A).obj F) := by
  rw [dgId_linearHomComplex]
  apply Cochain.ext₀
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  rw [Cochain.ofHom_v]
  refine (actComponent A N C F _ i m).trans ?_
  rw [coefficientId]
  exact one_smul A (show F.X i from m)

private lemma actComp (F : ModuleComplexes A) {x y z : (ringCategory A N)ᵒᵖ} {p q n : ℤ}
    (a : DGHom ℤ p x y) (b : DGHom ℤ q y z) (h : p + q = n) :
    degreeAction A N C F n (dgComp ℤ a b h) =
      dgComp ℤ (degreeAction A N C F p a) (degreeAction A N C F q b) h := by
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = 0
    · subst q n
      apply Cochain.ext₀
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      rw [dgComp_v ℤ _ _ _ i i i (add_zero i) (add_zero i)]
      simp only [zero_mul, Int.negOnePow_zero, one_smul, ModuleCat.hom_comp, LinearMap.comp_apply]
      change ((degreeAction A N C F 0 _ : Cochain _ _ 0).v i i _).hom m = _
      erw [actComponent, actComponent, actComponent, coefficientComp]
      exact mul_smul _ _ (show F.X i from m)
    · have hb : b = 0 := @Subsingleton.elim _
        (ModuleCat.isZero_iff_subsingleton.1 (C.off_zero q hq)) b 0
      subst b
      rw [dgComp_zero]
      change degreeAction A N C F n 0 = dgComp ℤ (degreeAction A N C F 0 a)
        (degreeAction A N C F q 0) h
      rw [map_zero, map_zero, dgComp_zero]
  · have ha : a = 0 := @Subsingleton.elim _
      (ModuleCat.isZero_iff_subsingleton.1 (C.off_zero p hp)) a 0
    subst a
    rw [zero_dgComp]
    change degreeAction A N C F n 0 = dgComp ℤ (degreeAction A N C F p 0)
      (degreeAction A N C F q b) h
    rw [map_zero, map_zero, zero_dgComp]

private def moduleObj (F : ModuleComplexes A) : RightModule ℤ (ringCategory A N) :=
  ⟨EnrichedFunctor.ofDGMap (fun _ ↦ (integerComplex A).obj F)
    (fun p ↦ degreeAction A N C F p) (actClosed A N C F) (actUnit A N C F) (actComp A N C F)⟩

private abbrev restrict (A : OrdinaryAlgebras) := ModuleCat.restrictScalars (algebraMap ℤ A)

private lemma componentNatural {F G : ModuleComplexes A} {n : ℤ} (f : Cochain F G n) :
    DGFunctor.IsNatural (F := moduleObj A N C F) (G := moduleObj A N C G)
      (fun _ ↦ f.map (restrict A)) := by
  apply DGFunctor.isNatural_def.mpr
  intro x y p m a h₁ h₂
  let g : DGHom ℤ n ((integerComplex A).obj F) ((integerComplex A).obj G) := f.map (restrict A)
  simp only [EnrichedFunctor.dgMap_apply]
  change dgComp ℤ (degreeAction A N C F p a) g h₁ =
    (p * n).negOnePow • dgComp ℤ g (degreeAction A N C G p a) h₂
  by_cases hp : p = 0
  · subst p
    obtain rfl : m = n := by omega
    simp only [zero_mul, Int.negOnePow_zero, one_smul]
    apply Cochain.ext
    intro i j hij
    rw [dgComp_v ℤ _ _ _ i i j (add_zero i) hij, dgComp_v ℤ _ _ _ i j j hij (add_zero j)]
    simp only [zero_mul, mul_zero, Int.negOnePow_zero, one_smul]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [actComponent, actComponent]
    exact (f.v i j hij).hom.map_smul _ _
  · have ha : a = 0 := @Subsingleton.elim _
      (ModuleCat.isZero_iff_subsingleton.1 (C.off_zero p hp)) a 0
    subst a
    erw [map_zero, map_zero, zero_dgComp, dgComp_zero]
    exact (smul_zero (p * n).negOnePow : _ • (0 : Cochain ((integerComplex A).obj F)
      ((integerComplex A).obj G) m) = 0).symm

private def comparisonMap (F G : ModuleComplexes A) (n : ℤ) :
    DGHom ℤ n F G →ₗ[ℤ] DGHom ℤ n (moduleObj A N C F) (moduleObj A N C G) :=
  intLinear (U := (dgHomComplex ℤ F G).X n)
    (V := (dgHomComplex ℤ (moduleObj A N C F) (moduleObj A N C G)).X n)
    { toFun := fun f ↦ (DGFunctor.dgHomEquiv ℤ _ _ n).symm
        ⟨fun _ ↦ (f : Cochain F G n).map (restrict A),
          DGFunctor.mem_natTransSubmodule.mpr (componentNatural A N C f)⟩
      map_zero' := by
        apply DGFunctor.dgHom_ext
        intro x
        rw [DGFunctor.dgApp_dgHomEquiv_symm_apply, map_zero]
        exact Cochain.map_zero F G n (restrict A)
      map_add' := by
        intro f g
        apply DGFunctor.dgHom_ext
        intro x
        rw [map_add, DGFunctor.dgApp_dgHomEquiv_symm_apply, DGFunctor.dgApp_dgHomEquiv_symm_apply,
          DGFunctor.dgApp_dgHomEquiv_symm_apply]
        exact Cochain.map_add (f : Cochain F G n) g (restrict A) }

private lemma comparisonApp {F G : ModuleComplexes A} {n : ℤ} (f : DGHom ℤ n F G)
    (x : (ringCategory A N)ᵒᵖ) :
    DGFunctor.dgApp ℤ n x (comparisonMap A N C F G n f) =
      (f : Cochain F G n).map (restrict A) := DGFunctor.dgApp_dgHomEquiv_symm_apply _ _ _

private def compareModules : EnrichedFunctor (Cochains ℤ) (ModuleComplexes A)
    (RightModule ℤ (ringCategory A N)) := by
  apply EnrichedFunctor.ofDGMap (moduleObj A N C) (fun {F G} ↦ comparisonMap A N C F G)
  · intro F G n f
    apply DGFunctor.dgHom_ext
    intro x
    rw [comparisonApp, DGFunctor.dgApp_dgDifferential, comparisonApp]
    exact (δ_map n (n + 1) (f : Cochain F G n) (restrict A)).symm
  · intro F
    apply DGFunctor.dgHom_ext
    intro x
    rw [comparisonApp, DGFunctor.dgApp_dgId, dgId_linearHomComplex, dgId_linearHomComplex]
    change (Cochain.ofHom (𝟙 F)).map (restrict A) = Cochain.ofHom (𝟙 ((integerComplex A).obj F))
    rw [Cochain.map_ofHom]
    exact congrArg Cochain.ofHom ((integerComplex A).map_id F)
  · intro F G H p q n f g h
    apply DGFunctor.dgHom_ext
    intro x
    rw [comparisonApp, DGFunctor.dgApp_dgComp, comparisonApp, comparisonApp]
    erw [dgComp_linearHomComplex, dgComp_linearHomComplex]
    change (((p * q).negOnePow • (f : Cochain F G p).comp g h).map (restrict A)) =
      (p * q).negOnePow • ((f : Cochain F G p).map (restrict A)).comp
        ((g : Cochain G H q).map (restrict A)) h
    rcases Int.units_eq_one_or (p * q).negOnePow with hs | hs <;> simp [hs]

private def moduleSource : OrdinaryModuleSource A N C where
  functor := compareModules A N C
  object F := Iso.refl _
  action F r i m := by
    simp only [EnrichedFunctor.dgMap_apply]
    change ((degreeAction A N C F 0 (C.degree_zero.inv.hom r) : Cochain _ _ 0).v i i
      (add_zero i)).hom m = r • (show F.X i from m)
    refine (actComponent A N C F _ i m).trans ?_
    change (C.degree_zero.inv ≫ C.degree_zero.hom).hom r • (show F.X i from m) = _
    rw [C.degree_zero.inv_hom_id]
    rfl
  homogeneous F G n p q h f m := by
    simp only [EnrichedFunctor.dgMap_apply]
    exact congrArg (fun z : Cochain ((integerComplex A).obj F) ((integerComplex A).obj G) n ↦
      (z.v p q h).hom m) (comparisonApp A N C f (op PUnit.unit))

open CochainComplex

private def evalSummand {R : Type} [CommRing R] (K : Cochains R) (p q n : ℤ) (h : p + q = n) :
    (linearHomComplex R K K).X p ⊗ K.X q ⟶ K.X n :=
  ModuleCat.MonoidalCategory.tensorLift
    (fun (f : Cochain K K p) (m : K.X q) ↦ (f.v q n (by omega)).hom m)
    (fun a b v ↦ congrArg (fun t ↦ ModuleCat.Hom.hom t v) (Cochain.add_v a b q n (by omega)))
    (fun c a v ↦ congrArg (fun t ↦ ModuleCat.Hom.hom t v) (Cochain.smul_v c a q n (by omega)))
    (fun f u v ↦ (Cochain.v f q n (by omega)).hom.map_add u v)
    (fun c f v ↦ (Cochain.v f q n (by omega)).hom.map_smul c v)

private def evalHom {R : Type} [CommRing R] (K : Cochains R) : linearHomComplex R K K ⊗ K ⟶ K where
  f n := mapBifunctorDesc (fun p q h ↦ evalSummand K p q n h)
  comm' n m hnm := by
    obtain rfl : n + 1 = m := hnm
    apply mapBifunctor.hom_ext
    intro p q h
    have hpq : p + q = n := h
    rw [ι_mapBifunctorDesc_assoc, ← Category.assoc, ι_tensorObj_d]
    simp only [curriedTensor_map_app, curriedTensor_obj_map, Preadditive.add_comp,
      Linear.units_smul_comp, Category.assoc, ι_mapBifunctorDesc]
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro f v
    change (K.d n (n + 1)).hom (((f : Cochain K K p).v q n (by omega)).hom v) =
      ((δ p (p + 1) (f : Cochain K K p)).v q (n + 1) (by omega)).hom v +
        p.negOnePow • (((f : Cochain K K p).v (q + 1) (n + 1) (by omega)).hom
          ((K.d q (q + 1)).hom v))
    rw [δ_v p (p + 1) rfl _ q (n + 1) _ n (q + 1) (by omega) rfl]
    rcases Int.units_eq_one_or p.negOnePow with hs | hs <;> simp [Int.negOnePow_succ, hs]

private def tensorAction (P : RightModule ℤ (ringCategory A N)) :
    ActionModel (ringCategory A N) PUnit.unit P := by
  let K := ringValue A N P
  let B := (coefficientAlgebra (ringCategory A N) PUnit.unit).X
  let φ : B ⟶ linearHomComplex ℤ K K := P.toEnrichedFunctor.map (op PUnit.unit) (op PUnit.unit)
  refine ⟨(φ ▷ K) ≫ evalHom K, ?_⟩
  intro p q n h a m
  change (ιTensorObj B K p q n h ≫ ((φ ▷ K) ≫ evalHom K).f n).hom _ = _
  rw [comp_f, ι_whiskerRight_assoc]
  have he : ιTensorObj (linearHomComplex ℤ K K) K p q n h ≫ (evalHom K).f n =
      evalSummand K p q n h := by
    exact ι_mapBifunctorDesc (K₁ := linearHomComplex ℤ K K) (K₂ := K)
      (F := curriedTensor (ModuleCat ℤ)) (c := .up ℤ) (fun i j h ↦ evalSummand K i j n h) p q h
  rw [he]
  exact congrArg (fun f : Cochain K K p ↦ (f.v q n (by omega)).hom m)
    (P.toEnrichedFunctor.dgMap_apply (X := op PUnit.unit) (Y := op PUnit.unit) a).symm

/-- Assemble the same native constant-ring module/action construction over all ordinary rings. -/
public noncomputable def ordinary_tor_system (N : ShuffleAlgebraFunctor ℤ) :
    OrdinaryTorSystem N where
  ring A := ordinary_constant_ring_source A N
  modules A := moduleSource A N (ordinary_constant_ring_source A N)
  action A := tensorAction A N

end MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels
