/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryModuleComplexes

/-!
# DG modules of complexes of modules

We construct the DG module over the ordinary coefficient algebra of a commutative `k`-algebra `A`
which is given by a cochain complex of `A`-modules (`complexModule`), and show that the functor of
an `OrdinaryModuleSource` sends it back to the complex (`complexModuleIso`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedGlobalSectionBaseChange

universe u

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}
  {C : OrdinaryCoefficientSource N A}

/-! ### The degree-zero part of the coefficient algebra -/

variable (N A) in
/-- The unique object of the ordinary coefficient category. -/
abbrev unitObject : coefficientCategory N (ordinaryAlgebras.obj A) := (PUnit.unit : PUnit.{u + 1})

/-- The endomorphism of the unique object of the coefficient category given by an element of the
algebra. -/
def OrdinaryCoefficientSource.endo (C : OrdinaryCoefficientSource N A) :
    A ≃ₗ[k] DGHom k 0 (unitObject N A) (unitObject N A) :=
  C.degreeZero.symm

namespace OrdinaryModuleSource

variable (V : OrdinaryModuleSource C)

/-- The regular DG module of the coefficient algebra. -/
abbrev regular (N : ShuffleAlgebraFunctor k) (A : CommAlgCat.{u} k) :
    RightModule k (coefficientCategory N (ordinaryAlgebras.obj A)) :=
  ⟨dgRepresentable k (unitObject N A)⟩

private theorem toValue_regular_smul (a : A) (x : (V.functor.obj (regular N A)).X 0) :
    (V.toValue (regular N A) 0 (a • x) : DGHom k 0 (unitObject N A) (unitObject N A)) =
      dgComp k (C.endo a) (V.toValue (regular N A) 0 x) (add_zero 0) := by
  refine (V.toValue_smul 0 a x).trans ?_
  have h := dgRepresentable_dgMap k (unitObject N A) (C.endo a)
  exact (congrArg (fun z : Cochain (dgHomComplex k (unitObject N A) (unitObject N A))
    (dgHomComplex k (unitObject N A) (unitObject N A)) 0 ↦
      (z.v 0 0 (by omega)).hom (V.toValue (regular N A) 0 x)) h).trans
        (dgPrecomp_v k (unitObject N A) (C.endo a) 0 0 (by omega) _)

include V in
private theorem endo_one : C.endo 1 = dgId k (unitObject N A) := by
  obtain ⟨x, hx⟩ := (V.toValue_bijective (regular N A) 0).surjective (dgId k (unitObject N A))
  have h := V.toValue_regular_smul 1 x
  rw [one_smul, hx] at h
  exact (h.trans (dgComp_dgId k _)).symm

include V in
/-- The degree-zero endomorphism of a product is the composite of the two endomorphisms. -/
theorem endo_mul (a b : A) : C.endo (a * b) = dgComp k (C.endo a) (C.endo b) (add_zero 0) := by
  obtain ⟨x, hx⟩ := (V.toValue_bijective (regular N A) 0).surjective (dgId k (unitObject N A))
  have h := V.toValue_regular_smul (a * b) x
  rw [mul_smul, V.toValue_regular_smul, V.toValue_regular_smul, hx] at h
  refine ((dgComp_dgId k _).symm.trans h.symm).trans ?_
  exact congrArg (fun z ↦ dgComp k (C.endo a) z (add_zero 0)) (dgComp_dgId k _)

end OrdinaryModuleSource

/-! ### The DG module of a complex -/

section Construction

/-- The restriction of scalars of a complex of `A`-modules. -/
abbrev restrictedComplex (K : CochainComplex (ModuleCat.{u} A) ℤ) : Cochains k :=
  ((ModuleCat.restrictScalars (algebraMap k A)).mapHomologicalComplex (.up ℤ)).obj K

/-- The multiplication by an element of the algebra on a complex of modules, as a cochain. -/
def scalarCochain (K : CochainComplex (ModuleCat.{u} A) ℤ) (a : A) :
    DGHom k 0 (restrictedComplex K) (restrictedComplex K) :=
  Cochain.ofHom (((ModuleCat.restrictScalars (algebraMap k A)).mapHomologicalComplex
    (.up ℤ)).map (a • 𝟙 K))

/-- The degree-zero scalar cochain acts by scalar multiplication in each degree. -/
theorem scalarCochain_v (K : CochainComplex (ModuleCat.{u} A) ℤ) (a : A) (p : ℤ) (x : K.X p) :
    ((scalarCochain K a : Cochain (restrictedComplex K) (restrictedComplex K) 0).v p p
      (add_zero p)).hom x = a • x := by
  unfold scalarCochain
  rw [Cochain.ofHom_v]
  rfl

/-- Degree-zero cochains on the restricted complex agree if they act alike in each degree. -/
private theorem scalarCochain_ext {K : CochainComplex (ModuleCat.{u} A) ℤ}
    {z w : DGHom k 0 (restrictedComplex K) (restrictedComplex K)}
    (h : ∀ (p : ℤ) (x : K.X p),
      ((z : Cochain (restrictedComplex K) (restrictedComplex K) 0).v p p (add_zero p)).hom x =
        ((w : Cochain (restrictedComplex K) (restrictedComplex K) 0).v p p (add_zero p)).hom x) :
    z = w := by
  refine Cochain.ext₀ (F := restrictedComplex K) (G := restrictedComplex K) _ _ fun p ↦ ?_
  ext x
  exact h p x

private theorem dgDifferential_scalarCochain (K : CochainComplex (ModuleCat.{u} A) ℤ) (a : A) :
    dgDifferential k 0 (scalarCochain K a) = 0 :=
  (dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _)

/-- The action of the algebra on a complex of modules, as a linear map to cochains. -/
def actionMap (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    A →ₗ[k] DGHom k 0 (restrictedComplex K) (restrictedComplex K) where
  toFun := scalarCochain K
  map_add' a b := by
    refine scalarCochain_ext fun p x ↦ ?_
    refine (scalarCochain_v K (a + b) p x).trans ((add_smul a b x).trans ?_)
    exact (congrArg₂ (· + ·) (scalarCochain_v K a p x) (scalarCochain_v K b p x)).symm
  map_smul' c a := by
    refine scalarCochain_ext fun p x ↦ ?_
    refine (scalarCochain_v K (c • a) p x).trans ?_
    rw [Algebra.smul_def, mul_smul]
    exact (congrArg (fun y : K.X p ↦ algebraMap k A c • y) (scalarCochain_v K a p x)).symm

private theorem actionMap_apply (K : CochainComplex (ModuleCat.{u} A) ℤ) (a : A) :
    actionMap K a = scalarCochain K a := rfl

/-- The degree-zero morphism of the opposite coefficient category given by an element of the
algebra. -/
def OrdinaryCoefficientSource.endoOp (C : OrdinaryCoefficientSource N A)
    (X Y : (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ) : A ≃ₗ[k] DGHom k 0 X Y :=
  C.degreeZero.symm

variable (C) in
/-- The action of homogeneous morphisms of the coefficient category on a complex of modules. -/
def complexModuleMap (K : CochainComplex (ModuleCat.{u} A) ℤ)
    {X Y : (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ} (n : ℤ) :
    DGHom k n X Y →ₗ[k] DGHom k n (restrictedComplex K) (restrictedComplex K) :=
  if h : n = 0 then h ▸ (actionMap K ∘ₗ (C.endoOp X Y).symm.toLinearMap) else 0

private theorem complexModuleMap_zero (K : CochainComplex (ModuleCat.{u} A) ℤ)
    {X Y : (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ} (f : DGHom k 0 X Y) :
    complexModuleMap C K 0 f = scalarCochain K ((C.endoOp X Y).symm f) := rfl

private theorem complexModuleMap_endoOp (K : CochainComplex (ModuleCat.{u} A) ℤ)
    {X Y : (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ} (a : A) :
    complexModuleMap C K 0 (C.endoOp X Y a) = scalarCochain K a := by
  rw [complexModuleMap_zero, LinearEquiv.symm_apply_apply]

private theorem dgHom_eq_zero (C : OrdinaryCoefficientSource N A)
    {X Y : (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ} {n : ℤ} (hn : n ≠ 0)
    (f : DGHom k n X Y) : f = 0 := by
  have := ModuleCat.subsingleton_of_isZero (C.otherDegrees n hn)
  exact Subsingleton.elim (α := (N.functor.obj (ordinaryAlgebras.obj A)).X.X n) f 0

variable (V : OrdinaryModuleSource C)

include V in
private theorem endoOp_one (X : (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ) :
    C.endoOp X X 1 = dgId k X :=
  V.endo_one.trans (dgId_op k (unitObject N A)).symm

include V in
private theorem endoOp_mul (X Y Z : (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ) (a b : A) :
    C.endoOp X Z (b * a) = dgComp k (C.endoOp X Y a) (C.endoOp Y Z b) (add_zero 0) := by
  refine (V.endo_mul b a).trans ?_
  have h := dgComp_op k (X := unitObject N A) (Y := unitObject N A) (Z := unitObject N A)
    (C.endo a) (C.endo b) (add_zero 0)
  rw [mul_zero, Int.negOnePow_zero, one_smul] at h
  exact h.symm

private theorem scalarCochain_one (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    scalarCochain K 1 = dgId k (restrictedComplex K) := by
  refine scalarCochain_ext fun p x ↦ (scalarCochain_v K 1 p x).trans ?_
  rw [one_smul, dgId_linearHomComplex, Cochain.ofHom_v]
  rfl

private theorem scalarCochain_mul (K : CochainComplex (ModuleCat.{u} A) ℤ) (a b : A) :
    scalarCochain K (b * a) = dgComp k (scalarCochain K a) (scalarCochain K b) (add_zero 0) := by
  refine scalarCochain_ext fun p x ↦ (scalarCochain_v K (b * a) p x).trans ?_
  rw [dgComp_v k _ _ (add_zero 0) p p p (add_zero p) (add_zero p), mul_zero, Int.negOnePow_zero,
    one_smul, mul_smul]
  refine ((scalarCochain_v K b p _).trans ?_).symm
  exact congrArg (fun y : K.X p ↦ b • y) (scalarCochain_v K a p x)

/-- The coefficient action on the restricted complex commutes with the differential. -/
theorem complexModuleMap_dgDifferential (K : CochainComplex (ModuleCat.{u} A) ℤ)
    {X Y : (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ} (n : ℤ) (f : DGHom k n X Y) :
    complexModuleMap C K (n + 1) (dgDifferential k n f) =
      dgDifferential k n (complexModuleMap C K n f) := by
  by_cases hn : n = 0
  · subst hn
    rw [dgHom_eq_zero C (by omega) (dgDifferential k 0 f), map_zero, complexModuleMap_zero,
      dgDifferential_scalarCochain]
  · rw [dgHom_eq_zero C hn f, map_zero, map_zero, map_zero, map_zero]

include V in
/-- An identity in the coefficient category acts by the identity on the restricted complex. -/
theorem complexModuleMap_dgId (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (X : (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ) :
    complexModuleMap C K 0 (dgId k X) = dgId k (restrictedComplex K) := by
  rw [← endoOp_one V, complexModuleMap_endoOp, scalarCochain_one]

include V in
/-- The action of the opposite coefficient category on the restricted complex preserves
composition of homogeneous morphisms. -/
theorem complexModuleMap_dgComp (K : CochainComplex (ModuleCat.{u} A) ℤ)
    {X Y Z : (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ} {p q n : ℤ} (f : DGHom k p X Y)
    (g : DGHom k q Y Z) (h : p + q = n) :
    complexModuleMap C K n (dgComp k f g h) =
      dgComp k (complexModuleMap C K p f) (complexModuleMap C K q g) h := by
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst hp hq
      obtain rfl : 0 = n := by omega
      obtain ⟨a, rfl⟩ := (C.endoOp X Y).surjective f
      obtain ⟨b, rfl⟩ := (C.endoOp Y Z).surjective g
      rw [← endoOp_mul V, complexModuleMap_endoOp, complexModuleMap_endoOp,
        complexModuleMap_endoOp, scalarCochain_mul]
    · rw [dgHom_eq_zero C hq g, dgComp_zero, map_zero, map_zero, dgComp_zero]
  · rw [dgHom_eq_zero C hp f, zero_dgComp, map_zero, map_zero, zero_dgComp]

/-- The DG module of a complex of `A`-modules. -/
def complexModule (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    RightModule k (coefficientCategory N (ordinaryAlgebras.obj A)) :=
  ⟨EnrichedFunctor.ofDGMap (C := (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ)
    (fun _ ↦ restrictedComplex K) (fun n ↦ complexModuleMap C K n)
    (complexModuleMap_dgDifferential K) (complexModuleMap_dgId V K) (complexModuleMap_dgComp V K)⟩

private theorem dgMap_complexModule (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (X Y : (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ) (a : A) :
    (complexModule V K).toEnrichedFunctor.dgMap 0 (C.endoOp X Y a) = scalarCochain K a :=
  (EnrichedFunctor.dgMap_ofDGMap (C := (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ)
    (fun _ ↦ restrictedComplex K) (fun n ↦ complexModuleMap C K n)
    (complexModuleMap_dgDifferential K) (complexModuleMap_dgId V K) (complexModuleMap_dgComp V K)
      0 _).trans (complexModuleMap_endoOp K a)

/-- The comparison of the complex of the DG module of a complex with the complex. -/
def toComplex (K : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ)
    (x : (V.functor.obj (complexModule V K)).X i) : K.X i :=
  V.toValue (complexModule V K) i x

/-- The comparison back to the original complex preserves scalar multiplication. -/
theorem toComplex_smul (K : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) (a : A)
    (x : (V.functor.obj (complexModule V K)).X i) :
    toComplex V K i (a • x) = a • toComplex V K i x := by
  refine (V.toValue_smul i a x).trans ?_
  exact (congrArg (fun z : Cochain (restrictedComplex K) (restrictedComplex K) 0 ↦
    (z.v i i (by omega)).hom (V.toValue (complexModule V K) i x))
      (dgMap_complexModule V K (op (unitObject N A)) (op (unitObject N A)) a)).trans
        (scalarCochain_v K a i _)

/-- The components of the comparison of a complex with the complex of its DG module. -/
def complexModuleEquiv (K : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) :
    (V.functor.obj (complexModule V K)).X i ≃ₗ[A] K.X i :=
  LinearEquiv.ofBijective
    { toFun := toComplex V K i
      map_add' := fun x y ↦ map_add (V.toValue (complexModule V K) i) x y
      map_smul' := toComplex_smul V K i }
    (V.toValue_bijective (complexModule V K) i)

/-- The complex of the DG module of a complex is the original complex. -/
def complexModuleIso (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    V.functor.obj (complexModule V K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ (complexModuleEquiv V K i).toModuleIso)
    fun i j _ ↦ by
      ext x
      exact (V.toValue_d (M := complexModule V K) i j x).symm

end Construction

end MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
