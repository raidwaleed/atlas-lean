/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGTestDiagram

/-!
# Scalar weights of an ordinary module

The scalar weight of a module, its pairing with the Hom diagram, and the scalar projection.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## Scalar weights for an ordinary module

Tensoring a representable with a coefficient module in degree zero gives a weight. Its cycles
at another test are finite sums of pure tensors with a *single* relation on the sum of the
differentials. There is no flatness requirement on the coefficient module.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Scalar

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open CochainComplex CochainComplex.HomComplex
open scoped TensorProduct

universe v u t

variable {k : Type v} [CommRing k] (E : ModuleCat.{v} k)

/- The functor tensoring with `E`. -/
def tensor : ModuleCat.{v} k ⥤ ModuleCat.{v} k where
  obj M := ModuleCat.of k (M ⊗[k] E)
  map f := ModuleCat.ofHom (f.hom.rTensor E)
  map_id M := by ext x y; rfl
  map_comp f g := by ext x y; rfl

/- Tensoring with `E` is additive. -/
instance tensorAdditive : (tensor E).Additive where
  map_add {X Y} f g := by
    exact congrArg ModuleCat.ofHom (LinearMap.rTensor_add E f.hom g.hom)

/- Tensoring with `E` is linear over `k`. -/
instance tensorLinear : (tensor E).Linear k where
  map_smul f c := by
    exact congrArg ModuleCat.ofHom (LinearMap.rTensor_smul E c f.hom)

/- The complex `X`, tensored with `E` in each degree. -/
abbrev term (X : Cochains k) := ((tensor E).mapHomologicalComplex (.up ℤ)).obj X

variable {X Y Z : Cochains k}

/- Tensoring a cochain with `E`. -/
def cochain (n : ℤ) : DGHom k n X Y →ₗ[k] DGHom k n (term E X) (term E Y) where
  toFun a := (a : Cochain X Y n).map (tensor E)
  map_add' a b := Cochain.map_add _ _ _
  map_smul' c a := by
    refine Cochain.ext _ _ fun p q e => ?_
    rw [Cochain.map_v, Cochain.smul_v, Functor.map_smul, RingHom.id_apply,
      Cochain.smul_v, Cochain.map_v]

/- Tensoring cochains with `E` commutes with the differential. -/
theorem cochain_d (n : ℤ) (a : DGHom k n X Y) :
    cochain E (n + 1) (dgDifferential k n a) = dgDifferential k n (cochain E n a) := by
  rw [dgDifferential_linearHomComplex, dgDifferential_linearHomComplex]
  exact (δ_map n (n + 1) a (tensor E)).symm

/- Tensoring the identity cochain with `E` gives the identity. -/
theorem cochain_id (X : Cochains k) : cochain E 0 (dgId k X) = dgId k (term E X) := by
  rw [dgId_linearHomComplex, dgId_linearHomComplex]
  change (Cochain.ofHom (𝟙 X)).map (tensor E) = _
  rw [Cochain.map_ofHom, CategoryTheory.Functor.map_id]

/- Tensoring cochains with `E` is compatible with composition. -/
theorem cochain_comp {p q n : ℤ} (a : DGHom k p X Y) (b : DGHom k q Y Z) (e : p + q = n) :
    cochain E n (dgComp k a b e) = dgComp k (cochain E p a) (cochain E q b) e := by
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, map_zsmul_unit]
  exact congrArg (fun z => (p * q).negOnePow • z) (Cochain.map_comp Z a b e (tensor E))

/- Tensoring with `E`, as a DG functor on complexes. -/
def extend : EnrichedFunctor (Cochains k) (Cochains k) (Cochains k) :=
  EnrichedFunctor.ofDGMap (term E) (fun {_ _} => cochain E) (cochain_d E) (cochain_id E)
    (cochain_comp E)

private theorem extend_map {n : ℤ} (a : DGHom k n X Y) :
    (extend E).dgMap n a = cochain E n a :=
  EnrichedFunctor.dgMap_ofDGMap (term E) (fun {_ _} => cochain E) (cochain_d E) (cochain_id E)
    (cochain_comp E) _ _

variable {W : DGCat k} (j : W)

/- The module represented by `j`, tensored with `E`. -/
abbrev weight : RightModule k W := ⟨(dgRepresentable k j).comp (Cochains k) (extend E)⟩

/- Maps from the module represented by `i` to the weight are `DGHom k n i j ⊗[k] E`. -/
def value (i : W) (n : ℤ) : DGHom k n (rep i) (weight E j) ≃ₗ[k] (DGHom k n i j ⊗[k] E) :=
  dgRepresentableHomEquiv k i (weight E j).toEnrichedFunctor n

/- The map `value E j i` commutes with the differentials. -/
theorem value_d (i : W) {n : ℤ} (a : DGHom k n (rep i) (weight E j)) :
    value E j i (n + 1) (dgDifferential k n a) =
      (dgDifferential k (X := i) (Y := j) n).rTensor E (value E j i n a) :=
  dgRepresentableHomEquiv_dgDifferential k i (weight E j).toEnrichedFunctor a

private theorem finite_cycle (i : W) {n : ℤ} (a : DGHom k n (rep i) (weight E j))
    (ha : dgDifferential k n a = 0) :
    ∃ (l : ℕ) (x : Fin l → DGHom k n i j) (b : Fin l → E),
      value E j i n a = ∑ z, x z ⊗ₜ[k] b z ∧ ∑ z, dgDifferential k n (x z) ⊗ₜ[k] b z = 0 := by
  obtain ⟨l, x, b, h⟩ := TensorProduct.exists_sum_tmul_eq (value E j i n a)
  refine ⟨l, x, b, h, ?_⟩
  have hd := value_d E j i a
  rw [ha, map_zero, h, map_sum] at hd
  exact hd.symm

/- The weight `weight E j` has small terms if `E` and the morphisms `r i ⟶ j` are small. -/
theorem small {I : Type t} (r : I → W) [Small.{t} E] (h : ∀ i n, Small.{t} (DGHom k n (r i) j)) :
    SmallTerms r (weight E j) := by
  intro i n
  have := h i n
  have hs : Small.{t} (DGHom k n (r i) j ⊗[k] E) := by
    refine small_of_surjective (α := Σ l : ℕ, (Fin l → DGHom k n (r i) j) × (Fin l → E))
      (f := fun p => ∑ z, p.2.1 z ⊗ₜ[k] p.2.2 z) fun x => ?_
    obtain ⟨l, a, b, he⟩ := TensorProduct.exists_sum_tmul_eq x
    exact ⟨⟨l, a, b⟩, he.symm⟩
  exact small_of_injective (value E j (r i) n).injective

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Scalar

end

/-!
## Mapping a scalar weight to the Hom diagram

A linear family of cocycles out of a test gives a map from its scalar weight to the module
of Homs into the target. At degree `n`, a pure tensor acts by composing the test cochain
with the specified cocycle.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Scalar

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.DGPerfectExtension (realization)
open CochainComplex CochainComplex.HomComplex
open scoped TensorProduct

universe v u t

variable {k : Type v} [CommRing k] {E : ModuleCat.{v} k} {W : DGCat k}
    {C : Type u} [DGCategory k C] (V : EnrichedFunctor (Cochains k) W C) {j : W} {Y : C}
    (b : E →ₗ[k] DGHom k 0 (V.obj j) Y) (hb : ∀ x, dgDifferential k 0 (b x) = 0)

/- The map sending `a ⊗ x` to the composite of `V.dgMap n a` and `b x`. -/
def pairing (i : W) (n : ℤ) : (DGHom k n i j ⊗[k] E) →ₗ[k] DGHom k n (V.obj i) Y :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun x => dgComp k (V.dgMap n a) (b x) (add_zero n)
          map_add' := by intros; rw [map_add, dgComp_add]
          map_smul' := by intros; rw [map_smul, dgComp_smul, RingHom.id_apply] }
      map_add' := by
        intro a a'; ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_dgComp]
      map_smul' := by
        intro c a; ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_dgComp,
          RingHom.id_apply] }

/- The pairing sends `a ⊗ x` to the composite of `V.dgMap n a` and `b x`. -/
theorem pairing_tmul (i : W) {n : ℤ} (a : DGHom k n i j) (x : E) :
    pairing V b i n (a ⊗ₜ[k] x) = dgComp k (V.dgMap n a) (b x) (add_zero n) := rfl

include hb in
private theorem pairing_d (i : W) (n : ℤ) (a : DGHom k n i j ⊗[k] E) :
    dgDifferential k n (pairing V b i n a) =
      pairing V b i (n + 1) ((dgDifferential k (X := i) (Y := j) n).rTensor E a) := by
  induction a using TensorProduct.inductionOn with
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul a x =>
    rw [LinearMap.rTensor_tmul, pairing_tmul, pairing_tmul, dgDifferential_dgComp, hb,
      dgComp_zero, smul_zero, add_zero, V.dgMap_dgDifferential]

/- The maps `pairing V b i n`, as a chain map. -/
def pairingMap (hb : ∀ x, dgDifferential k 0 (b x) = 0) (i : W) : (weight E j).toEnrichedFunctor.obj
    (op i) ⟶
    (realization V Y).toEnrichedFunctor.obj (op i) where
  f n := ModuleCat.ofHom (pairing V b i n)
  comm' n m h := by
    obtain rfl : m = n + 1 := h.symm
    ext a
    exact pairing_d V b hb i n a

private theorem weight_apply {i i' : W} {p : ℤ} (a : DGHom k p i' i) (n m : ℤ) (e : n + p = m)
    (z : DGHom k n i j) (x : E) :
    (((weight E j).toEnrichedFunctor.dgMap p (X := op i) (Y := op i') a :
      Cochain _ _ p).v n m e).hom
      (z ⊗ₜ[k] x) = dgComp k a z (by omega : p + n = m) ⊗ₜ[k] x := by
  change (((((dgRepresentable k j).comp (Cochains k) (extend E)).dgMap p
    (X := op i) (Y := op i') a) : Cochain _ _ p).v n m e).hom _ = _
  rw [EnrichedFunctor.comp_dgMap, extend_map, dgRepresentable_dgMap]
  change (((dgPrecomp k j p a).v n m e).hom.rTensor E) (z ⊗ₜ[k] x) = _
  rw [LinearMap.rTensor_tmul, dgPrecomp_v]

include hb in
private theorem pairing_natural {i i' : W} (p : ℤ) (a : DGHom k p i' i) :
    dgComp k ((weight E j).toEnrichedFunctor.dgMap p (X := op i) (Y := op i') a)
      (Cochain.ofHom (pairingMap V b hb i') : DGHom k 0 _ _) (add_zero p) =
    dgComp k (Cochain.ofHom (pairingMap V b hb i) : DGHom k 0 _ _)
      ((realization V Y).toEnrichedFunctor.dgMap p (X := op i) (Y := op i') a) (zero_add p) := by
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, zero_mul, mul_zero, Int.negOnePow_zero,
    one_smul, one_smul]
  refine Cochain.ext _ _ fun n m e => ?_
  rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.ofHom_v]
  ext x
  change DGHom k n i j ⊗[k] E at x
  induction x using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul z w =>
    change pairing V b i' m
      ((((weight E j).toEnrichedFunctor.dgMap p (X := op i) (Y := op i') a :
        Cochain _ _ p).v n m e).hom
        (z ⊗ₜ[k] w)) = (((realization V Y).toEnrichedFunctor.dgMap p
          (X := op i) (Y := op i') a : Cochain _ _ p).v n m e).hom (pairing V b i n (z ⊗ₜ[k] w))
    rw [weight_apply, pairing_tmul, pairing_tmul, Diagram.acts]
    erw [dgPrecomp_v, V.dgMap_dgComp, dgComp_assoc k _ _ _ _ (add_zero n) (by omega)]

/- The maps `pairingMap V b hb`, as a morphism of DG modules. -/
def project (hb : ∀ x, dgDifferential k 0 (b x) = 0) :
    DGHom k 0 (weight E j) (realization V Y) :=
  (DGFunctor.dgHomEquiv k _ _ 0).symm
    ⟨fun i => Cochain.ofHom (pairingMap V b hb i.unop), by
      rw [DGFunctor.mem_natTransSubmodule, DGFunctor.isNatural_def]
      intro i i' p m a h h'
      obtain rfl : m = p := by omega
      rw [mul_zero, Int.negOnePow_zero, one_smul]
      exact pairing_natural V b hb (i := i.unop) (i' := i'.unop) _ a⟩

include hb

private theorem project_app (i : W) : DGFunctor.dgApp k 0 (op i) (project V b hb) =
    Cochain.ofHom (pairingMap V b hb i) := DGFunctor.dgApp_dgHomEquiv_symm_apply k _ _

/- The morphism `project V b hb` is closed. -/
theorem project_closed : dgDifferential k 0 (project V b hb) = 0 := by
  apply DGFunctor.dgHom_ext k
  rintro ⟨i⟩
  rw [map_zero, DGFunctor.dgApp_dgDifferential, project_app, dgDifferential_linearHomComplex]
  exact δ_ofHom _

private theorem project_value (i : W) {n : ℤ} (x : DGHom k n (rep i) (weight E j)) :
    dgRepresentableHomEquiv k i (realization V Y).toEnrichedFunctor n
      (dgComp k x (project V b hb) (add_zero n)) = pairing V b i n (value E j i n x) := by
  rw [dgRepresentableHomEquiv_apply, DGFunctor.dgApp_dgComp, project_app,
    dgComp_v k _ _ _ 0 n n (zero_add n) (add_zero n), mul_zero, Int.negOnePow_zero,
    one_smul, Cochain.ofHom_v]
  exact congrArg (pairing V b i n) (dgRepresentableHomEquiv_apply k i
    (weight E j).toEnrichedFunctor x).symm

private theorem project_tests {I : Type t} (r : I → W) (i : I) {n : ℤ}
    (x : DGHom k n (rep (r i)) (weight E j)) :
    (Diagram.tests V r).ev i Y n (dgComp k x (project V b hb) (add_zero n)) =
      pairing V b (r i) n (value E j (r i) n x) := by
  simp only [Tests.ev, Diagram.tests, testsOfValues, Iso.trans_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply, eqToIso.hom, eqToHom_refl,
    HomologicalComplex.id_f, ModuleCat.hom_id]
  rw [dgRepresentableHomIso_hom_f_apply]
  exact project_value V b hb (r i) x

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Scalar

end

/-!
## Scalar projection and finite representatives

Apply a family of cycles to a resolution of the scalar weight. If the resulting projection
admits a section after localising, every derived map from a test to its target is represented
by a finite tensor cycle. Only the source test is used in this conclusion.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Scalar

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleAdjoint
open CochainComplex CochainComplex.HomComplex
open scoped TensorProduct

universe v u t
attribute [local instance] HasDerivedCategory.standard

variable {k : Type v} [CommRing k] {E : ModuleCat.{v} k} {W : DGCat k}
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {V : EnrichedFunctor (Cochains k) W (CochainComplex A ℤ)} {j : W}
    {I : Type t} {r : I → W} {Y Z : CochainComplex A ℤ}
    (b : E →ₗ[k] DGHom k 0 (V.obj j) Y) (hb : ∀ x, dgDifferential k 0 (b x) = 0)
    {M : RightModule k W} (K : Weighted (Diagram.tests V r) M Z)
    (q : DGHom k 0 M (weight E j)) (hq : dgDifferential k 0 q = 0)

/- The map to `Y` that evaluates the weighted colimit on `project V b hb`. -/
def projection : Z ⟶ Y :=
  (closedCochainCone (K.eval (g := Y) (dgComp k q (project V b hb) (add_zero 0)))
    (K.eval_closed (DGExt.dgComp_closed hq (project_closed V b hb) _))).1

/- The projection restricts along the universal map to the pairing with `b`. -/
theorem proj_legs (i : I) {n : ℤ} (x : DGHom k n (rep (r i)) M) :
    dgComp k (K.leg i n x) (Cochain.ofHom (projection b hb K q hq) : DGHom k 0 Z Y) (add_zero n) =
      pairing V b (r i) n (value E j (r i) n (dgComp k x q (add_zero n))) := by
  let w := dgComp k q (project V b hb) (add_zero 0)
  have hw : dgDifferential k 0 w = 0 := DGExt.dgComp_closed hq (project_closed V b hb) _
  have he : (Cochain.ofHom (projection b hb K q hq) : DGHom k 0 Z Y) = K.eval (g := Y) w :=
    Cocycle.cochain_ofHom_homOf_eq_coe (Cocycle.mk _ 1 (by omega)
      ((dgDifferential_linearHomComplex k 0 _).symm.trans (K.eval_closed (g := Y) hw)))
  rw [he, K.leg_eval]
  unfold w
  rw [← dgComp_assoc k x q _ (add_zero n) _ (by omega)]
  exact project_tests V b hb r i _

include hb hq in
/- If the projection splits, each class from `V.obj (r i)` to `Y` is a finite sum of pairings. -/
theorem span_of_split (hK : K.Exact)
    (hs : ∃ s, s ≫ DerivedCategory.Q.map (projection b hb K q hq) = 𝟙 (DerivedCategory.Q.obj Y))
    (i : I) (n : ℤ) (y : DerivedCategory.Q.obj (V.obj (r i)) ⟶ (DerivedCategory.Q.obj Y)⟦n⟧) :
    ∃ (l : ℕ) (a : Fin l → DGHom k n (r i) j) (c : Fin l → E),
      ∑ z, dgDifferential k n (a z) ⊗ₜ[k] c z = 0 ∧
      ∃ h, derivedMap k (V.obj (r i)) Y n
        (DGExt.mk (∑ z, dgComp k (V.dgMap n (a z)) (b (c z)) (add_zero n)) h) = y := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨u, hu⟩ := hK.legD_surj i n (y ≫ s⟦n⟧')
  let e := projection b hb K q hq
  have he : asDerived ((K.legH i n u).comp (homClass k e) (add_zero n)) = y := by
    rw [asDerived_post, K.asDerived_legH, hu, Category.assoc, ← Functor.map_comp, hs,
      CategoryTheory.Functor.map_id, Category.comp_id]
  obtain ⟨x, hx, rfl⟩ := u.exists_rep
  obtain ⟨l, a, c, h, hd⟩ := finite_cycle E j (r i) (dgComp k x q (add_zero n))
    (DGExt.dgComp_closed hx hq _)
  refine ⟨l, a, c, hd, ?_⟩
  have hf := proj_legs b hb K q hq i x
  rw [h, map_sum] at hf
  simp only [pairing_tmul] at hf
  rw [← hf]
  have h0 : dgDifferential k n (K.leg i n x) = 0 := by rw [K.d_leg, hx, K.leg_zero]
  have h1 : dgDifferential k 0 (X := Z) (Y := Y) (Cochain.ofHom e) = 0 := by
    rw [dgDifferential_linearHomComplex, δ_ofHom]
  refine ⟨DGExt.dgComp_closed h0 h1 _, ?_⟩
  change asDerived ((DGExt.mk (K.leg i n x) h0).comp (homClass k e) (add_zero n)) = y at he
  rw [homClass, DGExt.mk_comp_mk] at he
  exact he

section Resolution

variable (V : EnrichedFunctor (Cochains k) W (CochainComplex A ℤ)) (r : I → W)
    (E : ModuleCat.{v} k) (j : W)

/- A projective weight over the scalar weight, inducing isomorphisms at the given indices. -/
structure Resolution where
  /- The resolving module. -/
  module : RightModule k W
  /- The underlying complex of the weighted colimit. -/
  complex : CochainComplex A ℤ
  /- The weighted colimit over the resolving module. -/
  colimit : Weighted (Diagram.tests V r) module complex
  /- The resolving module satisfies `KProj`. -/
  proj : KProj (R := k) (Reps r) module
  /- The map from the resolving module to the weight. -/
  map : DGHom k 0 module (weight E j)
  /- The map to the weight is closed. -/
  closed : dgDifferential k 0 map = 0
  /- The map to the weight is bijective on classes from the `rep (r i)`. -/
  iso : ∀ i n, Function.Bijective (fun a : DGExt k n (rep (r i)) module =>
    a.comp (DGExt.mk map closed) (add_zero n))

/- Under smallness and compactness, `weight E j` has a resolution with exact colimit. -/
theorem exists_resolution [HasColimitsOfSize.{t, t} A]
    [∀ J : Type t, HasColimitsOfShape (Discrete J) (ModuleCat.{v} k)]
    (hs : ∀ i, SmallTerms r (rep (r i)))
    (ht : ∀ i, ((Diagram.tests V r).repWeighted (Diagram.dense V r) i).Exact)
    (hc : CompactOnDiagrams (Diagram.tests V r)) (hm : SmallTerms r (weight E j)) :
    ∃ R : Resolution V r E j, R.colimit.Exact := by
  obtain ⟨N, Z, L, q, hL, hp, hq⟩ := exists_resolved_weight (Diagram.tests V r)
    (Diagram.dense V r) hs ht hc hm
  obtain ⟨a, ha, rfl⟩ := q.exists_rep
  exact ⟨⟨N, Z, L, hp, a, ha, hq⟩, hL⟩

end Resolution

/- The projection from the resolution to `Y` splits in the derived category. -/
def SplitOn (R : Resolution V r E j) : Prop :=
  ∃ s, s ≫ DerivedCategory.Q.map (projection b hb R.colimit R.map R.closed) =
    𝟙 (DerivedCategory.Q.obj Y)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Scalar

end
