/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCopowerHom
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCopowerLocalization
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGScalarFactor

/-!
# Coefficient copowers and quasi-isomorphisms

Copowers of single terms, degreewise split sequences, and invariance under quasi-isomorphisms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## Quasi-isomorphism invariance of coefficient copowers

For a K-projective weight, a quasi-isomorphism of the objects being tensored induces a
quasi-isomorphism of their copowers, provided maps to injectives detect zero objects.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open CochainComplex CochainComplex.HomComplex

universe u v
attribute [local instance] HasDerivedCategory.standard

variable {k : Type v} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {P : Cochains k} {X X' Z Z' Y : CochainComplex A ℤ}
    (L : Copower P X Z) (L' : Copower P X' Z') (f : X ⟶ X')

/- The map of copowers induced by a map `f`. -/
def transport : Z ⟶ Z' := L.descMap (L'.universal ≫ preMap k f Z')

private theorem leg_transport (p : ℤ) (x : P.X p) :
    dgComp k (L.leg p x) (Cochain.ofHom (L.transport L' f) : DGHom k 0 Z Z') (add_zero p) =
      dgComp k (Cochain.ofHom f : DGHom k 0 X X') (L'.leg p x) (zero_add p) := by
  rw [transport, leg_descMap]
  exact preMap_apply f p (L'.leg p x)

private theorem curry_transport {n : ℤ} (z : DGHom k n Z' Y) :
    L.curry Y n (dgComp k (Cochain.ofHom (L.transport L' f) : DGHom k 0 Z Z') z (zero_add n)) =
    dgComp k (L'.curry Y n z) (Cochain.ofHom (preMap k f Y) :
      DGHom k 0 (dgHomComplex k X' Y) (dgHomComplex k X Y)) (add_zero n) := by
  refine Cochain.ext _ _ fun i j he => ?_
  ext x
  rw [curry_v, dgComp_linearHomComplex k (L'.curry Y n z), mul_zero, Int.negOnePow_zero, one_smul,
    Cochain.comp_zero_cochain_v, Cochain.ofHom_v, ModuleCat.hom_comp, LinearMap.comp_apply,
    curry_v, map_zsmul_unit, preMap_apply]
  rw [← dgComp_assoc k _ _ _ (add_zero i) (zero_add n) (by omega : i + 0 + n = j),
    leg_transport, dgComp_assoc k _ _ _ (zero_add i) he (by omega : 0 + i + n = j)]

private theorem classes_transport {n : ℤ} (z : DGExt k n Z' Y) :
    L.isoClass Y n (pre k (L.transport L' f) n Y z) =
      (L'.isoClass Y n z).comp (homClass k (preMap k f Y)) (add_zero n) := by
  obtain ⟨a, ha, rfl⟩ := z.exists_rep
  rw [pre, DGExt.compLeft_apply, homClass, DGExt.mk_comp_mk]
  change DGExt.mk (L.curry Y n _) _ = (DGExt.mk (L'.curry Y n a) _).comp _ _
  rw [homClass, DGExt.mk_comp_mk]
  congr 1
  exact L.curry_transport L' f a

private theorem isoClass_bijective (Y : CochainComplex A ℤ) (n : ℤ) :
    Function.Bijective (L.isoClass Y n) := by
  refine ⟨L.isoClass_injective Y n, ?_⟩
  intro z
  obtain ⟨a, ha, rfl⟩ := z.exists_rep
  obtain ⟨b, rfl⟩ := (L.curry_bijective Y n).2 a
  have hb : dgDifferential k n b = 0 := by
    apply (L.curry_bijective Y (n + 1)).1
    rw [← curry_d, ha, map_zero]
  exact ⟨DGExt.mk b hb, rfl⟩

private theorem transport_quasiIso [CochainComplex.IsKProjective P] (h : InjectivesDetect A)
    [QuasiIso f] : QuasiIso (L.transport L' f) := by
  apply quasiIso_of_tests k h
  intro T hT n
  have hi := preMap_quasiIso (k := k) f T
  apply (Function.Bijective.of_comp_iff' (L.isoClass_bijective T n) _).1
  have e : L.isoClass T n ∘ pre k (L.transport L' f) n T =
      (fun z : DGExt k n P (dgHomComplex k X' T) =>
        z.comp (homClass k (preMap k f T)) (add_zero n)) ∘ L'.isoClass T n :=
    funext fun z => L.classes_transport L' f z
  rw [e]
  exact (post_bijective (preMap k f T) n).comp (L'.isoClass_bijective T n)

/- Composing `L.transport L' f` with a map out of `L'` precomposes its components with `f`. -/
theorem transport_desc (a : P ⟶ dgHomComplex k X' Y) :
    L.transport L' f ≫ L'.descMap a = L.descMap (a ≫ preMap k f Y) := by
  apply L.descMap_ext
  intro i x
  have e : (Cochain.ofHom (L.transport L' f ≫ L'.descMap a) : DGHom k 0 Z Y) =
      dgComp k (X := Z) (Y := Z') (Z := Y) (p := 0) (q := 0)
        (Cochain.ofHom (L.transport L' f) : DGHom k 0 Z Z')
        (Cochain.ofHom (L'.descMap a) : DGHom k 0 Z' Y) (add_zero 0) := by
    rw [dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul, Cochain.ofHom_comp]
  rw [e, ← dgComp_assoc k _ _ _ (add_zero i) _ (by omega : i + 0 + 0 = i), leg_transport,
    dgComp_assoc k _ _ _ (zero_add i) (add_zero i) (by omega : 0 + i + 0 = i), leg_descMap]
  exact (preMap_apply f i ((a.f i).hom x)).symm

/- Replacing `X` along a quasi-isomorphism does not affect whether `descMap` is one. -/
theorem quasiIso_desc_iff [CochainComplex.IsKProjective P] (h : InjectivesDetect A)
    [QuasiIso f] (a : P ⟶ dgHomComplex k X' Y) :
    QuasiIso (L.descMap (a ≫ preMap k f Y)) ↔ QuasiIso (L'.descMap a) := by
  have := L.transport_quasiIso L' f h
  rw [← L.transport_desc L' f, quasiIso_iff_comp_left]

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

end

/-!
## Copowers of objects concentrated in a single degree

For a complex concentrated in degree `i`, evaluation at `i` of the graded legs identifies
each term of its copower with an ordinary linear copower. These identifications commute
with the differentials of the coefficient complex, without any choice of graded splitting.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open CochainComplex CochainComplex.HomComplex HomologicalComplex

universe u v

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    {P : Cochains k} {X : C} {i : ℤ} {Z Y : CochainComplex C ℤ}
    (L : Copower P ((single C (.up ℤ) i).obj X) Z)

local notation "T" => Functor.obj (single C (ComplexShape.up ℤ) i) X
local notation "b" => singleObjXSelf (ComplexShape.up ℤ) i X

private def singleLeg (p j : ℤ) (e : i + p = j) : P.X p →ₗ[k] (X ⟶ Z.X j) where
  toFun x := (b).inv ≫ (L.leg p x : Cochain T Z p).v i j e
  map_add' x y := by rw [map_add, Cochain.add_v, Preadditive.comp_add]
  map_smul' r x := by rw [map_smul, Cochain.smul_v, Linear.comp_smul]; rfl

private theorem singleLeg_descMap (a : P ⟶ dgHomComplex k T Y) (p j : ℤ) (e : i + p = j)
    (x : P.X p) :
    L.singleLeg p j e x ≫ (L.descMap a).f j =
      (b).inv ≫ ((a.f p).hom x : Cochain T Y p).v i j e := by
  change ((b).inv ≫ _) ≫ _ = _
  rw [Category.assoc, ← L.leg_descMap, dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero,
    one_smul, Cochain.comp_zero_cochain_v, Cochain.ofHom_v]

private def intoSingle {W : C} {p j : ℤ} (h : i + p = j) (f : P.X p →ₗ[k] (X ⟶ W)) :
    P.X p →ₗ[k] DGHom k (p + 0) T ((single C (.up ℤ) j).obj W) where
  toFun x := Cochain.single (K := T) (L := (single C (.up ℤ) j).obj W) (p := i) (q := j)
    ((b).hom ≫ f x ≫ (singleObjXSelf (.up ℤ) j W).inv) _
  map_add' x y := by
    refine Cochain.ext _ _ fun l m e => ?_
    by_cases hl : l = i
    · subst l
      obtain rfl : m = j := by omega
      rw [Cochain.add_v, Cochain.single_v, Cochain.single_v, Cochain.single_v, map_add,
        Preadditive.add_comp, Preadditive.comp_add]
    · exact (isZero_single_obj_X (.up ℤ) i X l hl).eq_of_src _ _
  map_smul' r x := by
    refine Cochain.ext _ _ fun l m e => ?_
    by_cases hl : l = i
    · subst l
      obtain rfl : m = j := by omega
      rw [Cochain.smul_v, Cochain.single_v, Cochain.single_v, map_smul, Linear.smul_comp,
        Linear.comp_smul, RingHom.id_apply]
    · exact (isZero_single_obj_X (.up ℤ) i X l hl).eq_of_src _ _

private theorem singleLeg_ext (p j : ℤ) (e : i + p = j) {W : C} {f g : Z.X j ⟶ W}
    (h : ∀ x, L.singleLeg p j e x ≫ f = L.singleLeg p j e x ≫ g) : f = g := by
  let R := (single C (.up ℤ) j).obj W
  let a (t : Z.X j ⟶ W) := Cochain.single (K := Z) (L := R) (p := j) (q := j)
    (t ≫ (singleObjXSelf (.up ℤ) j W).inv) 0
  have he : a f = a g := by
    refine L.ext (n := 0) (Y := R) fun q x => ?_
    rw [dgComp_linearHomComplex, dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero,
      one_smul, one_smul]
    refine Cochain.ext _ _ fun l m hl => ?_
    by_cases hl' : l = i
    · subst l
      by_cases hm : m = j
      · cases hm.symm
        obtain rfl : q = p := by omega
        have hx := h x
        change ((b).inv ≫ _) ≫ f = ((b).inv ≫ _) ≫ g at hx
        rw [Category.assoc, Category.assoc, cancel_epi] at hx
        unfold a
        rw [Cochain.comp_v _ _ _ i j j e (add_zero _), Cochain.comp_v _ _ _ i j j e (add_zero _),
          Cochain.single_v, Cochain.single_v, ← Category.assoc, ← Category.assoc, hx]
      · exact (isZero_single_obj_X (.up ℤ) j W m hm).eq_of_tgt _ _
    · exact (isZero_single_obj_X (.up ℤ) i X l hl').eq_of_src _ _
  have h' := congrArg (fun z : Cochain Z R 0 => z.v j j (add_zero _)) he
  unfold a at h'
  rw [Cochain.single_v, Cochain.single_v, cancel_mono] at h'
  exact h'

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

end

/-!
## Changing the coefficients of a copower of a single term

If maps from `X` to injectives are injective scalar modules, a quasi-isomorphism of coefficient
complexes induces a quasi-isomorphism of their copowers with `X` placed in any degree. It
suffices to test the comparison by single injectives, so no unbounded resolution is needed.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open CochainComplex CochainComplex.HomComplex HomologicalComplex

universe u v
attribute [local instance] HasDerivedCategory.standard

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    {P Q : Cochains k} {V Z W Y : CochainComplex C ℤ}
    (L : Copower P V Z) (M : Copower Q V W) (a : P ⟶ Q)

private def changeCoeff : Z ⟶ W := L.descMap (a ≫ M.universal)

private theorem leg_changeCoeff (p : ℤ) (x : P.X p) :
    dgComp k (L.leg p x) (Cochain.ofHom (L.changeCoeff M a) : DGHom k 0 Z W) (add_zero p) =
      M.leg p ((a.f p).hom x) := L.leg_descMap _ p x

private theorem changeCoeff_desc (b : Q ⟶ dgHomComplex k V Y) :
    L.changeCoeff M a ≫ M.descMap b = L.descMap (a ≫ b) := by
  apply L.descMap_ext
  intro p x
  rw [dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul, Cochain.ofHom_comp,
    ← Cochain.comp_assoc _ _ _ (add_zero p) (zero_add 0) (by omega)]
  have e := L.leg_changeCoeff M a p x
  rw [dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul] at e
  rw [e]
  have h := M.leg_descMap b p ((a.f p).hom x)
  rw [dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul] at h
  exact h

private theorem curry_changeCoeff {n : ℤ} (z : DGHom k n W Y) :
    L.curry Y n (dgComp k (Cochain.ofHom (L.changeCoeff M a) : DGHom k 0 Z W) z (zero_add n)) =
      dgComp k (Cochain.ofHom a : DGHom k 0 P Q) (M.curry Y n z) (zero_add n) := by
  refine Cochain.ext _ _ fun i j he => ?_
  ext x
  rw [curry_v, dgComp_linearHomComplex k (Cochain.ofHom a : DGHom k 0 P Q), zero_mul,
    Int.negOnePow_zero, one_smul, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    ModuleCat.hom_comp, LinearMap.comp_apply, curry_v,
    ← dgComp_assoc k _ _ _ (add_zero i) (zero_add n) (by omega : i + 0 + n = j),
    leg_changeCoeff]

private theorem classes_changeCoeff {n : ℤ} (z : DGExt k n W Y) :
    L.isoClass Y n (pre k (L.changeCoeff M a) n Y z) =
      pre k a n (dgHomComplex k V Y) (M.isoClass Y n z) := by
  obtain ⟨t, ht, rfl⟩ := z.exists_rep
  rw [pre, pre, DGExt.compLeft_apply, DGExt.compLeft_apply, homClass, homClass, DGExt.mk_comp_mk]
  change DGExt.mk (L.curry Y n _) _ = (DGExt.mk _ _).comp (DGExt.mk (M.curry Y n t) _) _
  rw [DGExt.mk_comp_mk]
  congr 1
  exact L.curry_changeCoeff M a t

private theorem pre_changeCoeff [QuasiIso a] (Y : CochainComplex C ℤ)
    [CochainComplex.IsKInjective (dgHomComplex k V Y)] (n : ℤ) :
    Function.Bijective (pre k (L.changeCoeff M a) n Y) := by
  apply (Function.Bijective.of_comp_iff' (L.isoClass_bijective Y n) _).1
  have e : L.isoClass Y n ∘ pre k (L.changeCoeff M a) n Y =
      pre k a n (dgHomComplex k V Y) ∘ M.isoClass Y n := funext (L.classes_changeCoeff M a)
  rw [e]
  exact (pre_bijective a n).comp (M.isoClass_bijective Y n)

section Single

variable (k) (X I : C) (i j : ℤ)

local notation "T" => Functor.obj (single C (ComplexShape.up ℤ) i) X
local notation "U" => Functor.obj (single C (ComplexShape.up ℤ) j) I

private def readHom : (dgHomComplex k T U).X (j - i) ⟶ ModuleCat.of k (X ⟶ I) :=
  ModuleCat.ofHom
    { toFun := fun z => (singleObjXSelf (.up ℤ) i X).inv ≫
        (z : Cochain T U (j - i)).v i j (by omega) ≫ (singleObjXSelf (.up ℤ) j I).hom
      map_add' := by intro x y; rw [Cochain.add_v, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := by intro r x; rw [Cochain.smul_v, Linear.smul_comp, Linear.comp_smul]; rfl }

private theorem readHom_iso : IsIso (readHom k X I i j) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y h
    change (singleObjXSelf (.up ℤ) i X).inv ≫ (x : Cochain T U (j - i)).v i j (by omega) ≫
        (singleObjXSelf (.up ℤ) j I).hom = (singleObjXSelf (.up ℤ) i X).inv ≫
        (y : Cochain T U (j - i)).v i j (by omega) ≫ (singleObjXSelf (.up ℤ) j I).hom at h
    rw [cancel_epi, cancel_mono] at h
    refine Cochain.ext _ _ fun p q e => ?_
    by_cases hp : p = i
    · subst p
      have eq : j = q := by omega
      cases eq
      exact h
    · exact (isZero_single_obj_X (.up ℤ) i X p hp).eq_of_src _ _
  · intro f
    let z : Cochain T U (j - i) := Cochain.single (K := T) (L := U) (p := i) (q := j)
      ((singleObjXSelf (.up ℤ) i X).hom ≫ (show X ⟶ I from f) ≫ (singleObjXSelf (.up ℤ) j I).inv) _
    refine ⟨z, ?_⟩
    change (singleObjXSelf (.up ℤ) i X).inv ≫ z.v i j (by omega) ≫
      (singleObjXSelf (.up ℤ) j I).hom = f
    unfold z
    rw [Cochain.single_v, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]

private theorem hom_vanish (n : ℤ) (hn : n ≠ j - i) : IsZero ((dgHomComplex k T U).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine Cochain.ext _ _ fun p q e => ?_
  by_cases hp : p = i
  · exact (isZero_single_obj_X (.up ℤ) j I q (by omega)).eq_of_tgt _ _
  · exact (isZero_single_obj_X (.up ℤ) i X p hp).eq_of_src _ _

private theorem singleHom_injective (h : Injective (ModuleCat.of k (X ⟶ I))) :
    CochainComplex.IsKInjective (dgHomComplex k T U) := by
  have hl : CochainComplex.IsStrictlyGE (dgHomComplex k T U) (j - i) :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn => hom_vanish k X I i j n (by omega)
  have hi (n : ℤ) : Injective ((dgHomComplex k T U).X n) := by
    by_cases e : n = j - i
    · subst n
      have := readHom_iso k X I i j
      exact Injective.of_iso (asIso (readHom k X I i j)).symm h
    · exact (hom_vanish k X I i j n e).injective
  exact CochainComplex.isKInjective_of_injective _ (j - i)

variable {k X i} (B : Copower P ((single C (.up ℤ) i).obj X) Z)
    (D : Copower Q ((single C (.up ℤ) i).obj X) W)

private theorem changeCoeff_quasiIso [QuasiIso a] (hC : InjectivesDetect C)
    (hx : ∀ (I : C) [Injective I], Injective (ModuleCat.of k (X ⟶ I))) :
    QuasiIso (B.changeCoeff D a) := by
  apply quasiIso_of_single_tests k hC
  intro j I hI n
  have := singleHom_injective k X I i j (hx I)
  exact B.pre_changeCoeff D a _ n

end Single

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

end

/-!
## Recognising a single-term copower

The comparison with a complex supported in degree `i` can be checked in that degree by
mapping into injectives. For a flat object the same check suffices when the module of
coefficients is replaced by any quasi-isomorphic complex.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open CochainComplex CochainComplex.HomComplex HomologicalComplex

universe u v t

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    {P : Cochains k} {E : ModuleCat.{v} k} {X M : C} {i : ℤ} {Z Y W : CochainComplex C ℤ}

local notation "T" => Functor.obj (single C (ComplexShape.up ℤ) i) X

/- Maps from `M` to injective objects are linear maps from `E` to maps out of `X`. -/
structure Represents (E : ModuleCat.{v} k) (a : E → (X ⟶ M)) : Prop where
  /- Linear maps from `E` to maps into an injective come from maps out of `M`. -/
  lift : ∀ (I : C) [Injective I] (f : E →ₗ[k] (X ⟶ I)), ∃ t : M ⟶ I, ∀ x, a x ≫ t = f x
  /- Maps from `M` to an injective are equal if they agree on the `a x`. -/
  ext : ∀ (I : C) [Injective I] (f g : M ⟶ I), (∀ x, a x ≫ f = a x ≫ g) → f = g

variable (B : Copower (Scalar.concentrated E) ((single C (.up ℤ) i).obj X) W)
    (β : Scalar.concentrated E ⟶ dgHomComplex k ((single C (.up ℤ) i).obj X) Y)
    (e : Y.X i ≅ M) (a : E → (X ⟶ M))

/- The map `X ⟶ M` given by `x`, read off in degree `i`. -/
def atDegree (x : E) : X ⟶ M :=
  (singleObjXSelf (.up ℤ) i X).inv ≫
    ((β.f 0).hom ((singleObjXSelf (.up ℤ) 0 E).inv.hom x) : Cochain T Y 0).v i i (add_zero i) ≫
      e.hom

private def incl : E →ₗ[k] (X ⟶ W.X i) :=
  (B.singleLeg 0 i (add_zero i)).comp (singleObjXSelf (.up ℤ) 0 E).inv.hom

private theorem incl_desc (x : E) : B.incl x ≫ (B.descMap β).f i ≫ e.hom = atDegree β e x := by
  unfold incl atDegree
  rw [LinearMap.comp_apply, ← Category.assoc, singleLeg_descMap, Category.assoc]

private theorem incl_ext {I : C} (f g : W.X i ⟶ I) (h : ∀ x, B.incl x ≫ f = B.incl x ≫ g) :
    f = g := by
  refine B.singleLeg_ext 0 i (add_zero i) ?_
  intro x
  obtain ⟨y, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective
    (singleObjXSelf (.up ℤ) 0 E).inv).mp inferInstance).surjective x
  exact h y

include B in
private theorem away (j : ℤ) (hj : j ≠ i) : IsZero (W.X j) := by
  rw [IsZero.iff_id_eq_zero]
  refine B.singleLeg_ext (j - i) j (by omega) ?_
  intro x
  have hz := isZero_single_obj_X (.up ℤ) 0 E (j - i) (by omega)
  have he : x = 0 := by
    have h := (IsZero.iff_id_eq_zero _).1 hz
    exact congrArg (fun f => f.hom x) h
  rw [he, map_zero, zero_comp, zero_comp]

private theorem concentrated_iso (hC : InjectivesDetect C) (ha : Represents E a)
    (he : ∀ x, atDegree β e x = a x) (hy : ∀ j : ℤ, j ≠ i → IsZero (Y.X j)) :
    IsIso (B.descMap β) := by
  have hi : IsIso ((B.descMap β).f i ≫ e.hom) := by
    refine iso_of_tests hC _ ?_
    intro I hI
    have h (t : M ⟶ I) (x : E) : B.incl x ≫ ((B.descMap β).f i ≫ e.hom) ≫ t = a x ≫ t := by
      rw [← Category.assoc, incl_desc, he]
    constructor
    · intro f g hfg
      apply ha.ext I f g
      intro x
      exact (h f x).symm.trans ((congrArg (fun t => B.incl x ≫ t) hfg).trans (h g x))
    · intro f
      let b : E →ₗ[k] (X ⟶ I) :=
        { toFun := fun x => B.incl x ≫ f
          map_add' := fun x y => by rw [map_add, Preadditive.add_comp]
          map_smul' := fun r x => by rw [map_smul, Linear.smul_comp]; rfl }
      obtain ⟨g, hg⟩ := ha.lift I b
      exact ⟨g, B.incl_ext _ _ fun x => (h g x).trans (hg x)⟩
  have hf (j : ℤ) : IsIso ((B.descMap β).f j) := by
    by_cases h : j = i
    · subst j
      exact (isIso_comp_right_iff _ e.hom).1 hi
    · exact ⟨0, (B.away j h).eq_of_src _ _, (hy j h).eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/- If `a` represents maps to injectives, the map out of the copower is a quasi-isomorphism. -/
theorem single_comparison [HasColimitsOfSize.{t, t} C] [Small.{t} k] [Small.{t} E]
    (hC : InjectivesDetect C) (hx : ∀ (I : C) [Injective I], Injective (ModuleCat.of k (X ⟶ I)))
    (ha : Represents E a) (he : ∀ x, atDegree β e x = a x)
    (hy : ∀ j : ℤ, j ≠ i → IsZero (Y.X j)) (r : P ⟶ Scalar.concentrated E) [QuasiIso r]
    (L : Copower P T Z) : QuasiIso (L.descMap (r ≫ β)) := by
  have hs (n : ℤ) : Small.{t} ((Scalar.concentrated E).X n) := by
    by_cases hn : n = 0
    · subst n
      rw [Scalar.concentrated, single_obj_X_self]
      infer_instance
    · have hz := isZero_single_obj_X (.up ℤ) 0 E n hn
      have : Subsingleton ((Scalar.concentrated E).X n) :=
        ⟨fun x y => by
          have e := (IsZero.iff_id_eq_zero _).1 hz
          exact (congrArg (fun f => f.hom x) e).trans (congrArg (fun f => f.hom y) e).symm⟩
      infer_instance
  obtain ⟨W, ⟨B⟩⟩ := exists_of_small (Scalar.concentrated E) hs T
  have hi := B.concentrated_iso β e a hC ha he hy
  have hq := changeCoeff_quasiIso r L B hC hx
  rw [← L.changeCoeff_desc B r β]
  infer_instance

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

end

/-!
## Coefficient copowers preserve degreewise split sequences

A morphism of graded objects induces a graded morphism of copowers. This construction agrees
with transport for cochain maps, hence sends the retraction and section in each degree of a
split sequence to a degreewise splitting of the induced sequence of copowers.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open CochainComplex CochainComplex.HomComplex

universe u v
attribute [local instance] HasDerivedCategory.standard

variable {k : Type v} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {P : Cochains k} {X Y W Z U V : CochainComplex A ℤ}
    (L : Copower P X Z) (M : Copower P Y U) (N : Copower P W V)

/- The map of copowers induced by a cochain of degree zero. -/
def graded (f : Cochain X Y 0) : Cochain Z U 0 :=
  (L.desc (Y := U) (n := 0) (fun p =>
    { toFun := fun x => dgComp k (X := X) (Y := Y) (Z := U) (p := 0) (q := p)
        f (M.leg p x) (add_comm 0 p)
      map_add' := fun x y => by rw [map_add, dgComp_add]
      map_smul' := fun r x => by rw [map_smul, dgComp_smul]; rfl })).choose

private theorem degree_zero_ext {a b : Cochain Z U 0}
    (h : ∀ p x, dgComp k (L.leg p x) (a : DGHom k 0 Z U) (add_zero p) =
      dgComp k (L.leg p x) (b : DGHom k 0 Z U) (add_zero p)) : a = b := by
  refine L.ext (n := 0) (Y := U) fun p x => ?_
  suffices ∀ q (e : p + 0 = q), dgComp k (L.leg p x) (a : DGHom k 0 Z U) e =
      dgComp k (L.leg p x) (b : DGHom k 0 Z U) e from this _ rfl
  intro q e
  obtain rfl : q = p := by omega
  exact h _ _

private theorem leg_graded (f : Cochain X Y 0) (p : ℤ) (x : P.X p) :
    dgComp k (L.leg p x) (L.graded M f : DGHom k 0 Z U) (add_zero p) =
      dgComp k (X := X) (Y := Y) (Z := U) (p := 0) f (M.leg p x) (zero_add p) := by
  have h := (L.desc (Y := U) (n := 0) (fun p =>
    { toFun := fun x => dgComp k (X := X) (Y := Y) (Z := U) (p := 0) (q := p)
        f (M.leg p x) (add_comm 0 p)
      map_add' := fun x y => by rw [map_add, dgComp_add]
      map_smul' := fun r x => by rw [map_smul, dgComp_smul]; rfl })).choose_spec p x
  have h' : ∀ q (a : p + 0 = q), dgComp k (L.leg p x) (L.graded M f : DGHom k 0 Z U) a =
      dgComp k (X := X) (Y := Y) (Z := U) (p := 0) f (M.leg p x)
        ((add_comm 0 p).trans a) := by
    intro q a
    subst q
    exact h
  exact h' _ (add_zero p)

/- On a chain map, `L.graded M` is the map of copowers `L.transport M f`. -/
theorem graded_ofHom (f : X ⟶ Y) : L.graded M (Cochain.ofHom f) =
    Cochain.ofHom (L.transport M f) := by
  refine degree_zero_ext L fun p x => ?_
  rw [leg_graded, leg_transport]

private theorem graded_comp (f : Cochain X Y 0) (g : Cochain Y W 0) :
    L.graded N (f.comp g (zero_add 0)) = (L.graded M f).comp (M.graded N g) (zero_add 0) := by
  have e {X Y Z : CochainComplex A ℤ} (a : Cochain X Y 0) (b : Cochain Y Z 0) :
      a.comp b (zero_add 0) = dgComp k (X := X) (Y := Y) (Z := Z) (p := 0) (q := 0)
        a b (zero_add 0) := by rw [dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]
  rw [e, e (L.graded M f)]
  refine L.ext (n := 0) (Y := V) fun p x => ?_
  suffices ∀ q (hq : p + 0 = q),
      dgComp k (L.leg p x) (L.graded N (f.comp g (zero_add 0)) : DGHom k 0 Z V) hq =
        dgComp k (L.leg p x) ((L.graded M f).comp (M.graded N g) (zero_add 0) : DGHom k 0 Z V) hq by
    rw [← e, ← e]; exact this _ rfl
  intro q hq
  obtain rfl : q = p := by omega
  rw [e, e (L.graded M f), leg_graded, dgComp_assoc k _ _ _ (zero_add 0) (zero_add _) (by omega),
    ← dgComp_assoc k _ _ _ (add_zero _) (zero_add 0) (by omega), leg_graded,
    dgComp_assoc k _ _ _ (zero_add _) (add_zero _) (by omega), leg_graded]

private theorem graded_add (f g : Cochain X Y 0) :
    L.graded M (f + g) = L.graded M f + L.graded M g := by
  refine degree_zero_ext L fun p x => ?_
  rw [dgComp_add, leg_graded, leg_graded, leg_graded, add_dgComp]

/- The map of copowers induced by the identity is the identity. -/
theorem graded_id : L.graded L (Cochain.ofHom (𝟙 X)) = Cochain.ofHom (𝟙 Z) := by
  refine degree_zero_ext L fun p x => ?_
  rw [leg_graded, ← dgId_linearHomComplex k X, ← dgId_linearHomComplex k Z,
    dgId_dgComp, dgComp_dgId]

/- The map of copowers induced by a composite is the composite of the induced maps. -/
theorem transport_comp (f : X ⟶ Y) (g : Y ⟶ W) :
    L.transport M f ≫ M.transport N g = L.transport N (f ≫ g) := by
  apply Cochain.ofHom_injective
  rw [Cochain.ofHom_comp, ← graded_ofHom, ← graded_ofHom, ← graded_ofHom,
    Cochain.ofHom_comp, graded_comp L M N]

/- The map of copowers induced by zero is zero. -/
theorem transport_zero : L.transport M 0 = 0 := by
  apply Cochain.ofHom_injective
  rw [← graded_ofHom, Cochain.ofHom_zero, Cochain.ofHom_zero]
  have h := L.graded_add M 0 0
  rw [zero_add] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

section Sequences

variable (S : ShortComplex (CochainComplex A ℤ))
    (σ : ∀ i, (S.map (HomologicalComplex.eval A (.up ℤ) i)).Splitting)
    (L : Copower P S.X₁ Z) (M : Copower P S.X₂ U) (N : Copower P S.X₃ V)

/- The short complex of copowers induced by a short complex of complexes. -/
def short : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (L.transport M S.f) (M.transport N S.g)
    (by rw [transport_comp, S.zero, transport_zero])

private def retraction : Cochain S.X₂ S.X₁ 0 := Cochain.ofHoms fun i => (σ i).r

private def sectionMap : Cochain S.X₃ S.X₂ 0 := Cochain.ofHoms fun i => (σ i).s

private theorem retraction_eq : (Cochain.ofHom S.f).comp (retraction S σ) (zero_add 0) =
    Cochain.ofHom (𝟙 _) := by
  refine Cochain.ext _ _ fun i j e => ?_
  obtain rfl : j = i := by omega
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, retraction, Cochain.ofHoms_v,
    Cochain.ofHom_v, HomologicalComplex.id_f]
  exact (σ _).f_r

private theorem section_eq : (sectionMap S σ).comp (Cochain.ofHom S.g) (zero_add 0) =
    Cochain.ofHom (𝟙 _) := by
  refine Cochain.ext _ _ fun i j e => ?_
  obtain rfl : j = i := by omega
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, sectionMap, Cochain.ofHoms_v,
    Cochain.ofHom_v, HomologicalComplex.id_f]
  exact (σ _).s_g

private theorem decomposition : (retraction S σ).comp (Cochain.ofHom S.f) (zero_add 0) +
    (Cochain.ofHom S.g).comp (sectionMap S σ) (zero_add 0) = Cochain.ofHom (𝟙 _) := by
  refine Cochain.ext _ _ fun i j e => ?_
  obtain rfl : j = i := by omega
  rw [Cochain.add_v, Cochain.zero_cochain_comp_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.ofHom_v, retraction, sectionMap, Cochain.ofHoms_v,
    Cochain.ofHoms_v, Cochain.ofHom_v, HomologicalComplex.id_f]
  exact (σ _).id

private def splitting (i : ℤ) :
    ((short S L M N).map (HomologicalComplex.eval A (.up ℤ) i)).Splitting where
  r := (M.graded L (retraction S σ)).v i i (add_zero i)
  s := (N.graded M (sectionMap S σ)).v i i (add_zero i)
  f_r := by
    have h := congrArg (L.graded L) (retraction_eq S σ)
    rw [graded_comp L M L, graded_ofHom, graded_id] at h
    have e := congrArg (fun a => a.v i i (add_zero i)) h
    rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f] at e
    exact e
  s_g := by
    have h := congrArg (N.graded N) (section_eq S σ)
    rw [graded_comp N M N, graded_ofHom, graded_id] at h
    have e := congrArg (fun a => a.v i i (add_zero i)) h
    rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f] at e
    exact e
  id := by
    have h := congrArg (M.graded M) (decomposition S σ)
    rw [graded_add, graded_comp M L M, graded_comp M N M, graded_ofHom, graded_ofHom,
      graded_id] at h
    have e := congrArg (fun a => a.v i i (add_zero i)) h
    rw [Cochain.add_v, Cochain.zero_cochain_comp_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
      Cochain.ofHom_v, Cochain.ofHom_v, HomologicalComplex.id_f] at e
    exact e

include σ in
/- The short complex of copowers of a degreewise split sequence is short exact. -/
theorem shortExact : (short S L M N).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i =>
    (splitting S σ L M N i).shortExact

end Sequences

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

end
