/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCoefficientCopower
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedAction

/-!
# The Hom adjunction for a copower

The signed postcomposition map turns the graded universal property of a copower into an
adjunction on cohomology. In particular a homotopy of coefficient maps descends to a homotopy
out of the copower.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open CochainComplex CochainComplex.HomComplex

universe u v
attribute [local instance] HasDerivedCategory.standard

variable {k : Type v} [CommRing k] {C : Type u} [DGCategory k C]
    {X Z Y Y' : C} {P : Cochains k} (L : Copower P X Z)

/- The structure maps, as one chain map from `P` to the Hom complex from `X` to `Z`. -/
def universal : P ⟶ dgHomComplex k X Z where
  f p := ModuleCat.ofHom (L.leg p)
  comm' p q h := by
    obtain rfl : q = p + 1 := h.symm
    ext x
    exact L.comm p x

/- Composition with the universal map, from maps out of `Z` to maps out of `P`. -/
def curry (Y : C) (n : ℤ) : DGHom k n Z Y →+ DGHom k n P (dgHomComplex k X Y) :=
  AddMonoidHom.mk' (fun f => dgComp k (Cochain.ofHom L.universal : DGHom k 0 P (dgHomComplex k X Z))
    (dgPostcomp k (op X) n f) (zero_add n)) (by intros; rw [map_add, dgComp_add])

/- The map `L.curry Y` commutes with the differential. -/
theorem curry_d (n : ℤ) (a : DGHom k n Z Y) :
    dgDifferential k n (L.curry Y n a) = L.curry Y (n + 1) (dgDifferential k n a) := by
  have hz : dgDifferential k 0 (X := P) (Y := dgHomComplex k X Z)
      (Cochain.ofHom L.universal) = 0 := by rw [dgDifferential_linearHomComplex, δ_ofHom]
  simp only [curry, AddMonoidHom.mk'_apply, dgDifferential_dgComp, hz, zero_dgComp,
    Int.negOnePow_zero, one_smul, zero_add, dgPostcomp_dgDifferential]
  rfl

/- The components of `L.curry Y n f` are composites with the universal map, up to sign. -/
theorem curry_v {n : ℤ} (f : DGHom k n Z Y) (p q : ℤ) (e : p + n = q) (x : P.X p) :
    (((L.curry Y n f : Cochain P (dgHomComplex k X Y) n).v p q e).hom x) =
      (p * n).negOnePow • dgComp k (L.leg p x) f e := by
  simp only [curry, AddMonoidHom.mk'_apply, dgComp_v k _ _ _ p p q (add_zero p) e,
    zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_v, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  exact dgPostcomp_v k X f p q e (L.leg p x)

/- The map `L.curry Y n` is bijective. -/
theorem curry_bijective (Y : C) (n : ℤ) : Function.Bijective (L.curry Y n) := by
  constructor
  · intro f g h
    refine L.ext fun p x => (MulAction.injective (p * n).negOnePow) ?_
    exact (L.curry_v f p _ rfl x).symm.trans ((congrArg
      (fun t : Cochain P (dgHomComplex k X Y) n => (t.v p (p + n) rfl).hom x) h).trans
        (L.curry_v g p _ rfl x))
  · intro a
    let g (p : ℤ) : P.X p →ₗ[k] DGHom k (p + n) X Y :=
      (p * n).negOnePow • ((a : Cochain P (dgHomComplex k X Y) n).v p (p + n) rfl).hom
    obtain ⟨f, hf⟩ := L.desc g
    refine ⟨f, Cochain.ext _ _ fun p q e => ?_⟩
    subst q
    ext x
    rw [L.curry_v, hf]
    unfold g
    rw [LinearMap.smul_apply, smul_smul, Int.units_mul_self, one_smul]

/- The map on cohomology classes induced by `L.curry Y`. -/
def isoClass (Y : C) (n : ℤ) := Weighted.classes (L.curry Y) (L.curry_d (Y := Y)) n

/- The map `L.isoClass Y n` on cohomology classes is injective. -/
theorem isoClass_injective (Y : C) (n : ℤ) : Function.Injective (L.isoClass Y n) := by
  rw [injective_iff_map_eq_zero]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro a h
  obtain ⟨x, hx, rfl⟩ := a.exists_rep
  change DGExt.mk (L.curry Y (m + 1) x) (by rw [curry_d, hx, map_zero]) = 0 at h
  obtain ⟨z, hz⟩ := (DGExt.mk_eq_zero_iff_exists rfl).1 h
  obtain ⟨w, rfl⟩ := (L.curry_bijective Y m).2 z
  refine (DGExt.mk_eq_zero_iff_exists rfl).2 ⟨w, (L.curry_bijective Y (m + 1)).1 ?_⟩
  rw [← curry_d, hz]

/- Every map from `P` to a Hom complex comes from a closed morphism out of `Z`. -/
theorem exists_mate (a : P ⟶ dgHomComplex k X Y) :
    ∃ (f : DGHom k 0 Z Y) (_ : dgDifferential k 0 f = 0), L.curry Y 0 f = Cochain.ofHom a := by
  obtain ⟨f, hf⟩ := (L.curry_bijective Y 0).2 (Cochain.ofHom a)
  refine ⟨f, (L.curry_bijective Y _).1 ?_, hf⟩
  rw [← curry_d, hf, map_zero, dgDifferential_linearHomComplex, δ_ofHom]

private theorem mate_formula (a : P ⟶ dgHomComplex k X Y) {f : DGHom k 0 Z Y}
    (h : L.curry Y 0 f = Cochain.ofHom a) (p : ℤ) (x : P.X p) :
    dgComp k (L.leg p x) f (add_zero p) = (a.f p).hom x := by
  have e := L.curry_v f p p (add_zero p) x
  rw [h, Cochain.ofHom_v, mul_zero, Int.negOnePow_zero, one_smul] at e
  exact e.symm

section Complexes

variable {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {X Z Y : CochainComplex A ℤ} (L : Copower P X Z)

/- The map out of the copower given by a map from `P` to a Hom complex. -/
def descMap (a : P ⟶ dgHomComplex k X Y) : Z ⟶ Y :=
  (closedCochainCone (L.exists_mate a).choose (L.exists_mate a).choose_spec.choose).1

private theorem curry_descMap (a : P ⟶ dgHomComplex k X Y) :
    L.curry Y 0 (Cochain.ofHom (L.descMap a)) = Cochain.ofHom a := by
  have e : (Cochain.ofHom (L.descMap a) : DGHom k 0 Z Y) = (L.exists_mate a).choose :=
    Cocycle.cochain_ofHom_homOf_eq_coe (Cocycle.mk _ 1 (by omega)
      ((dgDifferential_linearHomComplex k 0 _).symm.trans (L.exists_mate a).choose_spec.choose))
  rw [e]
  exact (L.exists_mate a).choose_spec.choose_spec

/- The map `L.descMap a` restricts to `a` along the universal map. -/
theorem leg_descMap (a : P ⟶ dgHomComplex k X Y) (p : ℤ) (x : P.X p) :
    dgComp k (L.leg p x) (Cochain.ofHom (L.descMap a) : DGHom k 0 Z Y) (add_zero p) =
      (a.f p).hom x := L.mate_formula a (L.curry_descMap a) p x

/- A map that restricts to `a` along the universal map is `L.descMap a`. -/
theorem descMap_ext (f : Z ⟶ Y) (a : P ⟶ dgHomComplex k X Y)
    (h : ∀ (p : ℤ) (x : P.X p), dgComp k (L.leg p x) (Cochain.ofHom f : DGHom k 0 Z Y)
      (add_zero p) = (a.f p).hom x) : f = L.descMap a := by
  have e : (Cochain.ofHom f : DGHom k 0 Z Y) = Cochain.ofHom (L.descMap a) := by
    apply (L.curry_bijective Y 0).1
    rw [curry_descMap]
    refine Cochain.ext _ _ fun p q hp => ?_
    obtain rfl : q = p := by omega
    ext x
    rw [curry_v, mul_zero, Int.negOnePow_zero, one_smul, h, Cochain.ofHom_v]
  ext p
  simpa only [Cochain.ofHom_v] using congrArg (fun z : Cochain Z Y 0 => z.v p p (add_zero p)) e

/- Homotopic maps `a` and `a'` give homotopic maps out of the copower. -/
theorem descMap_homotopy {a a' : P ⟶ dgHomComplex k X Y} (e : Homotopy a a') :
    Nonempty (Homotopy (L.descMap a) (L.descMap a')) := by
  obtain ⟨w, hw⟩ := (L.curry_bijective Y (-1)).2 (Cochain.ofHomotopy e)
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨w, ?_⟩⟩
  apply (L.curry_bijective Y 0).1
  rw [map_add, curry_descMap, curry_descMap]
  have hd := L.curry_d (-1) w
  rw [hw, dgDifferential_linearHomComplex, dgDifferential_linearHomComplex,
    neg_add_cancel, δ_ofHomotopy] at hd
  rw [← hd, sub_add_cancel]

end Complexes

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower
