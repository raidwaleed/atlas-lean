/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryModuleRealization
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedAction

/-!
# Faithfulness on the test diagram

A module obtained from a representable by the normalized universe lift is represented by the
lifted object. If the module comparison hits these weights, the action on pairs of tests is
injective in every cohomological degree.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
open MathlibExt.AlgebraicGeometry.ProperOrdinaryModuleRealization
open CochainComplex.HomComplex

universe u v w t

section Lift

variable {k : Type u} [CommRing k]

/- The augmentation of a cofibrant replacement is surjective on objects. -/
theorem obj_surjective {C : DGCat k} (F : CofibrantReplacement C) :
    Function.Surjective F.augmentation.obj := by
  intro Y
  obtain ⟨X, ⟨e⟩⟩ := F.trivialFibration.2.essentiallySurjective Y
  obtain ⟨Z, _, h, _⟩ := F.trivialFibration.1.2 (DGHomotopyCategory.of k X)
    (DGHomotopyCategory.of k Y) e
  exact ⟨DGHomotopyCategory.underlying k Z, congrArg (DGHomotopyCategory.underlying k) h⟩

private theorem cochain_cast {U V U' V' : Cochains k} (e : U = U') (f : V = V')
    {n : ℤ} {x : Cochain U V n} {y : Cochain U' V' n} (h : HEq x y) (z : U'.X 0) :
    ((eqToHom f).f n).hom ((x.v 0 n (zero_add n)).hom (((eqToHom e.symm).f 0).hom z)) =
      (y.v 0 n (zero_add n)).hom z := by
  subst U V
  rw [eq_of_heq h]
  rfl

private theorem d_of_cast {U V : Cochains k} (e : U = V) (z : V.X 0) (hz : (V.d 0 1).hom z = 0) :
    (U.d 0 1).hom (((eqToHom e.symm).f 0).hom z) = 0 := by
  subst U
  exact hz

variable (UL : CochainLiftModel k) {W : DGCat k} (Y : W)
    (M : RightModule (LargeScalar k) (liftedDGCategory UL W))
    (hv : ∀ x : Wᵒᵖ, M.toEnrichedFunctor.obj (op (ULift.up x.unop)) =
      (largeCochainLift k).obj ((dgRepresentable k Y).obj x))
    (ha : ∀ (x y : Wᵒᵖ) (n : ℤ) (a : DGHom k n x y),
      HEq (M.toEnrichedFunctor.dgMap n (X := op (ULift.up x.unop)) (Y := op (ULift.up y.unop))
        (ULift.up a)) (homogeneousLift k ((dgRepresentable k Y).dgMap n a)))

include hv ha in
/- The lifted module receives a pointwise quasi-isomorphism from a represented one. -/
theorem rep_lift :
    ∃ (b : DGHom (LargeScalar k) 0 (rep (ULift.up Y : liftedDGCategory UL W)) M)
      (hb : b ∈ dgCycles (LargeScalar k) _ _), ∀ x, QuasiIso (moduleComponent
        ((DGFunctor.homEquivDGCycles (LargeScalar k) _ _).symm ⟨b, hb⟩) x) := by
  let w : liftedDGCategory UL W := ULift.up Y
  let z : (M.toEnrichedFunctor.obj (op w)).X 0 :=
    ((eqToHom (hv (op Y)).symm).f 0).hom (ULift.up (dgId k Y))
  have hz : ((M.toEnrichedFunctor.obj (op w)).d 0 1).hom z = 0 := by
    apply d_of_cast (hv (op Y)) (ULift.up (dgId k Y))
    exact congrArg ULift.up (dgDifferential_dgId k Y)
  let b := (dgRepresentableHomEquiv (LargeScalar k) w M.toEnrichedFunctor 0).symm z
  have hb : b ∈ dgCycles (LargeScalar k) (rep w) M :=
    (mem_dgCycles _).2 (closed_symm (N := M) (X := w) z hz)
  refine ⟨b, hb, fun x => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X : W, x = op (ULift.up X : liftedDGCategory UL W) := ⟨x.unop.down, rfl⟩
  let φ := moduleComponent ((DGFunctor.homEquivDGCycles (LargeScalar k) _ _).symm
    ⟨b, hb⟩) (op (ULift.up X : liftedDGCategory UL W))
  have h : φ ≫ eqToHom (hv (op X)) = 𝟙 (dgHomComplex (LargeScalar k)
      (C := liftedDGCategory UL W) (ULift.up X) w) := by
    ext n a
    obtain ⟨u, rfl⟩ : ∃ u : DGHom k n X Y, a = ULift.up u := ⟨a.down, rfl⟩
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    unfold φ
    rw [moduleComponent_symm_f]
    have hh := dgApp_dgRepresentableHomEquiv_symm_v (LargeScalar k) w M.toEnrichedFunctor z
      (Y := (ULift.up X : liftedDGCategory UL W)) (add_zero n) (ULift.up u)
    rw [mul_zero, Int.negOnePow_zero, one_smul] at hh
    rw [hh]
    have e := cochain_cast (hv (op Y)) (hv (op X)) (n := n)
      (ha (op Y) (op X) n u) (ULift.up (dgId k Y))
    refine e.trans ?_
    rw [homogeneousLift_component, dgRepresentable_dgMap]
    exact congrArg ULift.up ((dgPrecomp_v k Y u 0 n (zero_add n) (dgId k Y)).trans
      (dgComp_dgId k u))
  have hi : IsIso φ := by
    refine ⟨eqToHom (hv (op X)), h, ?_⟩
    apply (cancel_mono (eqToHom (hv (op X)))).1
    rw [Category.assoc, h]
    exact (Category.comp_id (eqToHom (hv (op X)))).trans (Category.id_comp _).symm
  exact (inferInstance : QuasiIso φ)

end Lift

section Action

variable {k : Type v} [CommRing k] {I : Type t} {W : DGCat k}
    {C : Type u} [DGCategory k C] {Q : Type w} [DGCategory k Q]
    {H : EnrichedFunctor (Cochains k) Q C}
    {Y : EnrichedFunctor (Cochains k) Q (RightModule k W)}
    {r : I → W} {T : I → C} (D : Tests H Y r T) (S : DenseTests H T)

/- The maps `legH` of `repWeighted` are injective, given quasi-isomorphisms `b` and `c`. -/
theorem action_injective {i j : I} {M : RightModule k W} {g : Q}
    (b : DGHom k 0 (rep (r j)) M) (hb : b ∈ dgCycles k _ _)
    (qb : ∀ x, QuasiIso (moduleComponent ((DGFunctor.homEquivDGCycles k _ _).symm ⟨b, hb⟩) x))
    (c : DGHom k 0 M (Y.obj g)) (hc : c ∈ dgCycles k _ _)
    (qc : ∀ x, QuasiIso (moduleComponent ((DGFunctor.homEquivDGCycles k _ _).symm ⟨c, hc⟩) x))
    (n : ℤ) : Function.Injective ((D.repWeighted S j).legH i n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let f := dgComp k b c (add_zero 0)
  have hf : dgDifferential k 0 f = 0 :=
    DGExt.dgComp_closed ((mem_dgCycles k).1 hb) ((mem_dgCycles k).1 hc) _
  have he : x.comp (DGExt.mk f hf) (add_zero n) = 0 := by
    let L := D.repWeighted S j
    let a := L.eval f
    have ha : dgDifferential k 0 a = 0 := L.eval_closed hf
    have h0 := congrArg (fun t : DGExt k n (T i) (T j) => t.comp (DGExt.mk a ha) (add_zero n)) hx
    obtain ⟨z, hz, rfl⟩ := x.exists_rep
    have hz' : dgDifferential k n (L.leg i n z) = 0 := by rw [L.d_leg, hz, L.leg_zero]
    change (DGExt.mk (L.leg i n z) hz').comp _ _ = (0 : DGExt k n (T i) (T j)).comp _ _ at h0
    rw [DGExt.zero_comp, DGExt.mk_comp_mk, DGExt.mk_eq_zero_iff_exists (m := n - 1) (by omega)]
      at h0
    obtain ⟨v, hv⟩ := h0
    rw [DGExt.mk_comp_mk, DGExt.mk_eq_zero_iff_exists (m := n - 1) (by omega)]
    refine ⟨((D.val i g).inv.f _).hom v, ?_⟩
    have hv' := L.leg_eval f i n n (add_zero n) z
    have comm := congrArg (fun p => p.hom v) ((D.val i g).inv.comm (n - 1) n)
    refine comm.trans ?_
    change ((D.val i g).inv.f n).hom (((dgHomComplex k (T i) (H.obj g)).d _ n).hom v) = _
    rw [hv, show dgComp k (L.leg i n z) a (add_zero n) = _ from hv']
    exact congrArg (fun p => p.hom (dgComp k z f (add_zero n)))
      (show (D.val i g).hom.f n ≫ (D.val i g).inv.f n = 𝟙 _ by
        rw [← HomologicalComplex.comp_f, Iso.hom_inv_id]; rfl)
  have h := (bijective_comp_of_quasiIso c hc (qc (op (r i))) n).comp
    (bijective_comp_of_quasiIso b hb (qb (op (r i))) n)
  apply h.1
  simp only [Function.comp_apply, DGExt.zero_comp]
  rw [DGExt.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), DGExt.mk_comp_mk]
  exact he

end Action

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
