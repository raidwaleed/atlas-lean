/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCopowerHom
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGScalarWeight

/-!
# Lifting the coefficient comparison to a projective weight

At the index of the representable, maps out of a K-projective cochain complex lift up to
homotopy through the resolution map. The weighted legs induce a map of Hom complexes and
therefore preserve this comparison.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open CochainComplex CochainComplex.HomComplex
open scoped TensorProduct

universe u v t w
attribute [local instance] HasDerivedCategory.standard

section Denominators

variable {A : Type u} [Category.{v} A] [Abelian A] {P X Y : CochainComplex A ℤ}

/- Maps from a K-projective complex lift along quasi-isomorphisms, up to homotopy. -/
theorem lift_acyclic [P.IsKProjective] (f : P ⟶ Y) (e : X ⟶ Y) [QuasiIso e] :
    ∃ g : P ⟶ X, Nonempty (Homotopy (g ≫ e) f) := by
  let H := HomotopyCategory.quotient A (.up ℤ)
  have he : IsIso (DerivedCategory.Qh.map (H.map e)) := by
    rw [← Functor.comp_map]
    exact (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) e).2 inferInstance
  obtain ⟨a, ha⟩ := (IsKProjective.Qh_map_bijective P (H.obj X)).2
    (DerivedCategory.Qh.map (H.map f) ≫ inv (DerivedCategory.Qh.map (H.map e)))
  obtain ⟨g, rfl⟩ := H.map_surjective a
  refine ⟨g, ⟨HomotopyCategory.homotopyOfEq _ _ ((IsKProjective.Qh_map_bijective P
    (H.obj Y)).1 ?_)⟩⟩
  change DerivedCategory.Qh.map (H.map (g ≫ e)) = _
  rw [Functor.map_comp, Functor.map_comp, ha, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end Denominators

section Postcompose

variable {k : Type v} [CommRing k] {C : Type u} [DGCategory k C] (X : C) {Y Z : C}
    (q : DGHom k 0 Y Z) (hq : dgDifferential k 0 q = 0)

/- Composition with a closed morphism, as a map of Hom complexes. -/
def postMap : dgHomComplex k X Y ⟶ dgHomComplex k X Z where
  f p := ModuleCat.ofHom
    { toFun := fun a => dgComp k a q (add_zero p)
      map_add' := fun _ _ => add_dgComp _ _ _ _ _
      map_smul' := fun _ _ => smul_dgComp _ _ _ _ _ }
  comm' p n h := by
    obtain rfl : n = p + 1 := h.symm
    ext a
    change dgDifferential k p (dgComp k a q (add_zero _)) = dgComp k (dgDifferential k p a) q _
    rw [dgDifferential_dgComp, hq, dgComp_zero, smul_zero, add_zero]

/- If composition with `q` is bijective on classes, `postMap X q hq` is a quasi-isomorphism. -/
theorem postMap_quasiIso (h : ∀ p, Function.Bijective
    (fun a : DGExt k p X Y => a.comp (DGExt.mk q hq) (add_zero p))) : QuasiIso
      (postMap X q hq) := by
  apply quasiIso_of_elements
  · intro n x hx w hw
    apply (DGExt.mk_eq_zero_iff_exists (f := x) (hf := hx) rfl).1
    apply (h (n + 1)).1
    change (DGExt.mk x hx).comp _ _ = DGExt.comp 0 _ _
    rw [DGExt.zero_comp, DGExt.mk_comp_mk]
    exact (DGExt.mk_eq_zero_iff_exists rfl).2 ⟨w, hw⟩
  · intro n y hy
    obtain ⟨a, he⟩ := (h (n + 1)).2 (DGExt.mk y hy)
    obtain ⟨x, hx, rfl⟩ := a.exists_rep
    change (DGExt.mk x hx).comp _ _ = _ at he
    rw [DGExt.mk_comp_mk, DGExt.mk_eq_mk_iff, mem_boundaries_succ] at he
    obtain ⟨w, hw⟩ := he
    refine ⟨x, w, hx, ?_⟩
    change dgComp k x q (add_zero _) = y + dgDifferential k n w
    rw [hw, add_sub_cancel]

end Postcompose

section Legs

variable {k : Type v} [CommRing k] {I : Type t} {W : DGCat k}
    {C : Type u} [DGCategory k C] {Q : Type w} [DGCategory k Q]
    {H : EnrichedFunctor (Cochains k) Q C}
    {Y : EnrichedFunctor (Cochains k) Q (RightModule k W)}
    {r : I → W} {T : I → C} {D : Tests H Y r T}
    {M : RightModule k W} {Z : C} (K : Weighted D M Z)

/- The maps `K.leg i p` commute with scalars. -/
theorem Weighted.leg_smul (i : I) (p : ℤ) (c : k) (a : DGHom k p (rep (r i)) M) :
    K.leg i p (c • a) = c • K.leg i p a := by
  have h : D.Related (i := i) (j := i) (c • dgId k (rep (r i))) (c • dgId k (T i)) := by
    intro g n m e b
    obtain rfl : m = n := by omega
    rw [smul_dgComp, smul_dgComp, dgId_dgComp, dgId_dgComp, map_smul]
  have he := K.rel_leg h p p (zero_add p) a
  rw [smul_dgComp, smul_dgComp, dgId_dgComp, dgId_dgComp] at he
  exact he

/- The maps `K.leg i`, as a chain map. -/
def Weighted.legComplex (i : I) : dgHomComplex k (rep (r i)) M ⟶ dgHomComplex k (T i) Z where
  f p := ModuleCat.ofHom
    { toFun := K.leg i p
      map_add' := K.add_leg i p
      map_smul' := K.leg_smul i p }
  comm' p n h := by
    obtain rfl : n = p + 1 := h.symm
    ext a
    exact K.d_leg i p a

end Legs

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
