/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FreeSheafCoordinates
public import MathlibExt.AlgebraicGeometry.GeneralMotivicBundleThom

/-!
# Coordinates of sections in a frame

Let `f : T ⟶ X` be a map of schemes and `φ` an isomorphism of a sheaf of modules `M` on `X` with the
free sheaf of rank `d`. A section of `f^* M` over `T` is the same as `d` functions on `T`
(`eval_bijective`), and these coordinates are compatible with pullback along a further map
(`evalCoord_pulled`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open GeneralModuleTotalSpaces GeneralMotivicBundleFrameMaps GenericSectionMaps
open CoherentCurveLinearSeries AlgebraicBundleGeometry

namespace Coordinates

variable {X T Y : Scheme.{0}} {M : X.Modules}

abbrev O (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf

def valEquiv (M : X.Modules) : (O X ⟶ M) ≃ Γ(M, ⊤) where
  toFun a := (a.val.app (op ⊤)).hom (1 : Γ(X, ⊤))
  invFun := topSectionHom X M
  left_inv := sectionHom_homSection (Over.mk X.toSpecΓ) M
  right_inv := homSection_sectionHom (Over.mk X.toSpecΓ) M

variable (f : T ⟶ X) {d : ℕ} (φ : M ≅ SheafOfModules.free (R := X.ringCatSheaf) (Fin d))

def coordMap (i : Fin d) := (Scheme.Modules.pullback f).map (φ.hom ≫ freeCoordinate X d i) ≫
    (pullbackUnit T X f).hom
def basisMap (i : Fin d) := (pullbackUnit T X f).inv ≫
    (Scheme.Modules.pullback f).map (SheafOfModules.ιFree i ≫ φ.inv)

theorem basis_coord (i j : Fin d) :
    basisMap f φ j ≫ coordMap f φ i = if j = i then 𝟙 _ else 0 := by
  unfold basisMap coordMap
  rw [Category.assoc, ← Category.assoc ((Scheme.Modules.pullback f).map _),
    ← Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, ιFree_freeCoordinate]
  split <;> simp

theorem coord_basis : ∑ i : Fin d, coordMap f φ i ≫ basisMap f φ i = 𝟙 _ := by
  simp only [coordMap, basisMap, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  simp only [← CategoryTheory.Functor.map_sum, ← Preadditive.comp_sum]
  simp only [← Category.assoc, ← Preadditive.sum_comp]
  erw [sum_freeCoordinate_ιFree X d, Category.comp_id, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id]

def evalCoord (p : M ⟶ O X) (s : Γ((Scheme.Modules.pullback f).obj M, ⊤)) : Γ(T, ⊤) :=
  ((((Scheme.Modules.pullback f).map p ≫ (pullbackUnit T X f).hom).val.app (op ⊤)).hom s)

def splitSections : (O T ⟶ (Scheme.Modules.pullback f).obj M) ≃ (Fin d → (O T ⟶ O T)) where
  toFun s i := s ≫ coordMap f φ i
  invFun a := ∑ i, a i ≫ basisMap f φ i
  left_inv s := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    erw [coord_basis f φ, Category.comp_id]
  right_inv a := by
    funext i
    simp [Preadditive.sum_comp, Category.assoc, basis_coord, comp_ite]

theorem eval_bijective : Function.Bijective (fun s : Γ((Scheme.Modules.pullback f).obj M, ⊤) =>
    fun i => evalCoord f (φ.hom ≫ freeCoordinate X d i) s) := by
  let e := ((valEquiv ((Scheme.Modules.pullback f).obj M)).symm.trans
    (splitSections f φ)).trans (Equiv.piCongrRight (fun _ => valEquiv (O T)))
  have he : (fun s : Γ((Scheme.Modules.pullback f).obj M, ⊤) =>
      fun i => evalCoord f (φ.hom ≫ freeCoordinate X d i) s) = e := by
    funext s i
    change _ = (valEquiv (O T)) ((valEquiv _).symm s ≫ coordMap f φ i)
    change evalCoord f _ s = evalCoord f _ (valEquiv _ ((valEquiv _).symm s))
    rw [Equiv.apply_symm_apply]
  rw [he]
  exact e.bijective
section
open Scheme.Modules

/- Global section pulled by the unit of the module-sheaf adjunction. -/
def lp (M : X.Modules) (s : Γ(M, ⊤)) : Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
  ((pullbackPushforwardAdjunction f).unit.app M).app ⊤ s

theorem lp_map {M' : X.Modules} (a : M ⟶ M') (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback f).map a).app ⊤ (lp f M s) = lp f M' (a.app ⊤ s) := by
  have h := (pullbackPushforwardAdjunction f).unit.naturality a
  exact (congrArg (fun g => Scheme.Modules.Hom.app g ⊤ s) h).symm

private theorem lp_ring (r : Γ(X, ⊤)) :
    (pullbackUnit T X f).hom.app ⊤ (lp f (O X) r) = f.appTop.hom r := by
  let _ : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (pullbackPushforwardAdjunction f).isRightAdjoint
  have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun g : O X ⟶ (Scheme.Modules.pushforward f).obj (O T) =>
    Scheme.Modules.Hom.app g ⊤ r) h

private theorem lp_one : (pullbackUnit T X f).inv.app ⊤ (1 : Γ(T, ⊤)) = lp f (O X) (1 : Γ(X,
    ⊤)) := by
  have h := lp_ring f 1
  rw [map_one] at h
  rw [← h]
  exact congrArg (fun g => Scheme.Modules.Hom.app g ⊤ (lp f (O X) (1 : Γ(X, ⊤))))
    (pullbackUnit T X f).hom_inv_id

theorem lp_comp (g : X ⟶ Y) (L : Y.Modules) (s : Γ(L, ⊤)) :
    ((pullbackComp f g).inv.app L).app ⊤ (lp (f ≫ g) L s) =
      lp f _ (lp g L s) := by
  have h := unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv L
  rw [conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  exact (congrArg (fun a => Scheme.Modules.Hom.app a ⊤ s) h).symm

-- The composite pullbacks involve different module presentations of the unit.
private theorem unit_comp (g : X ⟶ Y) :
    (pullbackComp f g).hom.app (O Y) ≫ (pullbackUnit T Y (f ≫ g)).hom =
    (Scheme.Modules.pullback f).map (pullbackUnit X Y g).hom ≫ (pullbackUnit T X f).hom := by
  apply (cancel_epi ((pullbackComp f g).inv.app (O Y))).mp
  rw [Iso.inv_hom_id_app_assoc]
  apply (cancel_epi (pullbackUnit T Y (f ≫ g)).inv).mp
  apply (valEquiv (O T)).injective
  change (pullbackUnit T Y (f ≫ g)).hom.app ⊤
      ((pullbackUnit T Y (f ≫ g)).inv.app ⊤ (1 : Γ(T, ⊤))) =
    (pullbackUnit T X f).hom.app ⊤ (((Scheme.Modules.pullback f).map
      (pullbackUnit X Y g).hom).app ⊤ (((pullbackComp f g).inv.app (O Y)).app ⊤
        ((pullbackUnit T Y (f ≫ g)).inv.app ⊤ (1 : Γ(T, ⊤)))))
  rw [lp_one (f ≫ g), lp_comp f g (O Y), lp_map f (pullbackUnit X Y g).hom,
    lp_ring g, lp_ring f, lp_ring (f ≫ g), map_one, map_one, map_one]

theorem pulled_eq (g : X ⟶ Y) (L : Y.Modules) (s : Γ((Scheme.Modules.pullback g).obj L, ⊤)) :
    pulledSection L g s (f ≫ g) f rfl = ((pullbackComp f g).hom.app L).app ⊤ (lp f _ s) := by
  let a := topSectionHom X ((Scheme.Modules.pullback g).obj L) s
  have ha : a.app ⊤ (1 : Γ(X, ⊤)) = s := (valEquiv _).apply_symm_apply s
  have h : ((Scheme.Modules.pullback f).map a).app ⊤
      ((pullbackUnit T X f).inv.app ⊤ (1 : Γ(T, ⊤))) = lp f _ s := by
    rw [lp_one, lp_map, ha]
  exact congrArg (((pullbackComp f g).hom.app L).app ⊤) h

theorem evalCoord_pulled (g : X ⟶ Y) {L : Y.Modules} (p : L ⟶ O Y)
    (s : Γ((Scheme.Modules.pullback g).obj L, ⊤)) (u : T ⟶ Y) (h : f ≫ g = u) :
    evalCoord u p (pulledSection L g s u f h) = f.appTop.hom (evalCoord g p s) := by
  subst u
  have hn : (pullbackComp f g).hom.app L ≫ (Scheme.Modules.pullback (f ≫ g)).map p ≫
      (pullbackUnit T Y (f ≫ g)).hom = (Scheme.Modules.pullback f).map
      ((Scheme.Modules.pullback g).map p ≫ (pullbackUnit X Y g).hom) ≫
      (pullbackUnit T X f).hom := by
    rw [← (pullbackComp f g).hom.naturality_assoc, unit_comp, Functor.map_comp, Category.assoc]
    rfl
  rw [pulled_eq]
  refine (congrArg (fun a => Scheme.Modules.Hom.app a ⊤ (lp f _ s)) hn).trans ?_
  change (pullbackUnit T X f).hom.app ⊤ (((Scheme.Modules.pullback f).map
    ((Scheme.Modules.pullback g).map p ≫ (pullbackUnit X Y g).hom)).app ⊤ (lp f _ s)) = _
  erw [lp_map, lp_ring]
  rfl
end
end Coordinates

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
