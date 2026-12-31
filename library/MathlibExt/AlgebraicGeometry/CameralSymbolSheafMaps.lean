/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CameralSymbolReindexModels
public import MathlibExt.AlgebraicGeometry.AffineCoefficientModules
import MathlibExt.AlgebraicGeometry.ClassicalTildeAffineUnit
import MathlibExt.AlgebraicGeometry.DFPullbackFrames

/-!
# Sheaf maps of ramification symbols along algebra maps

Let `f : B →ₐ[k] B'` be a map of commutative algebras over a field `k` intertwining involutions,
and let `C` be a coefficient map of symbol modules along `f`. Pulling the tilde sheaf of the
symbol module of `B` back along `Spec f` gives the tilde sheaf of its extension of scalars to
`B'`; composing with the map induced by `C` gives a map of sheaves to the tilde sheaf of the
symbol module of `B'`, which sends the pullback of the section of every symbol `e` to the
section of `C e`.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.CameralFoundationModelsWanted

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CameralRamificationSymbols
open MathlibExt.AlgebraicGeometry.CameralSymbolReindexModels
open MathlibExt.AlgebraicGeometry.AffineCoefficientModules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open scoped TensorProduct

variable {k : Type} [Field k] {B B' : Type} [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {s : B ≃ₐ[k] B} {s' : B' ≃ₐ[k] B'}

/-- A coefficient map as a linear map into the restriction of scalars along `f`. -/
private def restrictedMap (f : B →ₐ[k] B') (C : CoefficientMap (s := s) (s' := s') f) :
    ModuleCat.of B (symbols B s) ⟶
      (ModuleCat.restrictScalars (CommRingCat.ofHom f.toRingHom).hom).obj
        (ModuleCat.of B' (symbols B' s')) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (CommRingCat.ofHom f.toRingHom).hom).obj
      (ModuleCat.of B' (symbols B' s')))
    { toFun := C.map
      map_add' := C.map.map_add
      map_smul' := fun b x => C.map.map_smulₛₗ b x }

/-- A coefficient map as a linear map out of the extension of scalars along `f`. -/
private def extendedMap (f : B →ₐ[k] B') (C : CoefficientMap (s := s) (s' := s') f) :
    (ModuleCat.extendScalars (CommRingCat.ofHom f.toRingHom).hom).obj
        (ModuleCat.of B (symbols B s)) ⟶
      ModuleCat.of B' (symbols B' s') :=
  ((ModuleCat.extendRestrictScalarsAdj (CommRingCat.ofHom f.toRingHom).hom).homEquiv _ _).symm
    (restrictedMap f C)

private theorem extendedMap_unit (f : B →ₐ[k] B') (C : CoefficientMap (s := s) (s' := s') f)
    (e : symbols B s) :
    (extendedMap f C).hom
        ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map
          (CommRingCat.ofHom f.toRingHom).hom).hom e) = C.map e := by
  have h := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (extendedMap f C) e
  refine h.symm.trans ?_
  simp only [extendedMap, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem toOpen_one (R : CommRingCat.{0}) :
    (tilde.toOpen (ModuleCat.of R R) ⊤).hom (1 : R) = (1 : Γ(Spec R, ⊤)) := by
  change ((Spec R).presheaf.map (homOfLE le_top).op).hom ((Scheme.ΓSpecIso R).inv.hom 1) = 1
  rw [map_one, map_one]

private theorem value_tildeSelf_inv (R : CommRingCat.{0}) :
    value (tildeSelf (R := R)).inv = (1 : Γ(Spec R, ⊤)) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem value_spanSection (R : CommRingCat.{0}) (M : ModuleCat.{0} R) (m : M) :
    value ((tildeSelf (R := R)).inv ≫
      (tilde.functor R).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m))) =
      (tilde.toOpen M ⊤).hom m := by
  have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (tilde.toOpen_map_app (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)) ⊤)) (1 : R)
  calc value ((tildeSelf (R := R)).inv ≫
        (tilde.functor R).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)))
      = (((tilde.functor R).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m))).app ⊤).hom
          (value (tildeSelf (R := R)).inv) := value_comp _ _
    _ = (((tilde.functor R).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m))).app ⊤).hom
          ((tilde.toOpen (ModuleCat.of R R) ⊤).hom 1) := by
        rw [value_tildeSelf_inv, toOpen_one]
    _ = (tilde.toOpen M ⊤).hom ((ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)).hom 1) := h₂
    _ = (tilde.toOpen M ⊤).hom m := by
        rw [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]

private theorem value_symbolSection (e : symbols B s) :
    value (symbolSection e) =
      (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (symbols B s)) ⊤).hom e :=
  value_spanSection (CommRingCat.of B) (ModuleCat.of B (symbols B s)) e

set_option backward.isDefEq.respectTransparency false in
private theorem localPullbackOn_top {X Y : Scheme.{0}} (f : X ⟶ Y) (L : Y.Modules)
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) (x : Γ(L, ⊤)) :
    localPullbackOn f L ⊤ ⊤ h x = globalPullbackUnit f L x :=
  ConcreteCategory.congr_hom (((Scheme.Modules.pullback f).obj L).presheaf.map_id _)
    (globalPullbackUnit f L x)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- For a field $k$, commutative $k$-algebras $B$ and $B'$ with $k$-algebra involutions $s$ and
$s'$, a $k$-algebra map $f : B \to B'$ and a coefficient map $C$ of symbol modules along $f$: the
sheaf map of ramification symbols along $f$, the morphism from the pullback along
$\operatorname{Spec} f$ of the sheaf of the symbol module of $(B, s)$ to the sheaf of the symbol
module of $(B', s')$ given by the comparison of pullback with extension of scalars followed by
the map induced by $C$; it sends the pullback of the section of every symbol $e$ to the section
of $C(e)$. -/
public def nativeSymbolSheafMap
    {k : Type} [Field k] {B B' : Type} [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] (s : B ≃ₐ[k] B) (s' : B' ≃ₐ[k] B')
    (f : B →ₐ[k] B') (C : CoefficientMap (s := s) (s' := s') f) : SheafMap f C where
  map := (pullbackTildeIso (CommRingCat.ofHom f.toRingHom)).hom.app
      (ModuleCat.of B (symbols B s)) ≫
    (tilde.functor (CommRingCat.of B')).map (extendedMap f C)
  normalized e := by
    apply value_injective
    rw [value_comp, value_pullbackSection, value_symbolSection, value_symbolSection]
    have hl := localPullbackOn_top (Spec.map (CommRingCat.ofHom f.toRingHom)) (symbolSheaf B s)
      le_rfl ((tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (symbols B s)) ⊤).hom e)
    have hu := (classical_tilde_affine_pullback_source (CommRingCat.of B) (CommRingCat.of B')
      (CommRingCat.ofHom f.toRingHom)).unit_eq (ModuleCat.of B (symbols B s)) e
    have hu' : ((pullbackTildeIso (CommRingCat.ofHom f.toRingHom)).hom.app
          (ModuleCat.of B (symbols B s))).app ⊤
          (globalPullbackUnit (Spec.map (CommRingCat.ofHom f.toRingHom)) (symbolSheaf B s)
            ((tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (symbols B s)) ⊤).hom e)) =
        (tilde.toOpen ((ModuleCat.extendScalars (CommRingCat.ofHom f.toRingHom).hom).obj
            (ModuleCat.of B (symbols B s))) ⊤).hom
          ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map
            (CommRingCat.ofHom f.toRingHom).hom).hom e) := by
      apply (ConcreteCategory.bijective_of_isIso (tilde.isoTop
        ((ModuleCat.extendScalars (CommRingCat.ofHom f.toRingHom).hom).obj
          (ModuleCat.of B (symbols B s)))).inv).injective
      refine hu.trans ?_
      exact (Iso.hom_inv_id_apply (tilde.isoTop
        ((ModuleCat.extendScalars (CommRingCat.ofHom f.toRingHom).hom).obj
          (ModuleCat.of B (symbols B s))))
        ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map
          (CommRingCat.ofHom f.toRingHom).hom).hom e)).symm
    have hφ := ConcreteCategory.congr_hom (tilde.toOpen_map_app (extendedMap f C) ⊤)
      ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map (CommRingCat.ofHom f.toRingHom).hom).hom e)
    calc _ = ((tilde.functor (CommRingCat.of B')).map (extendedMap f C)).app ⊤
          (((pullbackTildeIso (CommRingCat.ofHom f.toRingHom)).hom.app
            (ModuleCat.of B (symbols B s))).app ⊤
            (globalPullbackUnit (Spec.map (CommRingCat.ofHom f.toRingHom)) (symbolSheaf B s)
              ((tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (symbols B s)) ⊤).hom
                e))) := by
          rw [← hl]
          rfl
      _ = ((tilde.functor (CommRingCat.of B')).map (extendedMap f C)).app ⊤
          ((tilde.toOpen ((ModuleCat.extendScalars (CommRingCat.ofHom f.toRingHom).hom).obj
              (ModuleCat.of B (symbols B s))) ⊤).hom
            ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map
              (CommRingCat.ofHom f.toRingHom).hom).hom e)) :=
          congrArg (((tilde.functor (CommRingCat.of B')).map (extendedMap f C)).app ⊤) hu'
      _ = (tilde.toOpen (R := CommRingCat.of B') (ModuleCat.of B' (symbols B' s')) ⊤).hom
          ((extendedMap f C).hom
            ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map
              (CommRingCat.ofHom f.toRingHom).hom).hom e)) := hφ
      _ = _ := congrArg
          (tilde.toOpen (R := CommRingCat.of B') (ModuleCat.of B' (symbols B' s')) ⊤).hom
          (extendedMap_unit f C e)

end WantedExt.AlgebraicGeometry.CameralFoundationModelsWanted
