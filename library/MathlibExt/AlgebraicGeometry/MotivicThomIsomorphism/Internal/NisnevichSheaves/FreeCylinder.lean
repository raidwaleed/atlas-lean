/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.SheafCylinder
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.MooreAdditive
public import MathlibExt.AlgebraicGeometry.MotivicRealizationComparisons

/-!
# Reduced free sheaves of a cylinder of pointed spaces

A map of pointed spaces `W' ⟶ W` is a cylinder over `T` if in each degree the simplices of `W'`
away from the basepoint are pairs of a simplex of `W` away from the basepoint and a map to `T`.
Then the simplicial sheaf of reduced free modules of `W'` is the cylinder of the one of `W`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
open CategoryTheory CategoryTheory.Limits Opposite MathlibExt.SpectraSource

/- A based set `S'` is the cylinder of the based set `S` over the set `Λ`. -/
structure IsCyl {S S' Λ : Type*} (s₀ : S) (s₀' : S') (c : S → Λ → S') : Prop where
  base : ∀ f, c s₀ f = s₀'
  surj : ∀ x, x ≠ s₀' → ∃ s f, c s f = x
  inj : ∀ s f s' f', c s f = c s' f' → c s f ≠ s₀' → s = s' ∧ f = f'
  ne : ∀ s f, c s f = s₀' → s = s₀

namespace IsCyl
variable {S S' Λ : Type*} {s₀ : S} {s₀' : S'} {c : S → Λ → S'} (h : IsCyl s₀ s₀' c)

/- The map from the sums indexed by `Λ` to the reduced free module of the cylinder. -/
def toMap : (Λ →₀ ReducedFreeModule ℤ s₀) →ₗ[ℤ] ReducedFreeModule ℤ s₀' :=
  Finsupp.lsum ℕ fun f => ReducedFreeModule.map ℤ (fun s => c s f) (h.base f)

lemma toMap_single (f : Λ) (v : ReducedFreeModule ℤ s₀) : h.toMap (Finsupp.single f v) =
    ReducedFreeModule.map ℤ (fun s => c s f) (h.base f) v := by
  simp [toMap]

open Classical in
/- Its inverse. -/
def invMap : ReducedFreeModule ℤ s₀' →ₗ[ℤ] (Λ →₀ ReducedFreeModule ℤ s₀) :=
  ReducedFreeModule.lift ℤ (fun x => if hx : x = s₀' then 0 else
    Finsupp.single (h.surj x hx).choose_spec.choose (ReducedFreeModule.mk ℤ (h.surj x hx).choose))
      (dite_eq_left rfl)

private lemma invMap_mk (s : S) (f : Λ) : h.invMap (ReducedFreeModule.mk ℤ (c s f)) =
    Finsupp.single f (ReducedFreeModule.mk ℤ s) := by
  rw [invMap, ReducedFreeModule.lift_mk]
  by_cases hx : c s f = s₀'
  · rw [dite_eq_left hx, h.ne s f hx, ReducedFreeModule.mk_self, Finsupp.single_zero]
  · rw [dite_eq_right hx]
    obtain ⟨h₁, h₂⟩ := h.inj _ _ _ _ (h.surj _ hx).choose_spec.choose_spec
      ((h.surj _ hx).choose_spec.choose_spec.trans_ne hx)
    exact congrArg₂ (fun a b => Finsupp.single a (ReducedFreeModule.mk ℤ b)) h₂ h₁

/- The reduced free module of a cylinder is a sum of copies of the original one. -/
theorem bijective : Function.Bijective h.toMap := by
  have h₁ : h.invMap ∘ₗ h.toMap = LinearMap.id := by
    refine Finsupp.lhom_ext' fun f => ReducedFreeModule.linearMap_ext fun s => ?_
    change h.invMap (h.toMap (Finsupp.single f (ReducedFreeModule.mk ℤ s))) =
      Finsupp.single f (ReducedFreeModule.mk ℤ s)
    rw [toMap_single, ReducedFreeModule.map_mk, invMap_mk]
  have h₂ : h.toMap ∘ₗ h.invMap = LinearMap.id := by
    refine ReducedFreeModule.linearMap_ext fun x => ?_
    change h.toMap (h.invMap (ReducedFreeModule.mk ℤ x)) = ReducedFreeModule.mk ℤ x
    by_cases hx : x = s₀'
    · rw [hx, ReducedFreeModule.mk_self, map_zero, map_zero]
    · obtain ⟨s, f, rfl⟩ := h.surj x hx
      rw [invMap_mk, toMap_single, ReducedFreeModule.map_mk]
  exact ⟨Function.LeftInverse.injective (g := h.invMap) (LinearMap.congr_fun h₁),
    Function.RightInverse.surjective (g := h.invMap) (LinearMap.congr_fun h₂)⟩

end IsCyl

/- Induced maps of reduced free modules only depend on the function. -/
lemma reducedMap_congr {S S' : Type*} {s₀ : S} {s₀' : S'} {f g : S → S'} (e : f = g)
    (hf : f s₀ = s₀') (hg : g s₀ = s₀') (v : ReducedFreeModule ℤ s₀) :
    ReducedFreeModule.map ℤ f hf v = ReducedFreeModule.map ℤ g hg v := by
  subst e
  rfl

open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels
open PointedMotivicModels ReducedMotivicCohomologyModels MotivicRealizationComparisons
open EffectiveMotivicComplexModels

variable {k : Type} [Field k]

/- The basepoint in one degree. -/
abbrev basePt (W : PointedSpaces (k := k)) (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ) :
    (W.right.obj U).obj n := ((W.hom.app U).app n) PUnit.unit

section Base
variable {W W' : PointedSpaces (k := k)} (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ)

lemma basePt_map (a : W ⟶ W') : (a.right.app U).app n (basePt W n U) = basePt W' n U :=
  congrArg (fun f => (f.app U).app n PUnit.unit) (Under.w a)

lemma basePt_restrict {U V : (SmoothScheme k)ᵒᵖ} (a : U ⟶ V) :
    (W.right.map a).app n (basePt W n U) = basePt W n V :=
  (congrArg (fun f => f.app n PUnit.unit) (W.hom.naturality a)).symm

lemma basePt_simplex {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) :
    (W.right.obj U).map a (basePt W n U) = basePt W m U :=
  (ConcreteCategory.congr_hom ((W.hom.app U).naturality a) PUnit.unit).symm

end Base

/- A map of pointed spaces that is the projection of a cylinder over `T`. -/
structure PointedCylinder (T : SmoothScheme k) {W W' : PointedSpaces (k := k)} (π : W' ⟶ W) where
  /- The simplex of the cylinder over a simplex and a map to `T`. -/
  c : ∀ (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ), (W.right.obj U).obj n →
    (U.unop ⟶ T) → (W'.right.obj U).obj n
  isCyl : ∀ n U, IsCyl (basePt W n U) (basePt W' n U) (c n U)
  restrict : ∀ n {U V : (SmoothScheme k)ᵒᵖ} (a : U ⟶ V) x f,
    (W'.right.map a).app n (c n U x f) = c n V ((W.right.map a).app n x) (a.unop ≫ f)
  simplex : ∀ {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) U x f,
    (W'.right.obj U).map a (c n U x f) = c m U ((W.right.obj U).map a x) f
  proj : ∀ n U x f, (π.right.app U).app n (c n U x f) = x

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] (F : ReducedFreeNisSystem k)

section Values
variable {W W' : PointedSpaces (k := k)} (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ)

lemma val_inj {u v : ((F.functor.obj W).obj n).obj U}
    (h : (F.valueIso W n U PUnit.unit).hom u = (F.valueIso W n U PUnit.unit).hom v) : u = v :=
  (ConcreteCategory.bijective_of_isIso (F.valueIso W n U PUnit.unit).hom).1 h

lemma val_mk (u : ((F.functor.obj W).obj n).obj U) : (F.valueIso W n U PUnit.unit).inv
    ((F.valueIso W n U PUnit.unit).hom u) = u := (F.valueIso W n U PUnit.unit).hom_inv_id_apply u

/- On sections the functor is the map of reduced free modules. -/
theorem val_map (a : W ⟶ W') (u : ((F.functor.obj W).obj n).obj U) :
    (F.valueIso W' n U PUnit.unit).hom (((F.functor.map a).app n).app U u) =
      ReducedFreeModule.map ℤ ((a.right.app U).app n) (basePt_map n U a)
        ((F.valueIso W n U PUnit.unit).hom u) := by
  have h : (F.valueIso W' n U PUnit.unit).hom.hom.comp
      ((((F.functor.map a).app n).app U).hom.comp (F.valueIso W n U PUnit.unit).inv.hom) =
      ReducedFreeModule.map ℤ ((a.right.app U).app n) (basePt_map n U a) :=
    ReducedFreeModule.linearMap_ext fun x => by
      rw [ReducedFreeModule.map_mk]
      exact F.map_eq W W' a n U PUnit.unit x
  rw [← h]
  exact congrArg (fun z => (F.valueIso W' n U PUnit.unit).hom (((F.functor.map a).app n).app U z))
    (val_mk F n U u).symm

/- Restriction of sections is the map of reduced free modules. -/
theorem val_restrict {U V : (SmoothScheme k)ᵒᵖ} (a : U ⟶ V) (u : ((F.functor.obj W).obj n).obj U) :
    (F.valueIso W n V PUnit.unit).hom (((F.functor.obj W).obj n).map a u) =
      ReducedFreeModule.map ℤ ((W.right.map a).app n) (basePt_restrict n a)
        ((F.valueIso W n U PUnit.unit).hom u) := by
  have h : (F.valueIso W n V PUnit.unit).hom.hom.comp
      ((((F.functor.obj W).obj n).map a).hom.comp (F.valueIso W n U PUnit.unit).inv.hom) =
      ReducedFreeModule.map ℤ ((W.right.map a).app n) (basePt_restrict n a) :=
    ReducedFreeModule.linearMap_ext fun x => by
      rw [ReducedFreeModule.map_mk]
      exact F.restriction_eq W n U V a PUnit.unit PUnit.unit rfl x
  rw [← h]
  exact congrArg (fun z => (F.valueIso W n V PUnit.unit).hom (((F.functor.obj W).obj n).map a z))
    (val_mk F n U u).symm

/- The simplicial structure is the map of reduced free modules. -/
theorem val_simplex {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m)
    (u : ((F.functor.obj W).obj n).obj U) :
    (F.valueIso W m U PUnit.unit).hom (((F.functor.obj W).map a).app U u) =
      ReducedFreeModule.map ℤ ((W.right.obj U).map a) (basePt_simplex U a)
        ((F.valueIso W n U PUnit.unit).hom u) := by
  have h : (F.valueIso W m U PUnit.unit).hom.hom.comp
      ((((F.functor.obj W).map a).app U).hom.comp (F.valueIso W n U PUnit.unit).inv.hom) =
      ReducedFreeModule.map ℤ ((W.right.obj U).map a) (basePt_simplex U a) :=
    ReducedFreeModule.linearMap_ext fun x => by
      rw [ReducedFreeModule.map_mk]
      exact F.simplex_eq W n m a U PUnit.unit PUnit.unit rfl x
  rw [← h]
  exact congrArg (fun z => (F.valueIso W m U PUnit.unit).hom (((F.functor.obj W).map a).app U z))
    (val_mk F n U u).symm

end Values

namespace PointedCylinder
variable {T : SmoothScheme k} {W W' : PointedSpaces (k := k)} {π : W' ⟶ W}
  (h : PointedCylinder T π) (n : SimplexCategoryᵒᵖ)

/- The comparison on sections, on one summand. -/
def summand (U : (SmoothScheme k)ᵒᵖ) (f : U.unop ⟶ T) :
    ((F.functor.obj W).obj n).obj U ⟶ ((F.functor.obj W').obj n).obj U :=
  ModuleCat.ofHom ((F.valueIso W' n U PUnit.unit).inv.hom.comp
    ((ReducedFreeModule.map ℤ (fun x => h.c n U x f) ((h.isCyl n U).base f)).comp
      (F.valueIso W n U PUnit.unit).hom.hom))

lemma summand_val (U : (SmoothScheme k)ᵒᵖ) (f : U.unop ⟶ T)
    (m : ((F.functor.obj W).obj n).obj U) :
    (F.valueIso W' n U PUnit.unit).hom (h.summand F n U f m) =
      ReducedFreeModule.map ℤ (fun x => h.c n U x f) ((h.isCyl n U).base f)
        ((F.valueIso W n U PUnit.unit).hom m) :=
  (F.valueIso W' n U PUnit.unit).inv_hom_id_apply _

/- The comparison of the cylinder of a reduced free presheaf with the reduced free presheaf of the
cylinder. -/
def kappa : (cylinder T).obj ((F.functor.obj W).obj n) ⟶ (F.functor.obj W').obj n where
  app U := cylinderDesc (h.summand F n U)
  naturality U V a := by
    apply cylinder_ext
    intro f m
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, cylinder_map_cyl,
      cylinderDesc_cyl, cylinderDesc_cyl]
    apply val_inj F n V
    rw [summand_val, val_restrict, val_restrict, summand_val, ReducedFreeModule.map_map,
      ReducedFreeModule.map_map]
    exact reducedMap_congr (funext fun x => (h.restrict n a x f).symm) _ _ _

lemma kappa_cyl {U : (SmoothScheme k)ᵒᵖ} (f : U.unop ⟶ T) (m : ((F.functor.obj W).obj n).obj U) :
    (h.kappa F n).app U (cyl _ f m) = h.summand F n U f m := cylinderDesc_cyl _ _ _

/- The comparison is natural in the simplicial degree. -/
lemma kappa_simplex {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) :
    (cylinder T).map ((F.functor.obj W).map a) ≫ h.kappa F m =
      h.kappa F n ≫ (F.functor.obj W').map a := by
  apply NatTrans.ext
  funext U
  apply cylinder_ext
  intro f x
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply,
    cylinder_app_cyl, kappa_cyl, kappa_cyl]
  apply val_inj F m U
  rw [summand_val, val_simplex, val_simplex, summand_val, ReducedFreeModule.map_map,
    ReducedFreeModule.map_map]
  exact reducedMap_congr (funext fun x => (h.simplex a U x f).symm) _ _ _

/- The comparison is compatible with the projections. -/
lemma kappa_proj : h.kappa F n ≫ (F.functor.map π).app n =
    (cylinderProj T).app ((F.functor.obj W).obj n) := by
  apply NatTrans.ext
  funext U
  apply cylinder_ext
  intro f x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, kappa_cyl]
  refine Eq.trans ?_ (cylinderProj_cyl (M := (F.functor.obj W).obj n) f x).symm
  apply val_inj F n U
  rw [val_map, summand_val, ReducedFreeModule.map_map]
  refine (reducedMap_congr (funext fun x => h.proj n U x f) _ rfl _).trans ?_
  exact LinearMap.congr_fun (ReducedFreeModule.map_id ℤ) _

/- The comparison is an isomorphism. -/
instance kappa_isIso : IsIso (h.kappa F n) := by
  have (U : (SmoothScheme k)ᵒᵖ) : IsIso ((h.kappa F n).app U) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let e : ((U.unop ⟶ T) →₀ ((F.functor.obj W).obj n).obj U) →
        ((U.unop ⟶ T) →₀ ReducedFreeModule ℤ (basePt W n U)) :=
      Finsupp.mapRange (F.valueIso W n U PUnit.unit).hom (map_zero _)
    have hv := ConcreteCategory.bijective_of_isIso (F.valueIso W n U PUnit.unit).hom
    have heb : Function.Bijective e :=
      ⟨Finsupp.mapRange_injective _ _ hv.1, Finsupp.mapRange_surjective _ _ hv.2⟩
    have he : ∀ z, (F.valueIso W' n U PUnit.unit).hom ((h.kappa F n).app U z) =
        (h.isCyl n U).toMap (e z) := by
      intro z
      induction z using Finsupp.induction_linear with
      | zero =>
        have h₀ : e 0 = 0 := Finsupp.mapRange_zero
        rw [h₀, map_zero]
        exact (congrArg _ (map_zero ((h.kappa F n).app U).hom)).trans (map_zero _)
      | add z z' hz hz' =>
        have h₀ : e (z + z') = e z + e z' :=
          Finsupp.mapRange_add (fun a b => map_add (F.valueIso W n U PUnit.unit).hom.hom a b) z z'
        refine (congrArg _ (map_add ((h.kappa F n).app U).hom z z')).trans
          ((map_add _ _ _).trans ?_)
        rw [h₀]
        exact (congrArg₂ (· + ·) hz hz').trans (map_add _ _ _).symm
      | single f m =>
        have h₁ : e (Finsupp.single f m) = Finsupp.single f ((F.valueIso W n U PUnit.unit).hom m) :=
          Finsupp.mapRange_single
        change (F.valueIso W' n U PUnit.unit).hom ((h.kappa F n).app U (cyl _ f m)) = _
        rw [h₁, IsCyl.toMap_single, kappa_cyl, summand_val]
    have hb : Function.Bijective fun z => (F.valueIso W' n U PUnit.unit).hom
        ((h.kappa F n).app U z) := by
      rw [show (fun z => (F.valueIso W' n U PUnit.unit).hom ((h.kappa F n).app U z)) =
        (h.isCyl n U).toMap ∘ e from funext he]
      exact (h.isCyl n U).bijective.comp heb
    exact ((ConcreteCategory.bijective_of_isIso
      (F.valueIso W' n U PUnit.unit).hom).of_comp_iff' _).1 hb
  exact NatIso.isIso_of_isIso_app _

end PointedCylinder

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
