/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticExtensionSections

import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# Denominators of a function on an affine open subset

Let `b` be a function on an affine open subset `W` of a separated complex scheme. If the analytic
pullback is left exact, every holomorphic function whose product with `b` extends holomorphically is
locally a combination, with holomorphic coefficients, of regular functions with the same property.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticExtension

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AffineModuleVanishing
open MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
open MathlibExt.AlgebraicGeometry.AnalyticLocalParameters
open MathlibExt.AlgebraicGeometry.AnalyticPullbackSections
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction
open LocalFunctions

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d]

variable (X d) in
/-- The module of all complex functions on the complex points. -/
def allFunctions : LocalFunctions X d Unit where
  pred U c := ∀ i p, p ∉ U → c i p = 0
  support h := h
  zero U := fun _ _ _ ↦ rfl
  add {U c c'} h h' i p hp := by
    change c i p + c' i p = 0
    rw [h i p hp, h' i p hp, add_zero]
  smul {U c} h a i p hp := by
    change total a p * c i p = 0
    rw [h i p hp, mul_zero]
  restr {U V} hV {c} h i p hp := cut_of_notMem _ _ hp
  glue {U c} h _ := h

theorem allFunctions_pred_iff {U : Opens (space X)} {c : Unit → space X → ℂ} :
    (allFunctions X d).pred U c ↔ ∀ i p, p ∉ U → c i p = 0 := by
  exact Iff.rfl

theorem pred_top_allFunctions (c : Unit → space X → ℂ) : (allFunctions X d).pred ⊤ c :=
  allFunctions_pred_iff.2 fun _ _ h ↦ (h trivial).elim

variable [RegularFunctions X d]

/-! ### Values of sections of the pullback of the structure sheaf -/

variable (X d) in
/-- The canonical map from the analytic pullback of the structure sheaf of `X` to the sheaf of
holomorphic functions, where the complex points of `X` carry a complex manifold structure of
dimension `d` for which regular functions are holomorphic. -/
private def unitValueMap :
    (pullback X d).obj (unitModule X.left) ⟶ SheafOfModules.unit (holomorphicRingSheaf X d) :=
  SheafOfModules.pullbackObjUnitToUnit (ringMap X d)

/-- Assume that the complex points of `X` carry a complex manifold structure of dimension `d` for
which regular functions are holomorphic. On an open set `N` contained in the analytic open set of
`V`, the canonical map `unitValueMap` sends the pullback of a regular function `r` on `V` to `r` as
a holomorphic function on `N`. -/
private theorem unitValueMap_res_can {V : X.left.Opens} {N : Opens (space X)}
    (h : N ≤ analyticOpen X V) (r : Γ(X.left, V)) : (unitValueMap X d).val.app (op N)
      (res _ h (can (d := d) (F := unitModule X.left) (V := V) r)) = regularOn d h r := by
  rw [app_res, regularOn_apply, regular_def]
  exact congrArg ((holomorphicRingSheaf X d).obj.map (homOfLE h).op) (homEquiv_symm_app_can
    (SheafOfModules.unitToPushforwardObjUnit (ringMap X d)) r)

/-! ### Denominators -/

variable {Z : Scheme.{0}} {f : Z ⟶ X.left} [IsOpenImmersion f]

variable (X d) in
/-- The constant function one as a section of the analytic pullback of the structure sheaf. -/
private def oneSec (N : Opens (space X)) :
    ((pullback X d).obj (unitModule X.left)).val.obj (op N) :=
  res _ (show N ≤ analyticOpen X ⊤ from fun _ _ ↦ trivial)
    (can (d := d) (F := unitModule X.left) (V := ⊤) (1 : Γ(X.left, ⊤)))

private theorem map_unitTo_oneSec (b : Γ(X.left, f.opensRange)) (N : Opens (space X)) :
    ((pullback X d).map (unitTo f b)).val.app (op N) (oneSec X d N) = gsec d b N := by
  have h₂ : ((pullback X d).map (unitTo f b)).val.app _
      (can (d := d) (F := unitModule X.left) (V := ⊤) (1 : Γ(X.left, ⊤))) = can (glob f b ⊤) :=
    (can_map (unitTo f b) (V := ⊤) (1 : Γ(X.left, ⊤))).symm.trans
      (congrArg can (unitTo_app_one b ⊤))
  rw [oneSec, app_res, h₂]
  exact res_can_glob b _

/-- Let `c` be a holomorphic function whose product with the function `b` on the image of the open
immersion extends to a holomorphic function `s`. Near every point, a property of functions that is
stable under sums and under products with holomorphic functions holds for `c` if it holds for the
regular functions whose product with `b` extends to a regular function. -/
theorem denominator_induction [IsSeparated X.hom] [PreservesFiniteLimits (pullback X d)]
    (hf : IsAffineOpen f.opensRange) (b : Γ(X.left, f.opensRange)) {N : Opens (space X)}
    {c s : space X → ℂ} (hc : HolOn X d N c) (hs : HolOn X d N s)
    (h : ∀ q ∈ N, ComplexPoints.Mem q f.opensRange → c q * ev b q = s q) {p : space X}
    (hp : p ∈ N) : ∃ (N' : Opens (space X)) (V : X.left.Opens), p ∈ N' ∧ N' ≤ N ∧
      N' ≤ analyticOpen X V ∧ ∀ Q : (space X → ℂ) → Prop,
        (∀ r s' : Γ(X.left, V), (show X.left.ringCatSheaf.obj.obj (op V) from r) • glob f b V =
          (show X.left.ringCatSheaf.obj.obj (op V) from s') • glob f 1 V → Q (ev r)) →
        Q 0 → (∀ u v, Q u → Q v → Q fun q ↦ u q + v q) →
        (∀ e u, HolOn X d N' e → Q u → Q fun q ↦ e q * u q) →
        (∀ u v, (∀ q ∈ N', v q = u q) → Q u → Q v) → Q c := by
  let O : X.left.Modules := unitModule X.left
  let F₂ : X.left.Modules := O ⊞ O
  let φ : F₂ ⟶ extFun f := biprod.fst ≫ unitTo f b - biprod.snd ≫ unitTo f 1
  obtain ⟨a, ha⟩ := exists_section hc
  obtain ⟨a', ha'⟩ := exists_section hs
  let y : ((pullback X d).obj F₂).val.obj (op N) :=
    ((pullback X d).map (biprod.inl : O ⟶ F₂)).val.app (op N) (a • oneSec X d N) +
      ((pullback X d).map (biprod.inr : O ⟶ F₂)).val.app (op N) (a' • oneSec X d N)
  have hcomp {G₁ G₂ G₃ : X.left.Modules} (α : G₁ ⟶ G₂) (β : G₂ ⟶ G₃)
      (x : ((pullback X d).obj G₁).val.obj (op N)) :
      ((pullback X d).map β).val.app (op N) (((pullback X d).map α).val.app (op N) x) =
        ((pullback X d).map (α ≫ β)).val.app (op N) x := by
    rw [Functor.map_comp]
    rfl
  have hfst : ((pullback X d).map (biprod.fst : F₂ ⟶ O)).val.app (op N) y = a • oneSec X d N := by
    rw [map_add, hcomp, hcomp, biprod.inl_fst, biprod.inr_fst, CategoryTheory.Functor.map_id,
      Functor.map_zero]
    exact add_zero _
  have hy : ((pullback X d).map φ).val.app (op N) y = 0 := by
    have h₁ : ((pullback X d).map φ).val.app (op N) y =
        a • gsec d b N - a' • gsec d 1 N := by
      rw [map_add, hcomp, hcomp, show biprod.inl ≫ φ = unitTo f b by simp [φ, F₂, O],
        show biprod.inr ≫ φ = -unitTo f 1 by simp [φ, F₂, O], Functor.map_neg, sub_eq_add_neg,
        ← map_unitTo_oneSec, ← map_unitTo_oneSec, ← map_smul, ← map_smul]
      rfl
    rw [h₁]
    refine eq_zero_of_valueMap (E := allFunctions X d) hf (fun _ ↦ pred_top_allFunctions _) _
      fun q hq ↦ ?_
    rw [map_sub, fam_sub]
    change fam _ () q - fam _ () q = 0
    rw [fam_valueMap_smul, fam_valueMap_smul, fam_valueMap_gsec hf _ b _ hq,
      fam_valueMap_gsec hf _ 1 _ hq, ha q hq, ha' q hq]
    by_cases hqW : ComplexPoints.Mem q f.opensRange
    · rw [ev_one hqW, mul_one, h q hq hqW, sub_self]
    · rw [ev_of_notMem _ hqW, ev_of_notMem _ hqW, mul_zero, mul_zero, sub_self]
  obtain ⟨N', hpN', hN', V, hV, hy'⟩ := exists_mem_span_ker φ y hy hp
  refine ⟨N', V, hpN', hN', hV, fun Q hQ hQ₀ hQa hQm hQc ↦ ?_⟩
  -- The first component of a section, as a holomorphic function.
  let ψ := (pullback X d).map (biprod.fst : F₂ ⟶ O) ≫ unitValueMap X d
  have key : Q (total (ψ.val.app (op N') (res _ hN' y))) := by
    refine Submodule.span_induction (p := fun t _ ↦ Q (total (ψ.val.app (op N') t)))
      ?_ ?_ ?_ ?_ hy'
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      let r : Γ(X.left, V) := (biprod.fst : F₂ ⟶ O).val.app (op V) x
      let s' : Γ(X.left, V) := (biprod.snd : F₂ ⟶ O).val.app (op V) x
      refine hQc (ev r) _ (fun q hq ↦ ?_) (hQ r s' ?_)
      · change total ((unitValueMap X d).val.app (op N')
          (((pullback X d).map (biprod.fst : F₂ ⟶ O)).val.app (op N') (res _ hV (can x)))) q = _
        rw [app_res, ← can_map]
        exact (congrArg (total · q) (unitValueMap_res_can hV r)).trans (total_regularOn hV r hq)
      · have h₁ : (unitTo f b).val.app (op V) r - (unitTo f 1).val.app (op V) s' = 0 := hx
        exact (unitTo_app b r).symm.trans ((sub_eq_zero.1 h₁).trans (unitTo_app 1 s'))
    · refine hQc 0 _ (fun q hq ↦ ?_) hQ₀
      rw [map_zero]
      exact (total_of_mem _ hq).trans (map_zero _)
    · intro t t' _ _ ht ht'
      refine hQc _ _ (fun q _ ↦ ?_) (hQa _ _ ht ht')
      rw [map_add]
      exact total_add _ _ q
    · intro e t _ ht
      refine hQc _ _ (fun q _ ↦ ?_) (hQm (total e) _ (holOn_total e) ht)
      rw [map_smul]
      exact total_mul _ _ q
  refine hQc _ _ (fun q hq ↦ ?_) key
  have h₁ : ψ.val.app (op N) y = a := by
    change (unitValueMap X d).val.app (op N)
      (((pullback X d).map (biprod.fst : F₂ ⟶ O)).val.app (op N) y) = a
    rw [hfst, map_smul, oneSec, unitValueMap_res_can, map_one]
    exact mul_one a
  rw [app_res, h₁]
  exact (ha q (hN' hq)).symm.trans (total_map hN' a hq).symm

end MathlibExt.AlgebraicGeometry.AnalyticExtension
