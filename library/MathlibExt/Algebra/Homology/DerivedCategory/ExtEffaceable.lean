/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Vanishing criteria for Ext groups

We show that every class of positive degree in an Ext group is killed by an epimorphism
(`CategoryTheory.Abelian.Ext.exists_epi_comp_eq_zero`), and that a class which is killed by the
augmentation of a resolution vanishes if the terms of the resolution have no higher Ext groups in
smaller degrees and the complex of morphisms from the resolution is exact at the relevant place
(`CategoryTheory.Abelian.Ext.eq_zero_of_resolution`). This is the dimension shifting argument which
compares Čech cohomology with derived functor cohomology.
-/

public section

universe w v u

namespace CategoryTheory.Abelian.Ext

open Limits DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

omit [HasExt.{w} C] in
/-- A quasi-isomorphism from a complex in nonpositive degrees to an object in degree zero is an
epimorphism in degree zero. -/
theorem epi_f_of_quasiIsoAt {X : C} {K : CochainComplex C ℤ} (hK : IsZero (K.X 1))
    (π : K ⟶ (CochainComplex.singleFunctor C 0).obj X) [QuasiIsoAt π 0] : Epi (π.f 0) := by
  let c := K.iCyclesIso 0 1 (by simp) (hK.eq_of_tgt _ _)
  let α : K.cycles 0 ⟶ X := K.homologyπ 0 ≫ HomologicalComplex.homologyMap π 0 ≫
    (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 X).hom
  have hα : K.iCycles 0 ≫ π.f 0 = α ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).inv := by
    dsimp [α]
    rw [Category.assoc, Category.assoc, HomologicalComplex.homologyπ_naturality_assoc]
    dsimp [CochainComplex.singleFunctor, CochainComplex.singleFunctors]
    rw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom_assoc,
      ← HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles, Iso.hom_inv_id_assoc,
      ← HomologicalComplex.cyclesMap_i]
  have h₁ : Epi (K.iCycles 0 ≫ π.f 0) := by
    rw [hα]
    infer_instance
  exact epi_of_epi (K.iCycles 0) _

/-- **Classes of positive degree are effaceable.** -/
theorem exists_epi_comp_eq_zero {X Y : C} {n : ℕ} (e : Ext X Y (n + 1)) :
    ∃ (X' : C) (p : X' ⟶ X), Epi p ∧ (mk₀ p).comp e (zero_add _) = 0 := by
  let := HasDerivedCategory.standard C
  let s := ((singleFunctors C).shiftIso (n + 1 : ℤ) (-(n + 1)) 0 (by lia)).hom.app Y
  obtain ⟨K, _, π, h, g, hg⟩ := right_fac_of_isStrictlyLE
    (X := (CochainComplex.singleFunctor C 0).obj X)
    (Y := (CochainComplex.singleFunctor C (-(n + 1 : ℤ))).obj Y) (e.hom ≫ s) 0
  have hK : IsZero (K.X 1) := K.isZero_of_isStrictlyLE 0 1 (by lia)
  let i : (CochainComplex.singleFunctor C 0).obj (K.X 0) ⟶ K :=
    HomologicalComplex.mkHomFromSingle (𝟙 _) fun j hj ↦ by
      obtain rfl : 0 + 1 = j := hj
      exact hK.eq_of_tgt _ _
  let p : K.X 0 ⟶ X := π.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom
  have hp : i ≫ π = (CochainComplex.singleFunctor C 0).map p := by
    apply HomologicalComplex.from_single_hom_ext
    refine Eq.trans ?_ (HomologicalComplex.single_map_f_self (.up ℤ) 0 p).symm
    rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f]
    simp [p]
  have hi : i ≫ g = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)).eq_of_tgt _ _
  have : QuasiIso π := by rwa [isIso_Q_map_iff_quasiIso] at h
  have hπ : Epi (π.f 0) := epi_f_of_quasiIsoAt hK π
  refine ⟨K.X 0, p, inferInstance, ?_⟩
  apply homEquiv.injective
  have h₁ : (singleFunctor C 0).map p = Q.map i ≫ Q.map π := by
    rw [← Q.map_comp, hp]
    rfl
  have h₂ : (singleFunctor C 0).map p ≫ e.hom ≫ s = 0 := by
    rw [hg, h₁, Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, hi, Q.map_zero]
  have h₃ : (singleFunctor C 0).map p ≫ e.hom = 0 := by
    rw [← cancel_mono s, Category.assoc, h₂, Limits.zero_comp]
  refine (singleFunctor_map_comp_hom p e).symm.trans (h₃.trans ?_)
  exact (zero_hom ..).symm

/-- **Dimension shifting.** Let `⋯ ⟶ K 1 ⟶ K 0 ⟶ M` be a resolution. A class of degree `i + 1` on
`M` which is killed by the augmentation vanishes if the terms of the resolution have no Ext groups
in the degrees `1, …, i`, and if the complex of morphisms from the resolution is exact at the place
`i + 1`. -/
theorem eq_zero_of_resolution {F : C} (i : ℕ) {M : C} (K : ℕ → C) (ε : K 0 ⟶ M)
    (d : ∀ n, K (n + 1) ⟶ K n) (hε : d 0 ≫ ε = 0) (hd : ∀ n, d (n + 1) ≫ d n = 0) (hε' : Epi ε)
    (h₀ : (ShortComplex.mk _ _ hε).Exact) (h : ∀ n, (ShortComplex.mk _ _ (hd n)).Exact)
    (hK : ∀ n j, j < i → ∀ e : Ext (K n) F (j + 1), e = 0)
    (hF : ∀ z : K (i + 1) ⟶ F, d (i + 1) ≫ z = 0 → ∃ w : K i ⟶ F, d i ≫ w = z)
    (e : Ext M F (i + 1)) (he : (mk₀ ε).comp e (zero_add _) = 0) : e = 0 := by
  let S : ShortComplex C := ShortComplex.mk (kernel.ι ε) ε (kernel.condition ε)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel ε) }
  let q : K 1 ⟶ kernel ε := kernel.lift ε (d 0) hε
  have hq : Epi q := h₀.epi_kernelLift
  have hq' : q ≫ kernel.ι ε = d 0 := kernel.lift_ι _ _ _
  have hdq : d 1 ≫ q = 0 := by
    rw [← cancel_mono (kernel.ι ε), Category.assoc, hq', hd, Limits.zero_comp]
  induction i generalizing M K with
  | zero =>
    obtain ⟨x, rfl⟩ := contravariant_sequence_exact₃ hS F e he (add_zero 1)
    obtain ⟨z, rfl⟩ := addEquiv₀.symm.surjective x
    obtain ⟨w, hw⟩ := hF (q ≫ z) (by
      rw [← Category.assoc]
      exact (congrArg (· ≫ z) hdq).trans Limits.zero_comp)
    have hw' : kernel.ι ε ≫ w = z := by
      rw [← cancel_epi q, ← hw, ← hq', Category.assoc]
    have hz : addEquiv₀.symm z = (mk₀ S.f).comp (mk₀ w) (zero_add 0) := by
      rw [mk₀_comp_mk₀]
      exact congrArg mk₀ hw'.symm
    rw [hz]
    exact hS.extClass_comp_assoc _
  | succ i ih =>
    obtain ⟨x, rfl⟩ := contravariant_sequence_exact₃ hS F e he (n₀ := i + 1) (by lia)
    have hex : (ShortComplex.mk (d 1) q hdq).Exact := by
      let φ : ShortComplex.mk (d 1) q hdq ⟶ ShortComplex.mk (d 1) (d 0) (hd 0) :=
        { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι ε }
      have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
      have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
      have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι ε))
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (h 0)
    have hx : x = 0 :=
      ih (fun n ↦ K (n + 1)) q (fun n ↦ d (n + 1)) hdq (fun n ↦ hd (n + 1)) hq hex
        (fun n ↦ h (n + 1)) (fun n j hj ↦ hK (n + 1) j (by lia)) hF x (hK 1 i (by lia) _)
        { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel q) } hex.epi_kernelLift
        (kernel.lift_ι _ _ _) (by
          rw [← cancel_mono (kernel.ι q), Category.assoc, kernel.lift_ι, hd, Limits.zero_comp])
    rw [hx, comp_zero]

end CategoryTheory.Abelian.Ext
