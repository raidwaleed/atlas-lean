/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Vanishing of higher Ext by exact covering complexes

Suppose every epimorphism onto an object of a class admits a refinement by an augmented
resolution in the same class, exact also after applying `Hom(-, Y)` in positive degrees.
Effacing an extension by its cycle epimorphism and descending through the kernels of the
resolution then proves higher Ext vanishing. No supply of projectives is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringVanishing

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Abelian
open HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

section Efface

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

private theorem efface_single {L : CochainComplex C ℤ} (hl : IsZero (L.X 0))
    (f : Q.obj ((single C (.up ℤ) 0).obj X) ⟶ Q.obj L) :
    ∃ (V : C) (p : V ⟶ X), Epi p ∧ Q.map ((single C (.up ℤ) 0).map p) ≫ f = 0 := by
  obtain ⟨K, s, hs, g, rfl⟩ := DerivedCategory.right_fac f
  have hq := (isIso_Q_map_iff_quasiIso _ s).1 hs
  let p := K.homologyπ 0 ≫ homologyMap s 0 ≫ (singleObjHomologySelfIso _ _ _).hom
  let t : (single C (.up ℤ) 0).obj (K.cycles 0) ⟶ K :=
    mkHomFromSingle (K.iCycles 0) (by intro j _; exact K.iCycles_d _ _)
  have he : (single C (.up ℤ) 0).map p = t ≫ s := by
    apply from_single_hom_ext
    rw [single_map_f_self, comp_f, show t = _ from rfl, mkHomFromSingle_f]
    unfold p
    simp only [Category.assoc]
    rw [homologyπ_naturality_assoc,
      homologyπ_singleObjHomologySelfIso_hom_assoc, ← singleObjCyclesSelfIso_inv_iCycles,
      Iso.hom_inv_id_assoc, cyclesMap_i]
  have hg : t ≫ g = 0 := by
    apply from_single_hom_ext
    exact hl.eq_of_tgt _ _
  refine ⟨K.cycles 0, p, by unfold p; infer_instance, ?_⟩
  rw [he, Q.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, hg, Q.map_zero]

variable [HasExt.{w} C]

private theorem efface {n : ℕ} (f : Ext.{w} X Y (n + 1)) :
    ∃ (V : C) (p : V ⟶ X), Epi p ∧ (Ext.mk₀ p).comp f (zero_add _) = 0 := by
  let e := ((singleFunctors C).shiftIso (n + 1) (-(n + 1)) 0 (by omega)).app Y
  obtain ⟨V, p, hp, he⟩ := efface_single (L := (single C (.up ℤ) (-(n + 1))).obj Y)
    (isZero_single_obj_X _ _ _ _ (by omega)) (f.hom ≫ e.hom)
  refine ⟨V, p, hp, Ext.homEquiv.injective ?_⟩
  change ((Ext.mk₀ p).comp f (zero_add _)).hom = (0 : Ext.{w} V Y (n + 1)).hom
  rw [← Ext.singleFunctor_map_comp_hom, Ext.zero_hom, ← cancel_mono e.hom,
    Category.assoc, zero_comp]
  exact he

end Efface

/- An exact sequence whose positive terms are in `P`, exact after taking maps to `Y`. -/
structure Resolution (P : ObjectProperty C) (Y : C) where
  /- The terms. -/
  obj : ℕ → C
  /- The differentials. -/
  d : ∀ n, obj (n + 1) ⟶ obj n
  /- The positive terms lie in `P`. -/
  good : ∀ n, P (obj (n + 1))
  /- Consecutive differentials compose to zero. -/
  sq : ∀ n, d (n + 1) ≫ d n = 0
  /- The sequence is exact. -/
  exact : ∀ n, (ShortComplex.mk _ _ (sq n)).Exact
  /- The sequence stays exact after taking maps to `Y`. -/
  dual : ∀ n (f : obj (n + 2) ⟶ Y), d (n + 2) ≫ f = 0 →
    ∃ g : obj (n + 1) ⟶ Y, d (n + 1) ≫ g = f

namespace Resolution

variable {P : ObjectProperty C} (R : Resolution P Y)

private abbrev onto (n : ℕ) : R.obj (n + 2) ⟶ kernel (R.d n) :=
  kernel.lift _ (R.d (n + 1)) (R.sq n)

private instance onto_epi (n : ℕ) : Epi (R.onto n) := (R.exact n).epi_kernelLift

private def kernelSequence (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (kernel.ι (R.d n)) (R.d n) (kernel.condition _)

private theorem kernelSequence_exact (n : ℕ) [Epi (R.d n)] : (R.kernelSequence n).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel (R.kernelSequence n) (kernelIsKernel (R.d n))
  mono_f := inferInstanceAs (Mono (kernel.ι (R.d n)))
  epi_g := inferInstanceAs (Epi (R.d n))

private def step (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (kernel.ι (R.d (n + 1))) (R.onto n) (by
    rw [← cancel_mono (kernel.ι (R.d n)), Category.assoc, onto, kernel.lift_ι,
      kernel.condition, zero_comp])

private theorem step_exact (n : ℕ) : (R.step n).ShortExact := by
  refine { exact := ?_, mono_f := inferInstanceAs (Mono (kernel.ι (R.d (n + 1)))),
           epi_g := inferInstanceAs (Epi (R.onto n)) }
  have h : (R.kernelSequence (n + 1)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (R.d (n + 1)))
  let φ : R.step n ⟶ R.kernelSequence (n + 1) :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι (R.d n)) (by simp [step, kernelSequence])
      (by simp [step, kernelSequence, onto])
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 (kernel (R.d (n + 1)))))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 (R.obj (n + 2))))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι (R.d n)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h

private theorem extend (n : ℕ) (f : kernel (R.d n) ⟶ Y) :
    ∃ g : R.obj (n + 1) ⟶ Y, kernel.ι (R.d n) ≫ g = f := by
  have hz : R.d (n + 2) ≫ R.onto n ≫ f = 0 := by
    have h : R.d (n + 2) ≫ R.onto n = 0 := by
      rw [← cancel_mono (kernel.ι (R.d n)), Category.assoc, onto, kernel.lift_ι, R.sq, zero_comp]
    rw [← Category.assoc, h, zero_comp]
  obtain ⟨g, hg⟩ := R.dual n _ hz
  exact ⟨g, by rw [← cancel_epi (R.onto n), ← Category.assoc, onto, kernel.lift_ι]; exact hg⟩

variable [HasExt.{w} C]

private theorem extendClass (q : ℕ) (hP : ∀ V, P V → ∀ d : ℕ, 0 < d → d ≤ q →
    ∀ x : Ext.{w} V Y d, x = 0) (n : ℕ) (b : Ext.{w} (kernel (R.d n)) Y q) :
    ∃ a : Ext.{w} (R.obj (n + 1)) Y q,
      (Ext.mk₀ (kernel.ι (R.d n))).comp a (zero_add q) = b := by
  induction q generalizing n with
  | zero =>
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).surjective b
    obtain ⟨t, ht⟩ := R.extend n a
    exact ⟨Ext.mk₀ t, by rw [Ext.mk₀_comp_mk₀, ht]⟩
  | succ q ih =>
    have hv := hP _ (R.good (n + 1)) _ (by omega) le_rfl
    obtain ⟨c, hc⟩ := Ext.contravariant_sequence_exact₃ (R.step_exact n) Y b
      (hv _) (show 1 + q = q + 1 by omega)
    obtain ⟨a, ha⟩ := ih (fun V hV d hd hd' => hP V hV d hd (by omega)) (n + 1) c
    change (Ext.mk₀ (R.step n).f).comp a (zero_add q) = c at ha
    refine ⟨0, ?_⟩
    rw [← hc, ← ha]
    simp

private theorem kill (q : ℕ) (hP : ∀ V, P V → ∀ d : ℕ, 0 < d → d ≤ q →
    ∀ x : Ext.{w} V Y d, x = 0) (n : ℕ) [Epi (R.d n)]
    (x : Ext.{w} (R.obj n) Y (q + 1))
    (hx : (Ext.mk₀ (R.d n)).comp x (zero_add _) = 0) : x = 0 := by
  obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₃ (R.kernelSequence_exact n) Y x hx
    (show 1 + q = q + 1 by omega)
  obtain ⟨a, ha⟩ := R.extendClass q hP n b
  change (Ext.mk₀ (R.kernelSequence n).f).comp a (zero_add q) = b at ha
  rw [← hb, ← ha]
  simp

end Resolution

variable {P : ObjectProperty C}

/- Epimorphisms onto objects of `P` are refined by the first map of a `Resolution P Y`. -/
def Refines (P : ObjectProperty C) (Y : C) : Prop :=
  ∀ (X : C), P X → ∀ (V : C) (p : V ⟶ X), Epi p →
    ∃ (R : Resolution P Y) (e : R.obj 0 ≅ X) (t : R.obj 1 ⟶ V),
      Epi (R.d 0) ∧ R.d 0 ≫ e.hom = t ≫ p

/- If `Refines P Y`, the positive extension groups of objects of `P` by `Y` vanish. -/
theorem vanishing [HasExt.{w} C] (h : Refines P Y) (n : ℕ) (hn : 0 < n)
    (hX : P X) (x : Ext.{w} X Y n) : x = 0 := by
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    obtain _ | q := n
    · omega
    obtain ⟨V, p, hp, hx⟩ := efface x
    obtain ⟨R, e, t, hd, he⟩ := h X hX V p hp
    have hl : ∀ V, P V → ∀ d : ℕ, 0 < d → d ≤ q → ∀ y : Ext.{w} V Y d, y = 0 :=
      fun V hV d hd hd' y => ih d (by omega) hd hV y
    have hz := R.kill q hl 0 ((Ext.mk₀ e.hom).comp x (zero_add _)) (by
      rw [Ext.mk₀_comp_mk₀_assoc, he, ← Ext.mk₀_comp_mk₀_assoc, hx, Ext.comp_zero])
    have h' := congrArg (fun y : Ext.{w} (R.obj 0) Y (q + 1) =>
      (Ext.mk₀ e.inv).comp y (zero_add _)) hz
    simp only [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] at h'
    exact h'

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringVanishing
