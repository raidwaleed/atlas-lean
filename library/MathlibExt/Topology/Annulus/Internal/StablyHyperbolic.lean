/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.QuadraticModule
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Stably hyperbolic forms

A form is stably hyperbolic if it becomes hyperbolic after adding a hyperbolic form. Orthogonal sums
and negatives of stably hyperbolic forms are stably hyperbolic, and stably hyperbolic summands can
be cancelled.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N L K : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup L] [AddCommGroup K]
  {A : Geo X M} {B : Geo X N} {C : Geo X L} {k : Geo X K} {ε : ℤ}

-- The symmetrisation of the negative of a form.
@[simp] theorem lam_neg (θ : BHom A A) : lam ε (-θ) = -lam ε θ := by
  ext x
  simp only [lam_apply, BHom.neg_apply, BHom.star_neg]
  module

-- The negative of a nonsingular form is nonsingular.
theorem IsNonsing.neg {θ : BHom A A} (h : IsNonsing ε θ) : IsNonsing ε (-θ) := by
  obtain ⟨ν, h1, h2⟩ := h
  exact ⟨-ν, fun x => by rw [lam_neg, BHom.neg_apply, BHom.neg_apply, BHom.map_neg, neg_neg, h1],
      fun x => by
    rw [lam_neg, BHom.neg_apply, BHom.neg_apply, BHom.map_neg, neg_neg, h2]⟩

-- The sum of a form and its negative is hyperbolic.
theorem QIso.osum_neg (hε : ε * ε = 1) {θ : BHom A A} (h : IsNonsing ε θ) :
    QIso ε (Internal.osum θ (-θ)) (hyp A) := by
  obtain ⟨ν, h1, h2⟩ := h
  refine (QIso.of_lagrangian hε (J := BHom.inl A A + BHom.inr A A) (S := (BHom.inl A A).comp ν)
    (T := BHom.snd A A)
    ⟨0, fun x => by simp⟩ (fun x => ?_) fun x => ?_).symm
  · rw [lam_osum]
    simp [-lam_apply, h1]
  · rw [lam_osum, lam_neg]
    simp only [BHom.add_apply, BHom.inl_apply, BHom.inr_apply, BHom.snd_apply, BHom.comp_apply,
      BHom.star_add, BHom.star_inl, BHom.star_inr, BHom.fst_apply, osum_apply, BHom.neg_apply,
      BHom.map_add, BHom.map_neg, h2, Prod.mk_add_mk, add_zero,
      zero_add]
    exact Prod.ext (by simp) (by simp)

-- The form `θ` becomes hyperbolic after adding a hyperbolic form.
@[nolint docBlame]
def Triv (ε : ℤ) (θ : BHom A A) : Prop :=
    ∃ (K : Type) (_ : AddCommGroup K) (k : Geo X K) (K' : Type) (_ : AddCommGroup K')
  (k' : Geo X K'), QIso ε (osum θ (hyp k)) (hyp k')

-- A form that is isometric to a stably hyperbolic one is stably hyperbolic.
theorem Triv.of_iso {θ : BHom A A} {θ' : BHom B B} (h : QIso ε θ θ') (h' : Triv ε θ') :
    Triv ε θ := by
  obtain ⟨K, _, k, K', _, k', h1⟩ := h'
  exact ⟨K, _, k, K', _, k', (h.osum (.refl _)).trans h1⟩

-- Hyperbolic forms are stably hyperbolic.
theorem triv_hyp (A : Geo X M) : Triv ε (hyp A) := ⟨M, _, A, M × M, _, A.prod A, .hyp_prod A A⟩

-- Exchange of the two middle summands.
private theorem QIso.osum_osum_comm {P : Type} [AddCommGroup P] {D : Geo X P} (θ₁ : BHom A A)
    (θ₂ : BHom B B) (θ₃ : BHom C C)
    (θ₄ : BHom D D) : QIso ε (Internal.osum (Internal.osum θ₁ θ₂) (Internal.osum θ₃ θ₄))
      (Internal.osum (Internal.osum θ₁ θ₃) (Internal.osum θ₂ θ₄)) := by
  have h1 := QIso.osum_assoc (ε := ε) θ₁ θ₂ (Internal.osum θ₃ θ₄)
  have h2 := (QIso.osum_assoc (ε := ε) θ₂ θ₃ θ₄).symm
  have h3 := (QIso.osum_comm (ε := ε) θ₂ θ₃).osum (.refl θ₄)
  have h4 := QIso.osum_assoc (ε := ε) θ₃ θ₂ θ₄
  have h5 := (QIso.osum_assoc (ε := ε) θ₁ θ₃ (Internal.osum θ₂ θ₄)).symm
  exact h1.trans (((QIso.refl θ₁).osum ((h2.trans h3).trans h4)).trans h5)

-- The orthogonal sum of two stably hyperbolic forms is stably hyperbolic.
theorem Triv.osum {θ : BHom A A} {θ' : BHom B B} (h : Triv ε θ) (h' : Triv ε θ') :
    Triv ε (osum θ θ') := by
  obtain ⟨K₁, _, k₁, K₁', _, k₁', h1⟩ := h
  obtain ⟨K₂, _, k₂, K₂', _, k₂', h2⟩ := h'
  exact ⟨K₁ × K₂, _, k₁.prod k₂, K₁' × K₂', _, k₁'.prod k₂',
    (((QIso.refl _).osum (QIso.hyp_prod k₁ k₂).symm).trans
    (.osum_osum_comm _ _ _ _)).trans ((h1.osum h2).trans (.hyp_prod _ _))⟩

-- Cancellation.
theorem Triv.cancel {θ : BHom A A} {θ' : BHom B B} (h : Triv ε (Internal.osum θ θ'))
    (h' : Triv ε θ') : Triv ε θ := by
  obtain ⟨K₁, _, k₁, K₁', _, k₁', h1⟩ := h
  obtain ⟨K₂, _, k₂, K₂', _, k₂', h2⟩ := h'
  refine ⟨K₂' × K₁, _, k₂'.prod k₁, K₁' × K₂, _, k₁'.prod k₂, ?_⟩
  -- add the hyperbolic form of `k₁` and of `k₂`
  have h3 : QIso ε (Internal.osum θ (hyp (k₂'.prod k₁)))
      (Internal.osum θ (Internal.osum (Internal.osum θ' (hyp k₂)) (hyp k₁))) :=
    (QIso.refl θ).osum ((QIso.hyp_prod _ _).symm.trans (h2.symm.osum (.refl _)))
  have h4 : QIso ε (Internal.osum (Internal.osum θ' (hyp k₂)) (hyp k₁))
      (Internal.osum θ' (Internal.osum (hyp k₁) (hyp k₂))) :=
    (QIso.osum_assoc _ _ _).trans ((QIso.refl _).osum (.osum_comm _ _))
  have h5 : QIso ε (Internal.osum θ (Internal.osum θ' (Internal.osum (hyp k₁) (hyp k₂))))
      (Internal.osum (Internal.osum (Internal.osum θ θ') (hyp k₁)) (hyp k₂)) :=
    (QIso.osum_assoc _ _ _).symm.trans (QIso.osum_assoc _ _ _).symm
  exact ((h3.trans ((QIso.refl θ).osum h4)).trans h5).trans
    ((h1.osum (.refl _)).trans (.hyp_prod _ _))

-- A form is stably hyperbolic if its orthogonal sum with a hyperbolic form is stably hyperbolic.
theorem Triv.of_osum_hyp {θ : BHom A A} (h : Triv ε (Internal.osum θ (hyp k))) : Triv ε θ :=
    h.cancel (triv_hyp k)

-- The negative of a stably hyperbolic form is stably hyperbolic.
theorem Triv.neg {θ : BHom A A} (h : Triv ε θ) : Triv ε (-θ) := by
  obtain ⟨K, _, k, K', _, k', U, V, h1, h2, h3⟩ := h
  have h4 : ∀ {P : Type} [AddCommGroup P] (D : Geo X P), QIso ε (-hyp D) (hyp D) := fun D =>
    ⟨BHom.blocks (BHom.id D) 0 0 (-BHom.id D), BHom.blocks (BHom.id D) 0 0 (-BHom.id D), fun x => by
      simp, fun x => by simp,
      0, fun x => by ext <;> simp⟩
  refine ⟨K, _, k, K', _, k', (((QIso.refl (-θ)).osum (h4 k).symm).trans ?_).trans (h4 k')⟩
  obtain ⟨χ, h5⟩ := h3
  refine ⟨U, V, h1, h2, -χ, fun x => ?_⟩
  have h6 := h5 x
  have h7 : ∀ x, Internal.osum (-θ) (-hyp k) x = -Internal.osum θ (hyp k) x :=
    fun x => by ext <;> simp
  have h8 : pull U (-hyp k') x = -pull U (hyp k') x := by
    simp only [pull_apply, BHom.neg_apply, BHom.map_neg]
  rw [h7, h8, h6]
  simp only [BHom.neg_apply, BHom.star_neg]
  module

end MathlibExt.Topology.Annulus.Internal
