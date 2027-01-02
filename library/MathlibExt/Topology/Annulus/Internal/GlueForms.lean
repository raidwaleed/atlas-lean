/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.PortedForm
public import MathlibExt.Topology.Annulus.Internal.QuadraticCut
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Cutting forms and comparing glued forms

A form on a module with a basis split into two parts is isometric to the form glued from its two
diagonal blocks along the coupling. Two nonsingular forms glued from the same left part differ by a
hyperbolic form and a form on the two right parts.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N L P K : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup L]
  [AddCommGroup P] [AddCommGroup K] {A : Geo X M} {ε : ℤ}

-- Cutting a form.
theorem QIso.glue_cut (θ : BHom A A) (S : Set A.ι) :
    QIso ε θ (glue (pull (BHom.incl A S) θ) (BHom.id _) (pull (BHom.incl A Sᶜ) θ)
      ((BHom.incl A S).star.comp ((lam ε θ).comp (BHom.incl A Sᶜ)))) := by
  set i₁ := BHom.incl A S
  set i₂ := BHom.incl A Sᶜ
  have h11 : ∀ x, i₁.star (i₁ x) = x := BHom.star_incl_incl S
  have h22 : ∀ x, i₂.star (i₂ x) = x := BHom.star_incl_incl Sᶜ
  have h12 : ∀ x, i₁.star (i₂ x) = 0 := BHom.star_incl_incl_compl S
  have h21 : ∀ x, i₂.star (i₁ x) = 0 := BHom.star_incl_compl_incl S
  have hsum : ∀ x, i₁ (i₁.star x) + i₂ (i₂.star x) = x := BHom.incl_add_incl S
  let Ψ : BHom ((A.sub S).prod (A.sub Sᶜ)) A := i₁.comp (BHom.fst _ _) + i₂.comp (BHom.snd _ _)
  let Ψ' : BHom A ((A.sub S).prod (A.sub Sᶜ)) := (BHom.inl _ _).comp i₁.star + (BHom.inr _ _).comp
    i₂.star
  have hΨ : ∀ y, Ψ y = i₁ y.1 + i₂ y.2 := fun y => rfl
  have hΨ' : ∀ x, Ψ' x = (i₁.star x, i₂.star x) := fun x => by
    change (i₁.star x, 0) + (0, i₂.star x) = _
    simp
  have hΨs : ∀ x, Ψ'.star x = Ψ x := fun x => rfl
  refine ⟨Ψ', Ψ, fun y => ?_, fun x => ?_, -(i₂.comp (i₂.star.comp (θ.comp (i₁.comp i₁.star)))),
    fun x => ?_⟩
  · rw [hΨ, hΨ', BHom.map_add, BHom.map_add, h11, h12, h21, h22, add_zero, zero_add]
  · rw [hΨ', hΨ, hsum]
  · rw [pull_apply, hΨs, hΨ', hΨ]
    simp only [glue, BHom.blocks_apply, BHom.comp_apply, BHom.id_apply, BHom.zero_apply, zero_add,
      pull_apply, lam_apply, BHom.neg_apply, BHom.star_neg, BHom.star_comp, BHom.star_star,
      BHom.map_add, BHom.map_zsmul,
      smul_neg, sub_neg_eq_add]
    conv_rhs => rw [← hsum x]
    simp only [BHom.map_add, h11, h12, h21, h22, add_zero, zero_add]
    have h1 : ∀ y, θ y = i₁ (i₁.star (θ y)) + i₂ (i₂.star (θ y)) := fun y => (hsum _).symm
    rw [h1 (i₁ (i₁.star x)), h1 (i₂ (i₂.star x))]
    simp only [BHom.map_add, h11, h12, h21, h22, add_zero, zero_add]
    abel

-- Two glued forms with the same left part.
private theorem qiso_glue_pair (hε : ε * ε = 1) {C : Geo X L} {B : Geo X N} {E₁ : Geo X P}
    {E₂ : Geo X K} (α : BHom C C)
    (j : BHom B C) (T₁ : BHom E₁ E₁) (π₁ : BHom E₁ B) (T₂ : BHom E₂ E₂) (π₂ : BHom E₂ B)
    (h₂ : IsNonsing ε (glue α j T₂ π₂)) : ∃ ρ : BHom (E₁.prod E₂) (E₁.prod E₂),
      QIso ε (osum (hyp C) ρ) (osum (glue α j T₁ π₁) (-(glue α j T₂ π₂))) := by
  obtain ⟨ν₂, hν1, hν2⟩ := h₂
  set θ₁ := glue α j T₁ π₁
  set θ₂ := glue α j T₂ π₂
  let J : BHom C ((C.prod E₁).prod (C.prod E₂)) := (BHom.inl _ _).comp (BHom.inl C E₁) +
    (BHom.inr _ _).comp (BHom.inl C E₂)
  have hJ : ∀ c, J c = (((c, 0) : L × P), ((c, 0) : L × K)) := fun c => by simp [J]
  have hJs : ∀ z : (L × P) × (L × K), J.star z = z.1.1 + z.2.1 := fun z => rfl
  let S : BHom C ((C.prod E₁).prod (C.prod E₂)) := -((BHom.inr _ _).comp (ν₂.comp (BHom.inl C E₂)))
  have hS : ∀ x, S x = ((0 : L × P), -ν₂ (x, (0 : K))) := fun x => by simp [S]
  let R : BHom (E₁.prod E₂) ((C.prod E₁).prod (C.prod E₂)) :=
    (BHom.inl _ _).comp ((BHom.inr C E₁).comp
    (BHom.fst E₁ E₂)) + (BHom.inr _ _).comp (ν₂.comp (BHom.blocks (j.comp π₁) 0 0 (BHom.id E₂)))
  have hR : ∀ w : P × K, R w = (((0 : L), w.1), ν₂ (j (π₁ w.1), w.2)) := fun w => by simp [R]
  let T : BHom ((C.prod E₁).prod (C.prod E₂)) C := (BHom.fst C E₁).comp (BHom.fst _ _)
  have hT : ∀ y : (L × P) × (L × K), T y = y.1.1 := fun y => rfl
  let Q : BHom ((C.prod E₁).prod (C.prod E₂)) (E₁.prod E₂) := (BHom.inl E₁ E₂).comp
    ((BHom.snd C E₁).comp
    (BHom.fst (C.prod E₁) (C.prod E₂))) + (BHom.inr E₁ E₂).comp
      ((BHom.snd C E₂).comp ((lam ε θ₂).comp
      (BHom.snd (C.prod E₁) (C.prod E₂))) - ε • π₂.star.comp (j.star.comp ((BHom.fst C E₁).comp
        (BHom.fst (C.prod E₁) (C.prod E₂)))))
  have hQ : ∀ y : (L × P) × (L × K), Q y = (y.1.2, (lam ε θ₂ y.2).2 - ε • π₂.star (j.star y.1.1)) :=
      fun y => by
    simp [Q, BHom.sub_apply]
  have hlam : ∀ y : (L × P) × (L × K), lam ε (osum θ₁ (-θ₂)) y = (lam ε θ₁ y.1, -lam ε θ₂ y.2) :=
      fun y => by
    rw [lam_osum, osum_apply, lam_neg, BHom.neg_apply]
  have hl1 : ∀ x : L × P, lam ε θ₁ x = (lam ε α x.1 + j (π₁ x.2), lam ε T₁ x.2 + ε • π₁.star
      (j.star x.1)) :=
    lam_glue α j T₁ π₁
  have hl2 : ∀ x : L × K, lam ε θ₂ x = (lam ε α x.1 + j (π₂ x.2), lam ε T₂ x.2 + ε • π₂.star
      (j.star x.1)) :=
    lam_glue α j T₂ π₂
  refine ⟨_, QIso.of_sublagrangian hε (J := J) (S := S) (R := R) (T := T) (Q := Q) ⟨0, fun c => ?_⟩
    (fun x => ?_) (fun w => ?_) (fun y => ?_) (fun c => ?_) (fun x => ?_) fun w => ?_⟩
  · rw [pull_apply, hJ, hJs]
    simp [θ₁, θ₂, glue]
  · rw [hS, hlam, hJs]
    simp only [BHom.map_zero, BHom.map_neg, neg_neg, hν1]
    simp
  · rw [hR, hlam, hJs]
    simp only [hν1, hl1]
    simp
  · rw [hJ, hT, hS, hR, hQ, hJs, hlam]
    set m := (lam ε θ₁ y.1).1 + (-lam ε θ₂ y.2).1 with hm
    have key : (j (π₁ y.1.2), (lam ε θ₂ y.2).2 - ε • π₂.star (j.star y.1.1)) - (m, (0 : K)) =
        lam ε θ₂ (y.2 - (y.1.1, 0)) := by
      rw [BHom.map_sub, hl2 (y.1.1, 0)]
      refine Prod.ext ?_ ?_
      · simp only [hm, Prod.fst_sub, Prod.fst_neg, hl1, BHom.map_zero, add_zero]
        abel
      · simp only [Prod.snd_sub, BHom.map_zero, zero_add, sub_zero]
    have key2 : ν₂ (j (π₁ y.1.2), (lam ε θ₂ y.2).2 - ε • π₂.star (j.star y.1.1)) - ν₂ (m, 0) =
        y.2 - (y.1.1, 0) := by
      rw [← BHom.map_sub, key, hν2]
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_add]
      linear_combination (norm := module) key2
  · rw [hQ, hJ, hl2]
    simp
  · rw [hQ, hS]
    simp only [BHom.map_neg, hν1]
    simp
  · rw [hQ, hR, hν1]
    simp

-- For `ε * ε = 1`, let two glued forms with the same left part be nonsingular, and let their right
-- parts lie over a half space. If one of them is stably hyperbolic, then so is the other one.
theorem Triv.of_glue_pair {X : Type} [PseudoMetricSpace X] {C : Geo (X × ℝ) L} {B : Geo (X × ℝ) N}
    {E₁ : Geo (X × ℝ) P}
    {E₂ : Geo (X × ℝ) K} (hε : ε * ε = 1) (α : BHom C C) (j : BHom B C) (T₁ : BHom E₁ E₁)
    (π₁ : BHom E₁ B)
    (T₂ : BHom E₂ E₂) (π₂ : BHom E₂ B) (h₁ : IsNonsing ε (glue α j T₁ π₁))
    (h₂ : IsNonsing ε (glue α j T₂ π₂))
    (ht₂ : Triv ε (glue α j T₂ π₂)) {c : ℝ} (hc : ∀ i, c ≤ ((E₁.prod E₂).pos i).2) :
    Triv ε (glue α j T₁ π₁) := by
  obtain ⟨ρ, hρ⟩ := qiso_glue_pair hε α j T₁ π₁ T₂ π₂ h₂
  have hρn : IsNonsing ε ρ := (hρ.isNonsing hε (h₁.osum h₂.neg)).of_osum_right
  have hρt : Triv ε ρ := Triv.of_halfSpace hε (s := 1) (c := c) (Or.inl rfl)
    (fun i => by rw [one_mul]; exact hc i) hρn
  exact (Triv.of_iso hρ.symm ((triv_hyp C).osum hρt)).cancel ht₂.neg

end MathlibExt.Topology.Annulus.Internal
