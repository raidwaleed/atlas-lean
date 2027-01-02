/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Incident
public import MathlibExt.GroupTheory.Kourovka13Problem12.Centralizer
public import MathlibExt.GroupTheory.Kourovka13Problem12.Index
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

/-!
# Automorphisms of a vertex group with a conjugator at every incidence
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Subgroup

universe u

variable {B : Type u} [Group B] {J : Type*}

/- The simultaneous action on all incidence parameters. -/
def pointAction (B : Type u) [Group B] (J : Type*) : MulAut B →* MulAut (J → B) where
  toFun f := MulEquiv.piCongrRight fun _ => f
  map_one' := by ext x i; rfl
  map_mul' f g := by ext x i; rfl

/- A vertex automorphism together with choices of conjugators on each incident subgroup.
The convention is that the inverse of the stored parameter performs the conjugation. -/
def marked (E : J → Subgroup B) : Subgroup ((J → B) ⋊[pointAction B J] MulAut B) where
  carrier := {g | ∀ j, ∀ x ∈ E j, g.left j * g.right x = x * g.left j}
  one_mem' := by intro j x _; change 1 * x = x * 1; simp
  mul_mem' {g h} hg hh := by
    intro j x hx
    change (g.left j * g.right (h.left j)) * g.right (h.right x) =
      x * (g.left j * g.right (h.left j))
    rw [mul_assoc, ← map_mul, hh j x hx, map_mul, ← mul_assoc, hg j x hx, mul_assoc]
  inv_mem' {g} hg := by
    intro j x hx
    change g.right⁻¹ (g.left j)⁻¹ * g.right⁻¹ x = x * g.right⁻¹ (g.left j)⁻¹
    apply g.right.injective
    have he := hg j x hx
    simp only [map_mul, MulAut.apply_inv_self]
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, he, mul_inv_cancel_right]

namespace marked

variable {E : J → Subgroup B}

/- Vertex automorphism underlying a marked automorphism. -/
def aut (E : J → Subgroup B) : marked E →* MulAut B :=
  SemidirectProduct.rightHom.comp (marked E).subtype

/- Parameter at an incidence. -/
def param (g : marked E) (j : J) := g.val.left j

/- Parameters of a product of marked automorphisms. -/
theorem param_mul (g h : marked E) (j : J) :
    param (g * h) j = param g j * aut E g (param h j) := rfl

/- On a marked subgroup, a marked automorphism is conjugation by its parameter. -/
theorem apply_of_mem (g : marked E) (j : J) (x : B) (hx : x ∈ E j) :
    aut E g x = (param g j)⁻¹ * x * param g j := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact g.property j x hx

/- Simultaneous change of vertex basepoint. -/
def diagonal (E : J → Subgroup B) : B →* marked E where
  toFun b := ⟨⟨fun _ => b⁻¹, MulAut.conj b⟩, by
    intro j x _
    change b⁻¹ * (MulAut.conj b x) = x * b⁻¹
    rw [MulAut.conj_apply, mul_assoc b, inv_mul_cancel_left]⟩
  map_one' := by
    apply Subtype.ext; apply SemidirectProduct.ext
    · funext; exact inv_one
    · exact map_one _
  map_mul' a b := by
    apply Subtype.ext; apply SemidirectProduct.ext
    · funext j
      change (a * b)⁻¹ = a⁻¹ * MulAut.conj a b⁻¹
      rw [MulAut.conj_apply]; group
    · exact map_mul _ _ _

/- The kernel of forgetting the incidence parameters is the product of the centralizers. -/
private def kerEquiv (E : J → Subgroup B) : (∀ j, centralizer (E j : Set B)) ≃* (aut E).ker where
  toFun f := ⟨⟨⟨fun j => (f j).val, 1⟩, by
    intro j x hx
    exact (mem_centralizer_iff.mp (f j).property x hx).symm⟩, rfl⟩
  invFun y j := ⟨param y.val j, by
    rw [mem_centralizer_iff]
    intro x hx
    have h : param y.val j * aut E y.val x = x * param y.val j := y.val.property j x hx
    rw [show aut E y.val = 1 from y.property, MulAut.one_apply] at h
    exact h.symm⟩
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext; apply SemidirectProduct.ext
    · rfl
    · exact (show aut E y.val = 1 from y.property).symm
  map_mul' f g := rfl

/- For finitely many finite subgroups of a hyperbolic group, the automorphisms acting on each of
them as conjugations form a subgroup of finite index. -/
theorem image_finiteIndex [Finite J] (hB : Group.IsHyperbolic B) (hE : ∀ j, Finite (E j)) :
    (aut E).range.FiniteIndex := by
  classical
  let H := (aut E).range
  let Q := MulAut B ⧸ H
  let φ (q : Q) : MulAut B := Quotient.out q
  obtain ⟨S, hs, hw⟩ := finite_conjugacy_window hB
  choose p hp using fun (q : Q) (j : J) => hw (E j) (hE j) (φ q)
  have : Finite S := hs.to_subtype
  let code (q : Q) : ∀ j, E j → S := fun j x => ⟨_, hp q j x⟩
  apply finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_injective code
  intro q r h
  have hqr : (φ q)⁻¹ * φ r ∈ H := by
    let a (j : J) := (φ q)⁻¹ (p q j * (p r j)⁻¹)
    refine ⟨⟨⟨a, (φ q)⁻¹ * φ r⟩, ?_⟩, rfl⟩
    intro j x hx
    have he : (p q j)⁻¹ * (φ q x * p q j) = (p r j)⁻¹ * (φ r x * p r j) :=
      congrArg (fun t : S => t.val) (congrFun (congrFun h j) ⟨x, hx⟩)
    change a j * (φ q)⁻¹ (φ r x) = x * a j
    apply (φ q).injective
    simp only [a, map_mul, MulAut.apply_inv_self]
    calc
      _ = p q j * ((p r j)⁻¹ * (φ r x * p r j)) * (p r j)⁻¹ := by group
      _ = _ := by rw [← he]; group
  have he := QuotientGroup.eq.mpr hqr
  simpa [φ, QuotientGroup.out_eq'] using he

/- For word-hyperbolic `B` and finitely many finite incident groups, finite presentation
of the vertex automorphism group implies finite presentation with all parameters retained. -/
theorem finitelyPresented [Finite J] (hB : Group.IsHyperbolic B) (hE : ∀ j, Finite (E j))
    (ha : Group.IsFinitelyPresented (MulAut B)) : Group.IsFinitelyPresented (marked E) := by
  have := image_finiteIndex hB hE
  have := finiteIndex_down (aut E).range ha
  have := fp_pi (fun j => fp_centralizer hB (E j : Set B) (Set.finite_coe_iff.mp (hE j)))
  exact isFinitelyPresented_of_normal _ (.equiv (kerEquiv E))
    (.equiv (QuotientGroup.quotientKerEquivRange (aut E)).symm)

attribute [local instance] normalConj

/- The relative outer group: classes represented by automorphisms acting as inner maps on
each incident subgroup, allowing a different conjugator for each one. -/
def relative (E : J → Subgroup B) : Subgroup (Outer B) :=
  (aut E).range.map (QuotientGroup.mk' (MulAut.conj (G := B)).range)

/- For a hyperbolic group and finitely many finitely generated subgroups, the group of marked
automorphisms is finitely presented if the relative outer group is. -/
theorem fp_relative [Finite J] (hB : Group.IsHyperbolic B) (hE : ∀ j, (E j).FG)
    (hf : Group.IsFinitelyPresented (relative E)) : Group.IsFinitelyPresented (marked E) := by
  let N := (MulAut.conj (G := B)).range
  let A := (aut E).range
  let π := (QuotientGroup.mk' N).domRestrict A
  have hN : N ≤ A := by
    rintro _ ⟨b, rfl⟩
    exact ⟨diagonal E b, rfl⟩
  have hk : π.ker = N.subgroupOf A := by rw [MonoidHom.ker_domRestrict, QuotientGroup.ker_mk']
  have hn := isFinitelyPresented_range_conj hB
  have hk' : Group.IsFinitelyPresented π.ker := by
    rw [hk]
    exact .equiv (subgroupOfEquivOfLe hN).symm
  have hr : π.range = relative E := by
    change ((QuotientGroup.mk' N).comp A.subtype).range = A.map _
    rw [MonoidHom.range_comp, A.range_subtype]
  have : Group.IsFinitelyPresented π.range := hr.symm ▸ hf
  have hA := isFinitelyPresented_of_normal π.ker hk'
    (.equiv (QuotientGroup.quotientKerEquivRange π).symm)
  have hc (j : J) : Group.IsFinitelyPresented (centralizer (E j : Set B)) := by
    obtain ⟨S, hs, hfin⟩ := (Subgroup.fg_iff _).mp (hE j)
    rw [← hs, centralizer_closure]
    exact fp_centralizer hB S hfin
  have := fp_pi hc
  exact isFinitelyPresented_of_normal _ (.equiv (kerEquiv E))
    (.equiv (QuotientGroup.quotientKerEquivRange (aut E)).symm)

end marked

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
