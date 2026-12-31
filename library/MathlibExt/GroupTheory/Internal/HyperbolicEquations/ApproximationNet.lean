/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.GuardedResolution
public import MathlibExt.GroupTheory.TreeAction.Internal.Cocycle

/-!
# Assembling approximate representations over marked subgroups
-/

@[expose] public section

open MathlibExt.GroupTheory.Shortening.Internal

universe v

open Set Filter

namespace MathlibExt.GroupTheory.TreeAction.Internal

namespace Approx

variable {G : Type v} [Group G] (N : Approx G) {A B E : Subgroup G}

-- Pairwise commutativity in the subgroup.
def IsAbelian (E : Subgroup G) : Prop := ∀ x ∈ E, ∀ y ∈ E, Commute x y

-- Non-finitely generated abelian subgroups with an element of infinite order.
def Testable (E : Subgroup G) : Prop :=
  IsAbelian E ∧ ¬ E.FG ∧ ∃ x ∈ E, ¬ IsOfFinOrder x

variable {N}

-- Eventual agreement on the whole subgroup after transport by a conjugator.
def Align (a : N.Lift A) (b : N.Lift B) (g : G) (E : Subgroup G) : Prop :=
  ∀ᶠ i in N.l, ∀ x ∈ E, b.val (g * x * g⁻¹) i = N.rep g i * a.val x i * (N.rep g i)⁻¹

-- Alignment on the testable subgroups shared up to conjugation.
def Compatible (a : N.Lift A) (b : N.Lift B) : Prop :=
  ∀ (g : G) (E : Subgroup G), Testable E → E ≤ A →
    E.map (MulAut.conj g).toMonoidHom ≤ B → Align a b g E

-- A lift preserves the identity at every index.
theorem Lift.one (a : N.Lift A) (i : N.I) : a.val 1 i = 1 := by
  have h := a.mul 1 A.one_mem 1 A.one_mem i
  rw [one_mul] at h
  exact mul_eq_left.mp h.symm

-- A lift preserves inverses on its subgroup at every index.
theorem Lift.inv (a : N.Lift A) (x : G) (hx : x ∈ A) (i : N.I) :
    a.val x⁻¹ i = (a.val x i)⁻¹ := by
  have h := a.mul x⁻¹ (A.inv_mem hx) x hx i
  rw [inv_mul_cancel, a.one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

-- The conjugation identity for a pair of lifts holds eventually at one element.
theorem Lift.align_single (a : N.Lift A) (b : N.Lift B) (g x : G)
    (hx : x ∈ A) (hy : g * x * g⁻¹ ∈ B) :
    ∀ᶠ i in N.l, b.val (g * x * g⁻¹) i = N.rep g i * a.val x i * (N.rep g i)⁻¹ := by
  filter_upwards [a.near x hx, b.near _ hy, N.mul g x, N.mul (g * x) g⁻¹, N.inv g]
    with i h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₄, h₃, h₅]

end Approx

open Approx

-- The extension property for compatible lifts on the marked subgroups.
def Assembles {G : Type v} [Group G] (M : Set (Subgroup G)) : Prop :=
  ∀ N : Approx G, ∀ a : ∀ A : M, N.Lift A.val, (∀ A B, Compatible (a A) (a B)) →
    ∃ b : N.Lift ⊤, ∀ A : M, ∀ᶠ i in N.l, ∀ x ∈ A.val, b.val x i = (a A).val x i

end MathlibExt.GroupTheory.TreeAction.Internal
