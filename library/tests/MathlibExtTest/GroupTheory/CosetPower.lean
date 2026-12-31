/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CosetPower
import Mathlib.GroupTheory.Perm.Basic

/-! # Order and endpoints of the coset power formula -/

open MathlibExt

/-- At exponent one the product consists of the original element alone. -/
example {G : Type*} [Group G] (A : Subgroup G) [A.Normal] (t : G) (a : A) :
    (t * (a : G)) ^ 1 = t ^ 1 * (a : G) := by
  obtain ⟨α, _, h⟩ := coset_power_descending_conjugates A t
  simpa only [show (List.range 1).reverse = [0] by rfl, List.map_cons, List.map_nil,
    List.prod_singleton, pow_zero, MulAut.one_apply] using (h a 1 le_rfl).1

/-- In the symmetric group on three letters, a transposition and a three-cycle detect both
reversing the two factors and using the opposite conjugation convention. -/
example :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let t : Equiv.Perm (Fin 3) := a * Equiv.swap 1 2
    (t * a) ^ 2 = t ^ 2 * (t⁻¹ * a * t * a) ∧
      (t * a) ^ 2 ≠ t ^ 2 * (a * (t⁻¹ * a * t)) ∧
      (t * a) ^ 2 ≠ t ^ 2 * (t * a * t⁻¹ * a) := by
  intro a t
  let b : (⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨a, Subgroup.mem_top _⟩
  obtain ⟨α, hα, h⟩ := coset_power_descending_conjugates ⊤ t
  refine ⟨?_, ?_, ?_⟩
  · simpa only [show (List.range 2).reverse = [1, 0] by rfl, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one, pow_zero, MulAut.one_apply,
      Subgroup.coe_mul, hα] using (h b 2 (by decide)).1
  · intro he
    exact (by decide : ((t * a) ^ 2) 0 ≠ (t ^ 2 * (a * (t⁻¹ * a * t))) 0)
      (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) he)
  · intro he
    exact (by decide : ((t * a) ^ 2) 0 ≠ (t ^ 2 * (t * a * t⁻¹ * a)) 0)
      (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) he)

/-- A representative whose cube is one induces an automorphism whose cube is one.
The cube of every coset element is the displayed subgroup product. -/
example {G : Type*} [Group G] (A : Subgroup G) [A.Normal] (t : G) (ht : t ^ 3 = 1) (a : A) :
    let α : MulAut A := (MulAut.conjNormal t)⁻¹
    α ^ 3 = 1 ∧ (t * (a : G)) ^ 3 = ((α ^ 2) a * α a * a : A) ∧ (t * (a : G)) ^ 3 ∈ A := by
  intro α
  obtain ⟨β, hβ, h⟩ := coset_power_descending_conjugates A t
  have he : β = α := by
    apply MulEquiv.ext
    intro b
    exact Subtype.ext ((hβ b).trans (MulAut.conjNormal_inv_apply t b).symm)
  simpa only [he, show (List.range 3).reverse = [2, 1, 0] by rfl, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, pow_one, pow_zero, MulAut.one_apply, mul_one, mul_assoc]
    using (h a 3 (by decide)).2 ht
