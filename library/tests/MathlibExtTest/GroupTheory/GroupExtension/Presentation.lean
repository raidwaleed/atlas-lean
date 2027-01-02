/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupExtension.Presentation
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Tests: presentation of a group extension

Normal subgroups and semidirect products, a trivial kernel, a trivial quotient, and
`QuaternionGroup n`. The presentation holds for all `n`; the extension does not split when `n ≠ 0`.
-/

open FreeGroup (map of)
open Multiplicative (ofAdd)

-- A normal subgroup and its quotient.
example {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [Group.IsFinitelyPresented N]
    [Group.IsFinitelyPresented (G ⧸ N)] : Group.IsFinitelyPresented G :=
  GroupExtension.isFinitelyPresented (N := N) (G := G ⧸ N)
    { inl := N.subtype
      rightHom := QuotientGroup.mk' N
      inl_injective := N.subtype_injective
      range_inl_eq_ker_rightHom := by simp
      rightHom_surjective := QuotientGroup.mk'_surjective N }

-- A semidirect product.
example {N G : Type*} [Group N] [Group G] [Group.IsFinitelyPresented N]
    [Group.IsFinitelyPresented G] (φ : G →* MulAut N) : Group.IsFinitelyPresented (N ⋊[φ] G) :=
  (SemidirectProduct.toGroupExtension φ).isFinitelyPresented

-- A free group, of any rank, presented without relators.
private def free (ι : Type*) : Group.Presentation (FreeGroup ι) ι :=
  .ofFreeGroupHom (.id _) Function.surjective_id ∅ (by simp)

private theorem free_rel (ι : Type*) : (free ι).rel = ∅ := rfl

private instance instIsEmptyFreeRel (ι : Type*) : IsEmpty (free ι).rel := ⟨fun x => x.2⟩

-- In a semidirect product of two free groups, only the relators for the conjugates remain.
example {ι κ : Type*} (φ : FreeGroup κ →* MulAut (FreeGroup ι)) :
    ∃ R : Group.Presentation (FreeGroup ι ⋊[φ] FreeGroup κ) (ι ⊕ κ),
      R.val = Sum.elim (.inl ∘ of) (.inr ∘ of) ∧
      R.rel = Set.range fun p : ι × κ => of (.inr p.2) * of (.inl p.1) * (of (.inr p.2))⁻¹ *
        (map Sum.inl (φ (of p.2) (of p.1)))⁻¹ := by
  obtain ⟨R, hv, hR⟩ := (SemidirectProduct.toGroupExtension φ).exists_presentation (free ι) (free κ)
    (.inr ∘ of) (fun _ => rfl) isEmptyElim isEmptyElim (fun i j => φ (of j) (of i)) fun i j =>
      (congrArg _ (FreeGroup.lift_of_apply _)).trans
        ((SemidirectProduct.inl_aut (of j) (of i)).trans (by rw [map_inv]; rfl))
  exact ⟨R, hv, hR.trans (by simp [free_rel, Set.range_eq_empty])⟩

-- With a trivial kernel, the relators of the quotient remain.
example {G κ : Type*} [Group G] (Q : Group.Presentation G κ) :
    ∃ R : Group.Presentation G (Empty ⊕ κ), R.rel = map Sum.inr '' Q.rel := by
  let S : GroupExtension (FreeGroup Empty) G G :=
    { inl := 1
      rightHom := .id G
      inl_injective := Function.injective_of_subsingleton _
      range_inl_eq_ker_rightHom := by simp
      rightHom_surjective := Function.surjective_id }
  obtain ⟨R, -, hR⟩ := S.exists_presentation (free Empty) Q Q.val (fun _ => rfl) (fun _ => 1)
    (fun s => (Q.lift_rel_eq_one s.2).symm) nofun nofun
  exact ⟨R, hR.trans (by simp [free_rel, Set.range_eq_empty, Set.image_eq_range])⟩

-- With a trivial quotient, the relators of the kernel remain.
example {N ι : Type*} [Group N] (P : Group.Presentation N ι) :
    ∃ R : Group.Presentation N (ι ⊕ Empty), R.rel = map Sum.inl '' P.rel := by
  let S : GroupExtension N N (FreeGroup Empty) :=
    { inl := .id N
      rightHom := 1
      inl_injective := Function.injective_id
      range_inl_eq_ker_rightHom :=
        (MonoidHom.range_eq_top.mpr Function.surjective_id).trans MonoidHom.ker_one.symm
      rightHom_surjective := fun _ => ⟨1, Subsingleton.elim _ _⟩ }
  obtain ⟨R, -, hR⟩ := S.exists_presentation P (free Empty) nofun nofun
    isEmptyElim isEmptyElim (fun _ => nofun) fun _ => nofun
  exact ⟨R, hR.trans (by simp [Set.range_eq_empty])⟩

-- The cyclic group of order `n`, infinite if `n = 0`, with the presentation `⟨x | xⁿ⟩`.
private def cyclic (n : ℕ) : Group.Presentation (Multiplicative (ZMod n)) Unit :=
  .ofFreeGroupHom (FreeGroup.lift fun _ => ofAdd 1)
    (fun k => by
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective k.toAdd
      exact ⟨of () ^ m, by simp [← ofAdd_zsmul, hm]⟩)
    {of () ^ n} <| le_antisymm (fun x hx => by
      obtain ⟨m, rfl⟩ := FreeGroup.freeGroupUnitEquivInt.symm.surjective x
      have h : (m : ZMod n) = 0 := by
        simpa [FreeGroup.freeGroupUnitEquivInt, ← ofAdd_zsmul] using hx
      obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m n).mp h
      change of () ^ (n * k : ℤ) ∈ Subgroup.normalClosure {of () ^ n}
      rw [zpow_mul, zpow_natCast]
      exact zpow_mem (Subgroup.subset_normalClosure rfl) k)
      (Subgroup.normalClosure_le_normal (by simp [← ofAdd_nsmul]))

private theorem cyclic_val (n : ℕ) (i : Unit) : (cyclic n).val i = ofAdd 1 :=
  FreeGroup.lift_apply_of

-- The generalized quaternion group, of order `4n` if `n ≠ 0`, is an extension of `ℤ/2` by `ℤ/2n`.
private def quaternion (n : ℕ) : GroupExtension (Multiplicative (ZMod (2 * n)))
    (QuaternionGroup n) (Multiplicative (ZMod 2)) where
  inl := .mk' (fun k => .a k.toAdd) fun _ _ => (QuaternionGroup.a_mul_a _ _).symm
  rightHom := .mk' (fun | .a _ => 1 | .xa _ => ofAdd 1) (by
    rintro (i | i) (j | j)
    any_goals rfl
    exact (by decide : (1 : Multiplicative (ZMod 2)) = ofAdd 1 * ofAdd 1))
  inl_injective _ _ h := QuaternionGroup.a.inj h
  range_inl_eq_ker_rightHom := by
    ext (i | i)
    · exact ⟨fun _ => rfl, fun _ => ⟨ofAdd i, rfl⟩⟩
    · exact ⟨nofun, fun h => absurd h (by decide : ofAdd (1 : ZMod 2) ≠ 1)⟩
  rightHom_surjective b := by
    obtain rfl | rfl : b = 1 ∨ b = ofAdd 1 := by revert b; decide
    exacts [⟨1, rfl⟩, ⟨.xa 0, rfl⟩]

-- It does not split if `n ≠ 0`, because the elements outside `ℤ/2n` have order four.
example (n : ℕ) [NeZero n] : IsEmpty (quaternion n).Splitting := by
  refine ⟨fun s => ?_⟩
  have h₁ : (quaternion n).rightHom (s (ofAdd 1)) = ofAdd 1 := s.rightHom_splitting _
  have h₂ : s (ofAdd 1) ^ 2 = 1 := by
    rw [← map_pow]
    exact map_one s
  generalize s (ofAdd 1) = g at h₁ h₂
  cases g with
  | a i => exact absurd h₁ (by decide : 1 ≠ ofAdd (1 : ZMod 2))
  | xa i =>
    have h := orderOf_dvd_of_pow_eq_one h₂
    rw [QuaternionGroup.orderOf_xa] at h
    exact absurd h (by decide)

-- The presentation `⟨x, y | x²ⁿ, y² = xⁿ, y x y⁻¹ = x⁻¹⟩` of this group.
example (n : ℕ) : ∃ R : Group.Presentation (QuaternionGroup n) (Unit ⊕ Unit),
    R.val = Sum.elim (fun _ => .a 1) (fun _ => .xa 0) ∧
    let x := of (.inl ())
    let y := of (.inr ())
    R.rel = {x ^ (2 * n), y ^ 2 * (x ^ n)⁻¹, y * x * y⁻¹ * x} := by
  obtain ⟨R, hv, hR⟩ := (quaternion n).exists_presentation (cyclic (2 * n)) (cyclic 2)
    (fun _ => .xa 0) (fun _ => (cyclic_val 2 _).symm) (fun _ => of () ^ n) (by
      rintro ⟨_, rfl⟩
      rw [map_pow, map_pow, map_pow, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, cyclic_val]
      exact (QuaternionGroup.a_one_pow n).trans (QuaternionGroup.xa_sq 0).symm)
    (fun _ _ => (of ())⁻¹) (by
      intro _ _
      rw [map_inv, map_inv, FreeGroup.lift_apply_of, cyclic_val, eq_mul_inv_iff_mul_eq,
        inv_mul_eq_iff_eq_mul]
      change _ = QuaternionGroup.a 1 * (.xa 0 * .a 1)
      simp)
  refine ⟨R, hv.trans ?_, hR.trans ?_⟩
  · ext (_ | _)
    · exact congrArg (quaternion n).inl (cyclic_val _ _)
    · rfl
  · change _ '' {_} ∪ Set.range (fun s : ({of () ^ 2} : Set (FreeGroup Unit)) => _) ∪ _ = _
    ext r
    simp [Unique.exists_iff, or_assoc, or_left_comm, eq_comm]
