/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.Endpoints
public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Abelianization and the diagonal character

The exponent vectors of the two generators form an integral basis. In particular the kernel
of the endpoint homomorphism is the commutator subgroup, not just a subgroup containing it.
-/

@[expose] public noncomputable section

namespace ThompsonSpreadOne

open CannonFloydParry

private abbrev ab := Group.Abelianization ThompsonGroupF
private abbrev s : ThompsonGroupF := PresentedGroup.of 0
private abbrev b : ThompsonGroupF := PresentedGroup.of 1
private abbrev coord := Multiplicative ℤ × Multiplicative ℤ

private def fromEndpoints : coord →* ab :=
  ((zpowersHom ab (Group.Abelianization.of (b * s⁻¹))).comp (MonoidHom.fst _ _)) *
    ((zpowersHom ab (Group.Abelianization.of b)).comp (MonoidHom.snd _ _))

private theorem reconstruct : fromEndpoints.comp endpoints = Group.Abelianization.of := by
  apply PresentedGroup.ext
  intro i
  fin_cases i <;> simp [endpoints, liftPair_of, fromEndpoints, zpowersHom_apply, s, b]

/-- The kernel of the endpoint homomorphism is the commutator subgroup of Thompson's group `F`. -/
theorem ker_endpoints : endpoints.ker = commutator ThompsonGroupF := by
  apply le_antisymm _ (Group.Abelianization.commutator_le_ker endpoints)
  intro g hg
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, ← reconstruct, MonoidHom.comp_apply]
  rw [MonoidHom.mem_ker.mp hg, map_one]

/-- The common character of the diagonal subgroup. -/
def character : diagonal →* Multiplicative ℤ := ((MonoidHom.fst _ _).comp endpoints).comp
  diagonal.subtype

/-- On the diagonal it suffices to test one endpoint for commutator membership. -/
theorem mem_ker_character_iff {g : diagonal} :
    g ∈ character.ker ↔ g.val ∈ commutator ThompsonGroupF := by
  rw [← ker_endpoints]
  change (endpoints g.val).1 = 1 ↔ endpoints g.val = 1
  have he : (endpoints g.val).1 = (endpoints g.val).2 := g.property
  exact ⟨fun h => Prod.ext h (he ▸ h), fun h => congrArg Prod.fst h⟩

/-- The word `s⁻¹b²` has both endpoint characters one in additive notation. -/
theorem exists_unit_character : ∃ y : diagonal, character y = Multiplicative.ofAdd 1 := by
  have he : endpoints (s⁻¹ * b ^ 2) = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
    ext <;> norm_num [s, b, endpoints, liftPair_of, pow_two]
  refine ⟨⟨s⁻¹ * b ^ 2, ?_⟩, ?_⟩
  · change (endpoints _).1 = (endpoints _).2
    rw [he]
  · exact congrArg Prod.fst he

/-- Every integer occurs as a common endpoint character. -/
theorem character_surjective : Function.Surjective character := by
  obtain ⟨y, hy⟩ := exists_unit_character
  intro n
  refine ⟨y ^ n.toAdd, ?_⟩
  rw [map_zpow, hy]
  apply Multiplicative.toAdd.injective
  simp

/-- To generate the diagonal subgroup it suffices to contain the kernel and a lift of `1 : ℤ`. -/
theorem eq_top_of_ker_and_unit {H : Subgroup diagonal} (hker : character.ker ≤ H)
    {y : diagonal} (hy : y ∈ H) (hunit : character y = Multiplicative.ofAdd 1) : H = ⊤ := by
  apply top_unique
  intro g _
  let n := (character g).toAdd
  have he : character (y ^ n) = character g := by
    rw [map_zpow, hunit]
    apply Multiplicative.toAdd.injective
    simp [n]
  have hk : g * (y ^ n)⁻¹ ∈ character.ker := by simp [MonoidHom.mem_ker, he]
  simpa using H.mul_mem (hker hk) (H.zpow_mem hy n)

end ThompsonSpreadOne
