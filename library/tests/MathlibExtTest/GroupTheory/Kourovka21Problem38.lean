/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.Kourovka21Problem38
import MathlibExt.GroupTheory.ThompsonSpreadOne.Abelianization
import MathlibExt.GroupTheory.ThompsonSpreadOne.ConeRestrictions
import MathlibExt.GroupTheory.ThompsonSpreadOne.Obstruction
public import MathlibExt.GroupTheory.ThompsonSpreadOne.TreeAction

/-!
# Concrete checks on the endpoint subgroup of Thompson's group

The character-one word fixes `4/3` but moves zero. The compactly supported word has zero
endpoint characters and moves one. The branch convention is checked on the leftmost cone.
-/

public section

open ThompsonSpreadOne CannonFloydParry

private abbrev s : ThompsonGroupF := PresentedGroup.of 0
private abbrev b : ThompsonGroupF := PresentedGroup.of 1

example : endpoints (s⁻¹ * b ^ 2) = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
  ext <;> norm_num [s, b, endpoints, liftPair_of, pow_two]

example : lineAction (s⁻¹ * b ^ 2) (4 / 3) = 4 / 3 ∧ lineAction (s⁻¹ * b ^ 2) 0 = 1 := by
  norm_num [s, b, lineAction_of, bend, pow_two]

example : b * (s⁻¹ * b * s)⁻¹ ∈ commutator ThompsonGroupF := by
  rw [← ker_endpoints, MonoidHom.mem_ker]
  ext <;> simp [s, b, endpoints, liftPair_of]

example : lineAction (b * (s⁻¹ * b * s)⁻¹) 1 = 1 / 2 := by
  norm_num [s, b, lineAction_of, bend]

open ThompsonV ThompsonV.Cantor in
/-- In the convention of the presentation, the first generator doubles the leading zero. -/
theorem MathlibExtTest.firstGenerator_leftBranch (q : Cantor) :
    treeAction (PresentedGroup.of 0) (cons false q) = cons false (cons false q) := by
  simp [treeAction, liftPair_of, modelGens]

open ThompsonV ThompsonV.Cantor

private abbrev u : List Bool := [false, true]
private abbrev v : List Bool := [true, false]
open MathlibExt.GroupTheory.Kourovka21Problem38Wanted

example : conjecture.{1} := conjecture_holds

example : ¬ HasSpreadAtLeast diagonal 2 := by
  obtain ⟨x, hx, hy⟩ := exists_bad_family 2 (by decide)
  exact fun h => hy (h x hx)

private def patches : Equiv.Perm Cantor := iota u x0 * iota v (iota [true] x0)

example : treeGroup ≤ coneRestrictions (Subgroup.closure {patches, x0}) u := by
  apply treeGroup_le_restrictions (y := patches) (z := x0) (v := v)
  · exact Subgroup.subset_closure (Set.mem_insert ..)
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  · exact x0_ft
  · intro q
    rw [patches, Equiv.Perm.mul_apply, iota_of_ne (w := v) (p := pre u q) (by simp [u, v, take]),
      iota_pre]
  · intro q
    rw [patches, Equiv.Perm.mul_apply, iota_pre]
    exact iota_of_ne (by simp [u, v, take]) _
