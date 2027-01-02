/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Matching.SlotSpecificBilateralSubstitutability

/-!
# Tests for bilateral substitutability of slot-specific branch choice

* For one branch with two slots, the contracts `x₁ = 0` and `x₂ = 1` of one agent and `y = 2` of
  another, there are slot priorities whose choice function satisfies irrelevance of rejected
  contracts and is bilaterally substitutable, but not unilaterally substitutable. So the condition
  on the agent of `z'` cannot be left out of the theorem.
* For some slot priorities of this branch, `y` is rejected from `{x₂, y}`, and the choice from
  `{x₂}` is the same.
* When all branches have zero slots, both conditions hold for every branch.
-/

namespace DomainsTest.Economics.Matching.SlotSpecificBilateralSubstitutability

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.SlotSpecificPriorities
  Domains.Economics.Matching.BranchChoiceConditions
  Domains.Economics.Matching.SlotSpecificBranchChoice

/-- Both conditions hold for a branch choice function that fails unilateral substitutability. -/
example : ∃ prio : ∀ b : Unit, Fin (twoSlots b) →
      StrictTotalOrder (Option { x : Fin 3 // exampleBranch x = b }),
    SatisfiesIRC (branchChoiceFn exampleAgent exampleBranch twoSlots prio ()) ∧
      IsBilaterallySubstitutable exampleAgent
        (branchChoiceFn exampleAgent exampleBranch twoSlots prio ()) ∧
      ¬ IsUnilaterallySubstitutable exampleAgent
        (branchChoiceFn exampleAgent exampleBranch twoSlots prio ()) := by
  obtain ⟨prio, -, -, -, h, -⟩ :=
    exists_not_isUnilaterallySubstitutable_and_not_satisfiesLawOfAggregateDemand
  have := satisfiesIRC_and_isBilaterallySubstitutable_branchChoiceFn exampleAgent exampleBranch
    twoSlots prio ()
  exact ⟨prio, this.1, this.2, h.2.2⟩

/-- A rejected contract can be withdrawn: for some slot priorities `y` is rejected from `{x₂, y}`, and
then the choice from `{x₂}` is the choice from `{x₂, y}`, namely `{x₂}`. -/
example : ∃ prio : ∀ b : Unit, Fin (twoSlots b) →
      StrictTotalOrder (Option { x : Fin 3 // exampleBranch x = b }),
    branchChoice exampleAgent exampleBranch twoSlots prio {1, 2} () = {1} ∧
      branchChoice exampleAgent exampleBranch twoSlots prio {1} () = {1} := by
  obtain ⟨prio, -, -, -, h, -⟩ :=
    exists_not_isUnilaterallySubstitutable_and_not_satisfiesLawOfAggregateDemand
  have hset : (insert 2 {1} : Finset (Fin 3)) = {1, 2} := by decide
  have := (satisfiesIRC_and_isBilaterallySubstitutable_branchChoiceFn exampleAgent exampleBranch
    twoSlots prio ()).1 2 (mem_univ _) {1} (subset_univ _)
    (by rw [branchChoiceFn_choose, hset, h.1]; decide)
  rw [branchChoiceFn_choose, branchChoiceFn_choose, hset, h.1] at this
  exact ⟨prio, h.1, this⟩

/-- When all branches have zero slots, both conditions hold for every branch. -/
example {I B X : Type*} [Fintype X] [DecidableEq X] [DecidableEq I] [DecidableEq B]
    (agent : X → I) (branch : X → B)
    (slotPrio : ∀ (b : B), Fin 0 → StrictTotalOrder (Option { x : X // branch x = b })) (b : B) :
    SatisfiesIRC (branchChoiceFn agent branch (fun _ => 0) slotPrio b) ∧
      IsBilaterallySubstitutable agent (branchChoiceFn agent branch (fun _ => 0) slotPrio b) :=
  satisfiesIRC_and_isBilaterallySubstitutable_branchChoiceFn agent branch _ slotPrio b

end DomainsTest.Economics.Matching.SlotSpecificBilateralSubstitutability
