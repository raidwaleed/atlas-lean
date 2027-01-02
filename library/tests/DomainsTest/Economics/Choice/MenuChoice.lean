/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Choice.MenuChoice

open Domains.Economics.MenuChoice Finset

namespace DomainsTest.Economics.MenuChoice

variable {X : Type*} [DecidableEq X] (C : Rule X)

/-- A singleton cannot lose its only alternative. -/
example (x : X) : C.choose {x} = {x} := C.choose_singleton x

/-- Two identical menus give just the original choice. -/
example (h : C.PathIndependent) (A : Finset X) :
    C.choose (C.choose A ∪ C.choose A) = C.choose A := by
  rw [union_self, h.choose_choose]

/-- Shrinking a menu to any intermediate set that retains all winners preserves the choice. -/
example (h : C.PathIndependent) {S T : Finset X} (hTS : C.choose T ⊆ S) (hST : S ⊆ T) :
    C.choose S = C.choose T := h.irc S T hTS hST

/-- A single order gives exactly its greatest alternative. -/
example {Y : Type*} [LinearOrder Y] (A : Finset Y) (hA : A.Nonempty) :
    (Rule.ofLinearOrders (fun _ : Unit => (inferInstance : LinearOrder Y))).choose A =
      {A.max' hA} := by
  rw [Rule.choose_ofLinearOrders _ hA, univ_unique, image_singleton]

private abbrev oppositeOrders : Bool → LinearOrder ℕ
  | false => inferInstance
  | true => OrderDual.instLinearOrder ℕ

/-- The two orders nominate opposite endpoints, so both win and the middle option loses. -/
example :
    let D := Rule.ofLinearOrders oppositeOrders
    D.PathIndependent ∧ D.choose {1, 2, 3} = {1, 3} ∧ (D.choose {1, 2, 3}).card < 3 := by
  intro D
  refine ⟨Rule.pathIndependent_ofLinearOrders _, by decide, ?_⟩
  have h : D.choose {1, 2, 3} ⊂ {1, 2, 3} := by decide
  exact card_lt_card h

end DomainsTest.Economics.MenuChoice
