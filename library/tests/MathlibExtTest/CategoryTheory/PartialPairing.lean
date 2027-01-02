/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.PartialPairing

/-! The one-element algebra needs no distinct combinators. Undefined subterms propagate. -/

open PartialPairing

private def unitApp (x _ : Unit) : Option Unit := some x

example : ∃ k p l r : Unit, ∀ a b : Unit, apps unitApp k [a, b] = some a ∧
    ∃ z, apps unitApp p [a, b] = some z ∧ unitApp l z = some a ∧ unitApp r z = some b := by
  have total (xs : List Unit) : apps unitApp () xs = some () := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  apply pair_from_polynomial_completeness
  intro n t
  refine ⟨(), fun v => ⟨?_, fun c _ => ?_⟩⟩
  · rw [total]; rfl
  · cases c
    exact total _

example : eval (fun x y : Bool => if x then some y else none) (fun _ : Fin 1 => true)
    (.ap (.arg 0) (.ap (.val false) (.arg 0))) = none := rfl
