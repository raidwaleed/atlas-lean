/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics.ChildSlots

open Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics

-- Two children with a common parent have no intrinsic ordering.
example : Nat.card (Trees (fun v : Fin 3 => if v = 0 then 2 else 0)) = 1 := by
  have h := card_trees (fun v : Fin 3 => if v = 0 then 2 else 0) (by decide)
  have he : (∏ v : Fin 3, (if v = 0 then 2 else 0 : ℕ).factorial) = 2 := by decide
  rw [he, Fintype.card_fin] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h

-- No pair is apart if one vertex is the parent of the other.
example {V : Type} (p : V → Option V) {a b : V} (h : p a = some b) : ¬ Apart p a b :=
  fun ha => ha.1 (.single h)
