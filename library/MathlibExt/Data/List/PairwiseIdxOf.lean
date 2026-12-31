/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Modified for Atlas: moved the theorem into the `List.Pairwise` namespace, narrowed imports,
and added importing-client tests.
-/
/-
Modified by Meta Platforms, Inc. and affiliates: generalized the carrier universe.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Order.Fin.Basic

/-! # Positions in a list ordered by a map

Adapted from `eth/proof/networks/Coding/OccLists.lean` in
https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5.

Attribution notice:
eth: a Lean 4 formalization of "A 2^o(n) Time Algorithm for 3-SAT"
Copyright 2026 Anthropic, PBC
Licensed under Apache 2.0 (see LICENSE).
-/

@[expose] public section

namespace List.Pairwise

/-- In a list along which `f` increases, position order agrees with value order. -/
theorem idxOf_lt_iff {α : Type*} [BEq α] [LawfulBEq α] {f : α → ℕ} {l : List α}
    (hl : l.Pairwise fun x y => f x < f y) {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    l.idxOf x < l.idxOf y ↔ f x < f y := by
  have h : StrictMono (f ∘ l.get) := fun _ _ hij => hl.rel_get_of_lt hij
  simpa only [Function.comp_apply, idxOf_get, Fin.mk_lt_mk] using
    (h.lt_iff_lt (a := ⟨_, idxOf_lt_length_of_mem hx⟩) (b := ⟨_, idxOf_lt_length_of_mem hy⟩)).symm

end List.Pairwise
