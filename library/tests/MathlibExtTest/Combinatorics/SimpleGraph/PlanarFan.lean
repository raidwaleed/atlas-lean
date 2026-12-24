/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PlanarFan

/-!
# Tests for the fan condition
-/

open SimpleGraph PlanarFan

-- The edge on two vertices allows opposite time and position orders.
example : Orders ⊤ (Fin.val : Fin 2 → ℕ) (fun v => 1 - v.val) := by
  refine ⟨Fin.val_injective, ?_, ?_⟩
  · intro a b e
    dsimp only at e
    omega
  · intro c b v a _ _ h h' _ _
    omega
