/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PlanarFanOrder

/-!
# Examples of planar fan orders
-/

open SimpleGraph PlanarFan

-- A triangle can use the same two orders; no four distinct vertices exist.
example : (⊤ : SimpleGraph (Fin 3)).IsPlanar := by
  have h : Orders ⊤ (Fin.val : Fin 3 → ℕ) Fin.val := by
    refine ⟨Fin.val_injective, Fin.val_injective, ?_⟩
    intro c b v a _ _ h h' h'' ne
    omega
  exact h.visibleOrder.planar

-- In the identity order on four vertices the edge 1--3 skips the pending endpoint 2.
example : ¬ Orders ⊤ (Fin.val : Fin 4 → ℕ) Fin.val := by
  intro h
  exact (by decide : ¬ (3 : Fin 4).val < (2 : Fin 4).val)
    ((h.block (c := 0) (b := 2) (v := 1) (a := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).mpr (by decide))
