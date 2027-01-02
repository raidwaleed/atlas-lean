/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PlanarFanRays

/-!
# Ray comparisons at a vertex
-/

open SimpleGraph PlanarFan MetaMathlibExt.FiveColor

-- If both successive comparisons hold, the reversed outer comparison cannot hold.
example {V : Type*} {G : SimpleGraph V} (D : Drawing G) {v a b c : V}
    (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (h₁ : precedes D v a b) (h₂ : precedes D v b c) : precedes D v c a = false := by
  rw [precedes_flip D vc va ac.symm, precedes_trans D va vb vc ab bc ac h₁ h₂]
  rfl
