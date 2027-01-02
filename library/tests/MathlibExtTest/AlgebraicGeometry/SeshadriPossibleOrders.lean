/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.SeshadriPossibleOrders

namespace MathlibExt.PlaneInterpolation

-- The uniform order-one vector at degree three attains the motion bound.
example : ∃ (D m e : ℕ) (k : Fin 10), 3 ≤ D ∧ (D, m, e) ∈ possibilities ∧
    ∀ j : Fin 10, 1 = if j = k then e else m := by
  apply possible_orders (x := fun _ => 1) (by decide)
  · simp
  · simp
  · simp

example : (6, 2, 1) ∈ possibilities ∧ (6, 1, 2) ∉ possibilities := by decide +kernel

end MathlibExt.PlaneInterpolation
