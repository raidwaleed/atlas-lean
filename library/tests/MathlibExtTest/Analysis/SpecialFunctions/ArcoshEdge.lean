/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.ArcoshEdge
import Mathlib.Tactic.NormNum

/-! # Endpoint and positive increments for the inverse hyperbolic cosine -/

open Filter MathlibExt Real Topology

-- Both undivided bounds are equalities at the endpoint.
example : √(2 + 0) / (1 + 0) * √0 = arcosh (1 + 0) ∧ arcosh (1 + 0) = √(2 + 0) * √0 := by
  simp

-- The bounding functions meet at the limit, not at the value of the quotient.
example : √(2 + 0) / (1 + 0) = √2 ∧ √(2 + 0) = √2 ∧ arcosh (1 + 0) / √0 < √2 := by
  simp

-- The estimate is global, not restricted to increments below one.
example : √6 / 5 ≤ arcosh 5 / 2 ∧ arcosh 5 / 2 ≤ √6 := by
  have hs : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h := arcosh_add_one_sqrt_bounds.1 4 (by norm_num)
  norm_num [hs] at h
  exact h

-- Approach zero through positive increments along an arbitrary filter.
example {α : Type*} {l : Filter α} {x : α → ℝ} (hx : Tendsto x l (𝓝[>] 0)) :
    Tendsto (fun i ↦ arcosh (1 + x i) / √(x i)) l (𝓝 (√2)) :=
  arcosh_add_one_sqrt_bounds.2.comp hx
