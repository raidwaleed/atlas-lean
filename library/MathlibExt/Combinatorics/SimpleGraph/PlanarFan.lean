/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Two vertex orders for planar fans

The two ranks specify when to insert each vertex and where to place it in the horizontal
order. The fan condition restricts edges that can skip a vertex in that order.
-/

namespace SimpleGraph.PlanarFan

variable {V : Type*}

/-- The time and position ranks `t` and `q` are injective. For edges `cb` and `va` with
`t c < t v < t a`, `t v < t b`, and `a ≠ b`, the vertices `v` and `a` lie on the same
side of `b` in position order. -/
public structure Orders (G : SimpleGraph V) (t q : V → ℕ) : Prop where
  time : Function.Injective t
  pos : Function.Injective q
  block : ∀ ⦃c b v a⦄, G.Adj c b → G.Adj v a → t c < t v → t v < t a → t v < t b →
    a ≠ b → (q a < q b ↔ q v < q b)

end SimpleGraph.PlanarFan
