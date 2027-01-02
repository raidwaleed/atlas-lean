/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicFactorOrders

/-!
# Pairs with the same product or the same maximum, and the order of the two factors
-/

open Monoid.Coprod Multiplicative

/- The free product of cyclic groups of orders `m` and `n`. -/
local notation "C[" m ", " n "]" =>
  Monoid.Coprod (Multiplicative (ZMod m)) (Multiplicative (ZMod n))

/- The group `⟨a, b | a ^ m = b ^ n⟩`. -/
local notation "G[" m ", " n "]" =>
  PresentedGroup ({FreeGroup.of false ^ m * (FreeGroup.of true ^ n)⁻¹} : Set (FreeGroup Bool))

/- The pairs `2, 6` and `3, 4` have the same product. -/
example : IsEmpty (C[2, 6] ≃* C[3, 4]) :=
  ⟨fun e => absurd ((sym2_eq_of_mulEquiv_zmod (by decide) (by decide) (by decide) (by decide)).1
    ⟨e⟩) (by decide)⟩

/- The pairs `2, 6` and `3, 6` have the same maximum. -/
example : IsEmpty (C[2, 6] ≃* C[3, 6]) :=
  ⟨fun e => absurd ((sym2_eq_of_mulEquiv_zmod (by decide) (by decide) (by decide) (by decide)).1
    ⟨e⟩) (by decide)⟩

example : IsEmpty (G[2, 3] ≃* G[2, 5]) :=
  ⟨fun e => absurd ((sym2_eq_of_mulEquiv_zmod (by decide) (by decide) (by decide) (by decide)).2
    ⟨e⟩) (by decide)⟩

/- The order of the two factors does not matter. -/
example (m n : ℕ) : Nonempty (C[m, n] ≃* C[n, m]) := ⟨MulEquiv.coprodComm _ _⟩
