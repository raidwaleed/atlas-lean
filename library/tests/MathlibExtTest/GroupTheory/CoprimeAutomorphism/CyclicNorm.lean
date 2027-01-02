/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CoprimeAutomorphism.CyclicNorm
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.ZMod.Basic

open MathlibExt Set

local notation "A" => Multiplicative (ZMod 9)

-- The identity has order one, but period two still gives singleton fibers on a group of order nine.
example (y : A) : Nat.card {x : A // x ^ 2 = y} = 1 := by
  have hc : Nat.card A = 9 := Nat.card_zmod 9
  obtain ⟨_, _, _, _, _, hf, _, _⟩ := cyclic_norm_surjective_kernel 2 (1 : MulAut A)
    (by decide) (by rw [hc]; decide) (one_pow _)
  simpa [Finset.prod_range_succ, pow_two, hc] using hf y rfl

-- Inversion gives the trivial norm, so every element is a displacement.
example : Set.range (fun x : A => x⁻¹ * x⁻¹) = univ := by
  have hc : Nat.card A = 9 := Nat.card_zmod 9
  obtain ⟨_, _, _, _, _, _, hk, _⟩ := cyclic_norm_surjective_kernel 2 (MulEquiv.inv A)
    (by decide) (by rw [hc]; decide) (by ext; simp [pow_two])
  simpa [Finset.prod_range_succ] using hk.symm

-- Without coprimality the same period for the identity need not give an injection.
example : ¬ Function.Injective (fun x : Multiplicative (ZMod 2) => x ^ 2) := by
  let x := Multiplicative.ofAdd (1 : ZMod 2)
  have h : x ^ 2 = (1 : Multiplicative (ZMod 2)) ^ 2 := by decide
  exact fun hi => (by decide : x ≠ 1) (hi h)
