/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.RestrictedProduct.DoubleCoset

/-! # Empty and infinite index sets for double cosets -/

open DoubleCoset MathlibExt
open scoped RestrictedProduct

-- There are no local conditions to check.
example {ι : Type*} [IsEmpty ι] {G : ι → Type*} [∀ i, Group (G i)]
    (H K : ∀ i, Subgroup (G i)) (g h : Πʳ i, [G i, K i]) :
    let π : (Πʳ i, [G i, K i]) →* (∀ i, G i) := RestrictedProduct.coeMonoidHom
    let U := (Subgroup.pi Set.univ H).comap π
    let V := (Subgroup.pi Set.univ K).comap π
    doubleCoset g U V = doubleCoset h U V :=
  (restricted_doubleCoset_eq_iff H K g h).mpr isEmptyElim

-- On an infinite family, allow arbitrary values at one exceptional coordinate.
example {G : ℕ → Type*} [∀ i, Group (G i)] (H K : ∀ i, Subgroup (G i))
    (n : ℕ) (x y : G n) :
    let π : (Πʳ i, [G i, K i]) →* (∀ i, G i) := RestrictedProduct.coeMonoidHom
    let U := (Subgroup.pi Set.univ H).comap π
    let V := (Subgroup.pi Set.univ K).comap π
    doubleCoset (RestrictedProduct.mulSingle K n x) U V =
        doubleCoset (RestrictedProduct.mulSingle K n y) U V ↔
      doubleCoset x (H n) (K n) = doubleCoset y (H n) (K n) := by
  intro π U V
  refine (restricted_doubleCoset_eq_iff H K _ _).trans ?_
  constructor
  · intro h
    simpa using h n
  · intro h i
    by_cases hi : i = n
    · subst i; simpa using h
    · simp [hi]
