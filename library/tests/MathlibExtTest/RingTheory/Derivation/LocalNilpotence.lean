/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Derivation.LocalNilpotence

/-! Tests for constants, empty generating families and slices. -/

example {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] :
    (0 : Derivation R A M).constants = ⊤ := by
  ext
  simp

example {k : Type*} [Field k] (D : Derivation k k k) :
    ∀ x, ∃ n : ℕ, 0 < n ∧ D^[n] x = 0 := by
  let b : Empty → k := Empty.elim
  have h : Algebra.adjoin k (Set.range b) = ⊤ := by
    ext x
    exact iff_of_true ((Algebra.adjoin k (Set.range b)).algebraMap_mem x) (by simp)
  exact (D.locallyNilpotent_iff_on_generators b h).mpr ⟨1, zero_lt_one, fun i => i.elim⟩

example {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (D : Derivation ℤ B B)
    (hD : D ≠ 0) (hnil : ∀ a, ∃ n : ℕ, 0 < n ∧ D^[n] a = 0) {x y : B}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : D (x * y) = 0) : D x = 0 ∧ D y = 0 :=
  D.factors_mem_constants hD hnil hx hy h

example {k B : Type*} [Field k] [CharZero k] [CommRing B] [Nontrivial B] [Algebra k B]
    (D : Derivation k B B) {s : B} (hs : D.IsSlice s) : D.IsLocalSlice s := by
  rw [Derivation.isLocalSlice_iff hs.1, hs.2]
  exact ⟨D.constants.one_mem, one_ne_zero⟩
