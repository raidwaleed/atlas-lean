/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.AssociatedPrime.PrimeCyclicImage

/-! # Tests for prime annihilators over arbitrary commutative rings -/

open Module Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (P : Ideal R) [P.IsPrime]

/-- A copy of the quotient in the first factor suffices, with no condition on the second. -/
example : P ∈ primeAnnihilators R ((R ⧸ P) × M) :=
  (prime_quotient_embedding _ P).1.mpr ⟨LinearMap.inl R _ M, LinearMap.inl_injective⟩

/-- The zero module admits no embedding of the prime quotient. -/
example [Subsingleton M] : ¬ ∃ f : R ⧸ P →ₗ[R] M, Function.Injective f := by
  intro h
  obtain ⟨_, x, hx, _⟩ := (prime_quotient_embedding M P).1.mpr h
  exact hx (Subsingleton.elim _ _)

/-- Choosing a nonzero residue as generator sends one to that residue, with precisely
its cyclic span as image. -/
example (y : R ⧸ P) (hy : y ≠ 0) :
    ∃ f : R ⧸ P →ₗ[R] R ⧸ P, Function.Injective f ∧ f 1 = y ∧ LinearMap.range f = R ∙ y := by
  obtain ⟨_, embed, ann, _⟩ := prime_quotient_embedding (R ⧸ P) P
  obtain ⟨f, hf, hmk, hrange⟩ := embed y (ann y hy)
  exact ⟨f, hf, by simpa using hmk 1, hrange⟩

example (Q : Ideal R) : Q ∈ primeAnnihilators R (R ⧸ P) ↔ Q = P := by
  rw [(prime_quotient_embedding R P).2.2.2, Set.mem_singleton_iff]
