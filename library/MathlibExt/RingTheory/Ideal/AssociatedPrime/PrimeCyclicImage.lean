/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Prime annihilators and embeddings of cyclic quotients

We use the annihilator of an element itself, not its radical as in `IsAssociatedPrime`.
With this convention the embedding criterion needs no Noetherian hypothesis.
-/

@[expose] public section

open Submodule

namespace Module

/-- The prime ideals that occur as annihilators of nonzero elements of `M`. Here
`Ideal.torsionOf R M x` consists of the scalars `r` such that `r • x = 0`. -/
def primeAnnihilators (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Set (Ideal R) :=
  {P | P.IsPrime ∧ ∃ x : M, x ≠ 0 ∧ P = Ideal.torsionOf R M x}

/-- For a prime ideal `P` of a commutative ring `R`, the quotient `R ⧸ P` embeds in `M`
precisely when `P` is the annihilator of a nonzero element of `M`. For each element `x`
with annihilator `P`, the embedding sending the class of `r` to `r • x` has image `R ∙ x`.
Every nonzero element of `R ⧸ P` has annihilator `P`, so this quotient has exactly one
prime annihilator. -/
theorem prime_quotient_embedding {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (P : Ideal R) [hP : P.IsPrime] :
    (P ∈ primeAnnihilators R M ↔ ∃ f : R ⧸ P →ₗ[R] M, Function.Injective f) ∧
    (∀ x : M, P = Ideal.torsionOf R M x → ∃ f : R ⧸ P →ₗ[R] M, Function.Injective f ∧
      (∀ r, f (Ideal.Quotient.mk P r) = r • x) ∧ LinearMap.range f = R ∙ x) ∧
    (∀ y : R ⧸ P, y ≠ 0 → P = Ideal.torsionOf R (R ⧸ P) y) ∧
    primeAnnihilators R (R ⧸ P) = {P} := by
  have embed (x : M) (hx : P = Ideal.torsionOf R M x) :
      ∃ f : R ⧸ P →ₗ[R] M, Function.Injective f ∧
        (∀ r, f (Ideal.Quotient.mk P r) = r • x) ∧ LinearMap.range f = R ∙ x := by
    subst P
    let e := Ideal.quotTorsionOfEquivSpanSingleton R M x
    refine ⟨(R ∙ x).subtype.comp e.toLinearMap, (R ∙ x).subtype_injective.comp e.injective,
      fun _ => rfl, ?_⟩
    rw [LinearEquiv.range_comp, range_subtype]
  have ann (y : R ⧸ P) (hy : y ≠ 0) : P = Ideal.torsionOf R (R ⧸ P) y := by
    ext r
    rw [Ideal.mem_torsionOf_iff, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_eq_zero,
      or_iff_left hy, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨⟨?_, ?_⟩, embed, ann, ?_⟩
  · rintro ⟨_, x, _, hx⟩
    obtain ⟨f, hf, _⟩ := embed x hx
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    refine ⟨hP, f 1, (map_ne_zero_iff f hf).mpr one_ne_zero, (ann 1 one_ne_zero).trans ?_⟩
    ext r
    rw [Ideal.mem_torsionOf_iff, Ideal.mem_torsionOf_iff, ← map_smul, map_eq_zero_iff f hf]
  · ext Q
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, y, hy, hQ⟩
      exact hQ.trans (ann y hy).symm
    · rintro rfl
      exact ⟨hP, 1, one_ne_zero, ann 1 one_ne_zero⟩

end Module
