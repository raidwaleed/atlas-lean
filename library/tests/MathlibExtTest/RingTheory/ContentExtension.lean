/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.ContentExtension

open scoped Pointwise

-- In the identity algebra the content of x is (x), and exponent one works for every pair.
example {R : Type*} [CommRing R] (P : Ideal R) (hp : P.IsPrime) :
    (P.map (algebraMap R R)).IsPrime ∧ (P.map (algebraMap R R)).comap (algebraMap R R) = P := by
  have hc (x : R) : sInf {I : Ideal R | x ∈ I.map (algebraMap R R)} = Ideal.span {x} := by
    simp only [Algebra.algebraMap_self, Ideal.map_id]
    exact le_antisymm (sInf_le (Ideal.mem_span_singleton_self x))
      (le_sInf fun I h ↦ (Ideal.span_singleton_le_iff_mem I).mpr h)
  refine ContentExtension.prime_ideal_transfer (B := R) P hp ?_ ?_ ?_ ?_
  all_goals simp only [hc]
  · intro x
    rw [Algebra.algebraMap_self, Ideal.map_id]
    exact Ideal.mem_span_singleton_self x
  · intro a x
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul,
      Ideal.span_singleton_mul_span_singleton, smul_eq_mul]
  · apply top_unique
    exact le_iSup_of_le (1 : R) Ideal.span_singleton_one.ge
  · intro x y
    refine ⟨1, le_rfl, ?_⟩
    simp only [pow_one, Nat.sub_self, pow_zero, one_mul, Ideal.span_singleton_mul_span_singleton]
