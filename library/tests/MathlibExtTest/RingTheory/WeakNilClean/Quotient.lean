/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.WeakNilClean.Quotient

open MathlibExt

variable {R : Type*} [CommRing R]

example (I : Ideal R) (hI : ∀ x ∈ I, IsNilpotent x) (f : ZMod 3 ≃+* R ⧸ I) :
    ∀ x : R, ∃ v e, IsNilpotent v ∧ IsIdempotentElem e ∧ (x = v + e ∨ x = v - e) :=
  (weakNilClean_quotient_nil_iff I hI).mpr
    (weakNilClean_of_surjective f.toRingHom f.surjective weakNilClean_three_product.1)

example (h : ∀ x : R, ∃ v e, IsNilpotent v ∧ IsIdempotentElem e ∧ (x = v + e ∨ x = v - e))
    (f : R →+* ZMod 3 × ZMod 3) : ¬ Function.Surjective f :=
  fun hf => weakNilClean_three_product.2 (weakNilClean_of_surjective f hf h)
