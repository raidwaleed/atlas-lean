/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Uniqueness in the first isomorphism theorem for rings

`RingHom.quotientKerEquivRange` gives the ring equivalence. Its factorization property determines
it even among ring homomorphisms not assumed to be bijective.
-/

namespace RingHom

/-- **The unique factorization onto the image.** Let $f : R \to S$ be a unital homomorphism of
commutative rings, allowing the zero ring. The canonical isomorphism from $R/\ker f$ onto the
image subring sends the class of $x$ to $f(x)$. Its underlying ring map is the only one whose
composite with the quotient map is $f$ with codomain restricted to its image.

The page *First isomorphism theorem for commutative rings* credits
[A. Altman and S. Kleiman, *A Term of Commutative Algebra* (§1, (1.1), p. 1,
and (1.6.1) and the preceding paragraph, p. 3)][altman2013term] (not read; unverified). -/
public theorem quotientKerEquivRange_unique {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f.quotientKerEquivRange.toRingHom.comp (Ideal.Quotient.mk (ker f)) = f.rangeRestrict ∧
      ∀ g : R ⧸ ker f →+* f.range, g.comp (Ideal.Quotient.mk (ker f)) = f.rangeRestrict →
        g = f.quotientKerEquivRange.toRingHom := by
  have h : f.quotientKerEquivRange.toRingHom.comp (Ideal.Quotient.mk (ker f)) = f.rangeRestrict :=
    RingHom.ext fun _ ↦ rfl
  exact ⟨h, fun _ hg ↦ Ideal.Quotient.ringHom_ext (hg.trans h.symm)⟩

end RingHom
