/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteCoverClosedFibers

/-!
# Tests for the closed fibres of a finite cover

Over an algebraically closed field, let a finite surjective morphism `Z' ⟶ Z` lie over the morphism
of spectra of a finite injective homomorphism `A → A'`. If the fibres of `Z'` over all points
`A' → k` are nonempty, then so are the fibres of `Z` over all points `A → k`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

example {k : Type u} [Field k] [IsAlgClosed k] {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra k A] [Algebra k A'] {π : A →ₐ[k] A'} (hπ : π.toRingHom.Finite)
    (hinj : Function.Injective π) {Z Z' : Scheme.{u}} {q : Z ⟶ Spec (.of A)}
    {q' : Z' ⟶ Spec (.of A')} (ν : Z' ⟶ Z) [IsFinite ν] [Surjective ν]
    (hν : q' ≫ Spec.map (CommRingCat.ofHom π.toRingHom) = ν ≫ q)
    (h : ∀ τ' : A' →ₐ[k] k, Nonempty ↥(pullback q' (Spec.map (CommRingCat.ofHom τ'.toRingHom))))
    (τ : A →ₐ[k] k) : Nonempty ↥(pullback q (Spec.map (CommRingCat.ofHom τ.toRingHom))) := by
  obtain ⟨τ', hτ'⟩ := AlgHom.exists_comp_eq_of_isIntegral hπ.to_isIntegral τ hinj
  obtain ⟨g, -⟩ := exists_isFinite_fiber_map_and_jointly_surjective hπ.to_isIntegral τ ν hν
  exact (h τ').map (g ⟨τ', hτ'⟩)

end AlgebraicGeometry
