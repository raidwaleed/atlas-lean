/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.IrreducibleSchemeDimension
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Tests for the dimension of an irreducible scheme locally of finite type over a field

In the affine space of dimension `n` over any field, every closed point has codimension `n`, and the
open subset where a nonzero polynomial does not vanish has dimension `n`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace MathlibExtTest.AlgebraicGeometry.IrreducibleSchemeDimension

open _root_.AlgebraicGeometry

universe u

variable (k : Type u) [Field k] (n : ℕ)

private theorem topologicalKrullDim_affineSpace :
    topologicalKrullDim (Spec (.of (MvPolynomial (Fin n) k))) = n := by
  refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (MvPolynomial (Fin n) k)).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    Nat.card_fin, zero_add]

private theorem locallyOfFiniteType_affineSpace : LocallyOfFiniteType
    (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

-- Every closed point of the affine space has codimension `n`.
example {x : Spec (.of (MvPolynomial (Fin n) k))} (hx : IsClosed {x}) :
    (Order.coheight x : WithBot ℕ∞) = n := by
  have := locallyOfFiniteType_affineSpace k n
  rw [coheight_eq_topologicalKrullDim_of_isClosed
    (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))) hx]
  exact topologicalKrullDim_affineSpace k n

-- The open subset where a nonzero polynomial does not vanish has dimension `n`.
example {p : MvPolynomial (Fin n) k} (hp : p ≠ 0) :
    topologicalKrullDim (PrimeSpectrum.basicOpen p) = n := by
  have := locallyOfFiniteType_affineSpace k n
  let U : (Spec (.of (MvPolynomial (Fin n) k))).Opens := PrimeSpectrum.basicOpen p
  have : Nonempty U := ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, fun h ↦ hp h⟩⟩
  exact (topologicalKrullDim_opens_eq
    (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))) U).trans
      (topologicalKrullDim_affineSpace k n)

end MathlibExtTest.AlgebraicGeometry.IrreducibleSchemeDimension
