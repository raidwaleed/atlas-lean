/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Quotients.MarkedKernels

/-!
# Markings and changes of source for quotient lifts

Recover the target isomorphism from equality of kernels, and check the transported kernel
both on representatives and among direct summands.
-/

open MathlibExt.LinearAlgebra.MarkedKernels LinearMap
open Function (Surjective)
open scoped TensorProduct

namespace MathlibExtTest.LinearAlgebra.MarkedKernels

universe u

variable {R R₀ : Type*} [CommRing R] [CommRing R₀] [Algebra R R₀]
  (hR : Surjective (algebraMap R R₀)) {D : Type u} [AddCommGroup D] [Module R D]
  [Module.Finite R D] [Module.Projective R D] {U₀ : Type*} [AddCommGroup U₀] [Module R₀ U₀]
  [Module.Finite R₀ U₀] [Module.Projective R₀ U₀]
  {q₀ : R₀ ⊗[R] D →ₗ[R₀] U₀} (h₀ : Surjective q₀)

include hR h₀

example (L M : Lift q₀) (h : ker L.q = ker M.q) :
    ∃ e : L.U ≃ₗ[R] M.U, e.toLinearMap ∘ₗ L.q = M.q ∧
      M.a.toLinearMap ∘ₗ e.toLinearMap.baseChange R₀ = L.a.toLinearMap := by
  have he := kernel_classification R R₀ hR D U₀ q₀ h₀
  exact Quotient.exact
    (he.injOn (Set.mem_univ (Quotient.mk _ L)) (Set.mem_univ (Quotient.mk _ M)) h)

example (L : Lift q₀) : ∃! a : (R₀ ⊗[R] (D ⧸ ker L.q)) ≃ₗ[R₀] U₀,
    a.toLinearMap ∘ₗ (ker L.q).mkQ.baseChange R₀ = q₀ := by
  have hk := (kernel_classification R R₀ hR D U₀ q₀ h₀).mapsTo (Set.mem_univ (Quotient.mk _ L))
  exact (quotient_lift R R₀ hR D U₀ q₀ h₀ _ hk.1 hk.2).2.2.2

example {D' : Type u} [AddCommGroup D'] [Module R D'] (c : D' ≃ₗ[R] D)
    {U₀' : Type*} [AddCommGroup U₀'] [Module R₀ U₀'] (q₀' : R₀ ⊗[R] D' →ₗ[R₀] U₀')
    (h₀' : Surjective q₀') (b : U₀' ≃ₗ[R₀] U₀)
    (h : q₀ ∘ₗ c.toLinearMap.baseChange R₀ = b.toLinearMap ∘ₗ q₀')
    (L : Lift q₀) : (ker (transportedLift c b h L).q).baseChange R₀ = ker q₀' := by
  obtain ⟨T, ht, hk⟩ := transport_lift R R₀ hR D U₀ q₀ h₀ D' c U₀' q₀' h₀' b h
  have hK := (kernel_classification R R₀ hR D U₀ q₀ h₀).mapsTo (Set.mem_univ (Quotient.mk _ L))
  have htK := (transport_kernel R R₀ hR D U₀ q₀ h₀ D' c U₀' q₀' h₀' b h).mapsTo hK
  rw [← hk, (ht L).2.2] at htK
  exact htK.2

end MathlibExtTest.LinearAlgebra.MarkedKernels
