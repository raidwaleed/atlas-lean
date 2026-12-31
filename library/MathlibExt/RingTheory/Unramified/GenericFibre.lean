/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Unramified.Dedekind

/-!
# The integral closure in a quotient field of the generic fibre

Let `A` be a Dedekind domain, for example a discrete valuation ring, with fraction field `E`. Let
`B` be a finite and formally unramified `A`-algebra, for example a finite étale one, and `M` a field
which is a quotient of the `E`-algebra `E ⊗[A] B`, the generic fibre of `B`.

* `Algebra.FormallyUnramified.integralClosure_eq_range`: the integral closure of `A` in `M` is the
  image of `B`.
* `Algebra.FormallyUnramified.integralClosure_of_surjective`: so the integral closure of `A` in `M`
  is formally unramified over `A`.

## Proof

The image of `B` in `M` is a domain, and it is finite and formally unramified over `A`. So it is a
Dedekind domain (`IsDedekindDomain.of_formallyUnramified`), and in particular integrally closed. Its
fraction field is `M`, because every element of `E ⊗[A] B` becomes the image of an element of `B`
after multiplication by a nonzero element of `A`. So it contains all elements of `M` which are
integral over `A`. Its own elements are integral over `A`, because it is finite.
-/

@[expose] public section

open scoped TensorProduct nonZeroDivisors

namespace Algebra.FormallyUnramified

variable {A E B M : Type*} [CommRing A] [IsDedekindDomain A] [Field E] [Algebra A E]
  [IsFractionRing A E] [CommRing B] [Algebra A B] [Module.Finite A B] [FormallyUnramified A B]
  [Field M] [Algebra A M] [Algebra E M] [IsScalarTower A E M]

/-- **The integral closure in a quotient field of the generic fibre.** Let `A` be a Dedekind domain
with fraction field `E`, `B` a commutative `A`-algebra which is finite and formally unramified, `M`
a field with compatible structures of an `A`-algebra and an `E`-algebra, and `f` a surjective
homomorphism of `E`-algebras from `E ⊗[A] B` to `M`. Then the integral closure of `A` in `M` is the
image of `B` under the map which sends `b` to `f (1 ⊗ b)`. -/
theorem integralClosure_eq_range (f : E ⊗[A] B →ₐ[E] M) (hf : Function.Surjective f) :
    integralClosure A M =
      ((f.restrictScalars A).comp Algebra.TensorProduct.includeRight).range := by
  let φ : B →ₐ[A] M := (f.restrictScalars A).comp Algebra.TensorProduct.includeRight
  change _ = φ.range
  have hA : Function.Injective (algebraMap A M) := by
    rw [IsScalarTower.algebraMap_eq A E M]
    exact (algebraMap E M).injective.comp (IsFractionRing.injective A E)
  have hφ : Function.Surjective φ.rangeRestrict := φ.rangeRestrict_surjective
  have : Module.Finite A φ.range := .of_surjective φ.rangeRestrict.toLinearMap hφ
  have : FormallyUnramified A φ.range := .of_surjective φ.rangeRestrict hφ
  have := IsDedekindDomain.of_formallyUnramified A φ.range
  -- every element of `M` is a quotient of the image of an element of `B` by an element of `A`
  have h (z : E ⊗[A] B) : ∃ a : A, a ≠ 0 ∧ ∃ b, algebraMap A M a * f z = φ b := by
    obtain ⟨⟨b, a⟩, h⟩ := IsLocalizedModule.surj A⁰ (TensorProduct.mk A E B 1) z
    refine ⟨a, nonZeroDivisors.coe_ne_zero a, b, ?_⟩
    rw [← Algebra.smul_def]
    exact (map_smul (f.restrictScalars A) (a : A) z).symm.trans (congrArg f h)
  have : IsFractionRing φ.range M := .of_field _ _ fun m ↦ by
    obtain ⟨z, rfl⟩ := hf m
    obtain ⟨a, ha, b, hb⟩ := h z
    exact ⟨⟨φ b, b, rfl⟩, algebraMap A _ a,
      (eq_div_iff ((map_ne_zero_iff _ hA).2 ha)).2 ((mul_comm _ _).trans hb)⟩
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have hx' : IsIntegral φ.range x := _root_.IsIntegral.tower_top (R := A) hx
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx'
    exact y.2
  · exact (Algebra.IsIntegral.isIntegral (R := A) (⟨x, hx⟩ : φ.range)).map φ.range.val

/-- **Quotient fields of the generic fibre are unramified.** Let `A` be a Dedekind domain with
fraction field `E`, `B` a commutative `A`-algebra which is finite and formally unramified, `M` a
field with compatible structures of an `A`-algebra and an `E`-algebra, and `f` a surjective
homomorphism of `E`-algebras from `E ⊗[A] B` to `M`. Then the integral closure of `A` in `M` is
formally unramified over `A`. -/
theorem integralClosure_of_surjective (f : E ⊗[A] B →ₐ[E] M) (hf : Function.Surjective f) :
    FormallyUnramified A (integralClosure A M) := by
  rw [integralClosure_eq_range f hf]
  exact .of_surjective _ (AlgHom.rangeRestrict_surjective _)

end Algebra.FormallyUnramified
