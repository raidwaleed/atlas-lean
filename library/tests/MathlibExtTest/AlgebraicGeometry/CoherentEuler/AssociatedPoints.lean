/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.AssociatedPoints
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Tests for associated points

On a locally Noetherian scheme, a point is associated to a sheaf of modules if and only if the
maximal ideal of its local ring is the annihilator of an element of the stalk. The generic point is
the only associated point of the structure sheaf of an integral locally Noetherian scheme. So a
function on such a scheme is zero if its germ at the generic point is zero.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X : Scheme.{u}}

-- On a locally Noetherian scheme, the maximal ideal at an associated point is the annihilator of an
-- element.
example [IsLocallyNoetherian X] {F : X.Modules} (x : X) :
    x ∈ associatedPoints F ↔ ∃ m : F.presheaf.stalk x,
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) =
        (⊥ : Submodule (X.presheaf.stalk x) (F.presheaf.stalk x)).colon {m} :=
  isAssociatedPrime_iff.trans (and_iff_right inferInstance)

variable [IsIntegral X] [IsLocallyNoetherian X]

-- The zero ideal is the only associated prime of a domain.
private theorem associatedPrimes_of_isDomain (A : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] : associatedPrimes A A = {⊥} := by
  ext P
  rw [Set.mem_singleton_iff, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  constructor
  · rintro ⟨hP, a, rfl⟩
    refine eq_bot_iff.2 fun r hr ↦ ?_
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, mul_eq_zero] at hr
    refine hr.resolve_right fun ha ↦ hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    simp [ha]
  · rintro rfl
    exact ⟨Ideal.isPrime_bot, 1, by ext r; simp [Submodule.mem_colon_singleton]⟩

-- The structure sheaf of an integral scheme has one associated point, the generic point.
private theorem associatedPoints_structureModule :
    associatedPoints (structureModule X) = {genericPoint X} := by
  ext x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have := isNoetherianRing_of_isAffineOpen hU
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have hη : genericPoint X ∈ U := (genericPoint_specializes x).mem_open U.isOpen hx
  have hbot : (hU.primeIdealOf ⟨genericPoint X, hη⟩).asIdeal = ⊥ := by
    rw [hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    rfl
  have h₁ := mem_associatedPoints_iff (isQC_structureModule (X := X)) hU ⟨x, hx⟩
  have h₂ : associatedPrimes Γ(X, U) Γ(structureModule X, U) = {⊥} :=
    associatedPrimes_of_isDomain Γ(X, U)
  rw [h₂, Set.mem_singleton_iff, ← hbot] at h₁
  refine h₁.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₃ := congrArg hU.fromSpec (PrimeSpectrum.ext h)
    rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at h₃
  · obtain rfl : x = genericPoint X := h
    rfl

example : associatedPoints (structureModule X) = {genericPoint X} :=
  associatedPoints_structureModule

-- A function on an integral scheme is zero if its germ at the generic point is zero.
example {U : X.Opens} (hU : genericPoint X ∈ U) {f : Γ(structureModule X, U)}
    (hf : (structureModule X).presheaf.germ U (genericPoint X) hU f = 0) : f = 0 :=
  eq_zero_of_germ_associatedPoints_eq_zero isQC_structureModule fun x hx hxU ↦ by
    rw [associatedPoints_structureModule, Set.mem_singleton_iff] at hx
    subst hx
    exact hf

end MathlibExt.AlgebraicGeometry.ModulesCohomology
