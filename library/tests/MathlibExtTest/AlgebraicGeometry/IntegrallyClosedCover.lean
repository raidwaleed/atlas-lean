/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IntegrallyClosedCover

/-!
# Tests for the finite cover over the integral closure of the base in the function field

An integral scheme `Z` which is proper and dominant over the spectrum of a domain finitely generated
over a perfect field has a finite surjective cover by an integral scheme `Z'` which is proper over
the spectrum of a domain `A'`, such that every global function on `Z'` comes from an element of
`A'`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

example {k : Type u} [Field k] [PerfectField k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {Z : Scheme.{u}} [IsIntegral Z] (q : Z ⟶ Spec (.of A)) [IsProper q]
    [IsDominant q] : ∃ (A' : Type u) (_ : CommRing A') (_ : IsDomain A') (Z' : Scheme.{u})
      (_ : IsIntegral Z') (ν : Z' ⟶ Z) (q' : Z' ⟶ Spec (.of A')), IsFinite ν ∧ Surjective ν ∧
        IsProper q' ∧
          Function.Surjective ((Scheme.ΓSpecIso (.of A')).inv ≫ q'.appTop).hom := by
  obtain ⟨A', _, _, _, _, π, -, -, Z', _, ν, h₁, h₂, q', h₃, -, -, h⟩ :=
    exists_isFinite_surjective_forall_isIntegralElem_mem_range k q
  refine ⟨A', inferInstance, inferInstance, Z', inferInstance, ν, q', h₁, h₂, h₃, fun s ↦ ?_⟩
  -- a global function is integral over `A'`, because `q'` is proper
  obtain ⟨p, hp, hs⟩ : ((Scheme.ΓSpecIso (.of A')).inv ≫ q'.appTop).hom.IsIntegralElem s :=
    (RingHom.isIntegral_of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A')).inv).2).trans _ _
      (isIntegral_appTop_of_universallyClosed q') s
  obtain ⟨a, ha⟩ := h (Z'.germToFunctionField ⊤ s) ⟨p, hp, by
    have h₄ := congrArg (Z'.germToFunctionField ⊤).hom hs
    rwa [Polynomial.hom_eval₂, map_zero] at h₄⟩
  exact ⟨a, Z'.germToFunctionField_injective ⊤ ha⟩

end AlgebraicGeometry
