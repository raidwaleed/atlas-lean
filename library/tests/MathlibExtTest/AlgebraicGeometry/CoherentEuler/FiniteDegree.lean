/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.FiniteDegree

/-!
# Tests for the degree formula for finite morphisms

On a proper integral curve, the degree of the pullback of a line bundle to a finite cover is the
degree of the cover times the degree of the line bundle. In particular the two degrees are equal for
the normalization, which has degree one. The identity morphism gives back the intersection number.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.PrimeToEllAlterations

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X X' : Scheme.{u}} [IsIntegral X] [IsIntegral X'] (π : X' ⟶ X) [IsFinite π]
  (h : π (genericPoint X') = genericPoint X) {K : Type u} [Field K] (f : X ⟶ Spec (.of K))
  [IsProper f]

-- The degree of a line bundle `L` on a proper curve is `χ(L) - χ(𝒪)`.
private theorem chi_pullback (hd : topologicalKrullDim X ≤ 1) {L : X.Modules}
    (hL : IsLineBundle L) :
    chi (π ≫ f) ((Scheme.Modules.pullback π).obj L) - chi (π ≫ f) (structureModule X') =
      genericDegree π h * (chi f L - chi f (structureModule X)) := by
  have key := mix_pullback_of_isFinite π h f (d := 1) hd (fun _ ↦ L) fun _ ↦ hL
  change chi (π ≫ f) ((Scheme.Modules.pullback π).obj L ⊗ structureModule X') -
    chi (π ≫ f) (structureModule X') = genericDegree π h *
      (chi f (L ⊗ structureModule X) - chi f (structureModule X)) at key
  have e₁ : chi f (L ⊗ structureModule X) = chi f L := chi_congr (ρ_ L)
  have e₂ : chi (π ≫ f) ((Scheme.Modules.pullback π).obj L ⊗ structureModule X') =
      chi (π ≫ f) ((Scheme.Modules.pullback π).obj L) := chi_congr (ρ_ _)
  rwa [e₁, e₂] at key

-- A finite birational cover of a curve, for instance the normalization.
example (hd : topologicalKrullDim X ≤ 1) (hπ : genericDegree π h = 1) {L : X.Modules}
    (hL : IsLineBundle L) :
    chi (π ≫ f) ((Scheme.Modules.pullback π).obj L) - chi (π ≫ f) (structureModule X') =
      chi f L - chi f (structureModule X) := by
  rw [chi_pullback π h f hd hL, hπ, Nat.cast_one, one_mul]

example {d : ℕ} (hd : topologicalKrullDim X ≤ d) (L : Fin d → X.Modules)
    (hL : ∀ i, IsLineBundle (L i)) :
    mix (𝟙 X ≫ f) d (fun i ↦ (Scheme.Modules.pullback (𝟙 X)).obj (L i)) (structureModule X) =
      mix f d L (structureModule X) := by
  rw [mix_pullback_of_isFinite (𝟙 X) (by simp) f hd L hL, genericDegree_id, Nat.cast_one, one_mul]

end MathlibExt.AlgebraicGeometry.ModulesCohomology
