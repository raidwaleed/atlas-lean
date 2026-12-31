/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineOpenComplement
public import MathlibExt.AlgebraicGeometry.CartierIdealSection

/-!
# Tests for line bundles with prescribed zeros

The test is that every nonempty affine open subset of an integral separated locally Noetherian
scheme with factorial local rings is the set of the points at which some global section of some line
bundle does not vanish.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace
open MathlibExt.AlgebraicGeometry.CartierIdealModels
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (IsLineBundle)
open AlgebraicGeometry.Scheme.Modules (zeroSchemeIdeal)

universe u

example {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated] [IsLocallyNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] : ∃ (L : X.Modules) (θ : 𝟙_ X.Modules ⟶ L), IsLineBundle L ∧
      ((zeroSchemeIdeal θ).support : Set X) = (U : Set X)ᶜ := by
  let Z : Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  obtain ⟨L, θ, hL, hθ⟩ := exists_isLineBundle_zeroSchemeIdeal_eq _
    (isEffectiveCartier_vanishingIdeal_compl hU (Z := Z) rfl)
  exact ⟨L, θ, hL, by rw [hθ, Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl⟩
