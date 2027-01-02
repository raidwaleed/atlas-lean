/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGCospanResolution
import MathlibExt.AlgebraicGeometry.DGCategoryCoproduct

/-!
# Tests for resolving a DG cospan

For the two inclusions of the rational scalar category in its disjoint double, the augmented
legs must still reach distinct objects. We also exercise the relative lifting property by
lifting from the entire right-hand category, not just from the common source.
-/

public section

open CategoryTheory MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

local notation "scalar" => algebraCategory (Mon.trivial (Cochains ℚ))

example : let P := dg_category_coproduct ℚ scalar scalar
    let R := dg_cospan_resolution ℚ scalar P.category P.category P.inl P.inr
    ∃ b : R.base, (R.resolvedF ≫ R.leftAugmentation).obj b ≠
      (R.resolvedG ≫ R.rightAugmentation).obj b := by
  let P := dg_category_coproduct ℚ scalar scalar
  let R := dg_cospan_resolution ℚ scalar P.category P.category P.inl P.inr
  obtain ⟨b, _⟩ := R.base_weak.essentiallySurjective (PUnit.unit : scalar)
  refine ⟨b, ?_⟩
  change (R.resolvedF ≫ R.leftAugmentation).obj b ≠ (R.resolvedG ≫ R.rightAugmentation).obj b
  rw [R.f_eq, R.g_eq]
  intro h
  have he := (P.inl_object _).symm.trans ((congrArg P.objects h).trans (P.inr_object _))
  exact Sum.inl_ne_inr he

/-- For the two identity legs of the rational scalar category, any DG functor out of the
resolved right vertex lifts along any trivial fibration. -/
theorem MathlibExtTest.DGCospanResolution.scalarRightLifts (E F : DGCat ℚ) (p : E ⟶ F)
    (hp : IsTrivialFibration p) :
    let R := dg_cospan_resolution ℚ scalar scalar scalar (𝟙 _) (𝟙 _)
    ∀ b : R.right ⟶ F, ∃ l : R.right ⟶ E, l ≫ p = b := by
  intro R b
  obtain ⟨a, ha⟩ := R.base_cofibrant E F p hp (R.resolvedG ≫ b)
  obtain ⟨l, _, hl⟩ := R.g_cofibration E F p hp a b ha
  exact ⟨l, hl⟩
