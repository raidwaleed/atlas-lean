/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import MathlibExt.Algebra.Category.Grp.FiniteColimitSupport

/-!
# Finite support in sums of abelian groups

Each element of a coproduct is annihilated by every map vanishing on a suitable finite
family of summands, since it is a finite sum of images of elements of the summands.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SumSections

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

variable {I : Type u} {V : I → AddCommGrpCat.{u}} {U : AddCommGrpCat.{u}}
    (ι : ∀ i, V i ⟶ U) (Y : AddCommGrpCat.{u})

/- Each element of a sum is killed by all maps that kill a certain finite set of summands. -/
theorem supported (h : IsColimit (Cofan.mk U ι)) (x : U) :
    ∃ s : Finset I, ∀ a : U ⟶ Y, (∀ i ∈ s, ι i ≫ a = 0) → a.hom x = 0 := by
  obtain ⟨s, y, rfl⟩ := IsColimit.exists_finite_sum.{u, u} h x
  refine ⟨s, fun a ha => ?_⟩
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => congrArg (fun f : V i ⟶ Y => f.hom (y i)) (ha i hi)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SumSections
