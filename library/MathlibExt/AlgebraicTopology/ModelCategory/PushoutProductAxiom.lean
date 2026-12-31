/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantTensorPowers
public import MathlibExt.CategoryTheory.Monoidal.PushoutProductInitial

/-!
# The pushout-product part of the monoidal model axioms

The three laws concern pushout-products of two cofibrations, or of one trivial cofibration and
another cofibration, in the selected monoidal model-category setting. They are independent of a
unit witness. The generic fixed-right map-property result also requires isomorphism stability
and preservation of the two stated empty colimits.

Tensor cofibrancy assumes closedness and that every right tensor preserves the empty colimit;
fixed-left preservation assumes only the latter. Fixed-right preservation assumes that every left
tensor preserves the empty colimit and uses the horizontal initial-map comparison, with braiding
omitted. The braided closed setting supplies all of these hypotheses, so it is a special case.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.MorphismProperty
open scoped MonoidalCategory

namespace HomotopicalAlgebra

section RightTensorProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [CategoryWithCofibrations C] [HasInitial C] [HasPushouts C]

/-- In a monoidal category with cofibrations, an initial object and pushouts, right tensor by
cofibrant `K` preserves an isomorphism-stable property `P` under `PushoutProductLe P
(cofibrations C) P`. For `i : A ⟶ B` in `P`, both `tensorLeft A` and `tensorLeft B` must
preserve the empty colimit. -/
theorem whiskerRight_mem_of_isCofibrant
    (P : MorphismProperty C) [P.RespectsIso]
    (hPP : PushoutProductLe P (cofibrations C) P)
    {A B : C} (i : A ⟶ B) (K : C) [IsCofibrant K]
    [PreservesColimit (Functor.empty.{0} C) (tensorLeft A)]
    [PreservesColimit (Functor.empty.{0} C) (tensorLeft B)]
    (hi : P i) : P (i ▷ K) := by
  have hbox := hPP i (initial.to K) hi ((cofibration_iff _).mp inferInstance)
  exact (P.arrow_mk_iso_iff
    (MonoidalCategory.Arrow.PushoutProduct.isInitialRightIsoOfTensor
      (Arrow.mk i) initialIsInitial (K := K)
      (IsInitial.isInitialObj (tensorLeft A) (⊥_ C) initialIsInitial)
      (IsInitial.isInitialObj (tensorLeft B) (⊥_ C) initialIsInitial))).mp hbox

end RightTensorProperty

variable (C : Type u) [Category.{v} C] [ModelCategory C] [MonoidalCategory C]


variable {C}

/-- For a selected monoidal model structure in a braided category, the ordinary cofibration
pushout-product law together with the left-trivial law gives all three pushout-product laws.
The whole-arrow braiding derives the cofibration-by-trivial-cofibration right branch. -/
theorem monoidalPushoutProductAxiom_of_left [BraidedCategory C]
    (hC : PushoutProductLe (cofibrations C) (cofibrations C) (cofibrations C))
    (hT : PushoutProductLe (trivialCofibrations C) (cofibrations C)
      (trivialCofibrations C)) :
    MonoidalPushoutProductAxiom C where
  cofibration_pushoutProduct := hC
  trivial_pushoutProduct_left := hT
  trivial_pushoutProduct_right := by
    intro A B K L i j hi hj
    exact ((trivialCofibrations C).arrow_mk_iso_iff
      (MonoidalCategory.Arrow.PushoutProduct.braiding (Arrow.mk j) (Arrow.mk i))).mp
      (hT j i hj hi)

namespace MonoidalPushoutProductAxiom

variable [MonoidalClosed C] [∀ Y : C, PreservesColimit (Functor.empty.{0} C) (tensorRight Y)]
variable (hPP : MonoidalPushoutProductAxiom C)
include hPP

/-- In a closed monoidal model-category setting with the given pushout-product laws, where every
right tensor preserves the empty colimit, two cofibrant objects have cofibrant tensor product.
Closedness supplies empty-colimit preservation by left tensor; no unit axiom is needed. The
braided closed setting is a special case, since there the braiding supplies the right-tensor
preservation. -/
theorem isCofibrant_tensorObj (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    IsCofibrant (X ⊗ Y) :=
  isCofibrant_tensorObj_of_pushoutProduct hPP.cofibration_pushoutProduct X Y

omit [MonoidalClosed C] in
/-- Under the pushout-product laws in a monoidal model-category setting where every right tensor
preserves the empty colimit, left tensor by cofibrant `K` preserves cofibrations. That
preservation is used at both arrow endpoints; closedness is not needed. The braided closed
setting is a special case. -/
theorem whiskerLeft_mem_cofibrations
    (K : C) [IsCofibrant K] {A B : C} (i : A ⟶ B)
    (hi : cofibrations C i) : cofibrations C (K ◁ i) :=
  whiskerLeft_mem_of_isCofibrant (cofibrations C)
    hPP.cofibration_pushoutProduct K i hi

omit [MonoidalClosed C] in
/-- Under the pushout-product laws in a monoidal model-category setting where every right tensor
preserves the empty colimit, left tensor by cofibrant `K` preserves trivial cofibrations, using
the cofibration-by-trivial-cofibration law and that initial preservation; closedness is not
needed. The braided closed setting is a special case. -/
theorem whiskerLeft_mem_trivialCofibrations
    (K : C) [IsCofibrant K] {A B : C} (i : A ⟶ B)
    (hi : trivialCofibrations C i) : trivialCofibrations C (K ◁ i) :=
  whiskerLeft_mem_of_isCofibrant (trivialCofibrations C)
    hPP.trivial_pushoutProduct_right K i hi

omit [MonoidalClosed C] [∀ Y : C, PreservesColimit (Functor.empty.{0} C) (tensorRight Y)] in
/-- Under the pushout-product laws in a monoidal model-category setting where every left tensor
preserves the empty colimit, right tensor by cofibrant `K` preserves cofibrations. That
preservation is used at both arrow endpoints; the horizontal initial-map comparison needs no
braiding. The closed setting is a special case. -/
theorem whiskerRight_mem_cofibrations
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft X)]
    {A B : C} (i : A ⟶ B) (K : C) [IsCofibrant K]
    (hi : cofibrations C i) : cofibrations C (i ▷ K) :=
  whiskerRight_mem_of_isCofibrant (cofibrations C)
    hPP.cofibration_pushoutProduct i K hi

omit [MonoidalClosed C] [∀ Y : C, PreservesColimit (Functor.empty.{0} C) (tensorRight Y)] in
/-- Under the pushout-product laws in a monoidal model-category setting where every left tensor
preserves the empty colimit, right tensor by cofibrant `K` preserves trivial cofibrations. This
uses the trivial-cofibration-by-cofibration law and that preservation at both arrow endpoints,
with braiding omitted. The closed setting is a special case. -/
theorem whiskerRight_mem_trivialCofibrations
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft X)]
    {A B : C} (i : A ⟶ B) (K : C) [IsCofibrant K]
    (hi : trivialCofibrations C i) : trivialCofibrations C (i ▷ K) :=
  whiskerRight_mem_of_isCofibrant (trivialCofibrations C)
    hPP.trivial_pushoutProduct_left i K hi

/-- In the closed pushout-product setting where every right tensor preserves the empty colimit,
a cofibrant coordinate `K` and cofibrant ordinary unit give cofibrant finite powers, including
degree zero. Closedness provides empty-colimit preservation by left tensor throughout the
induction. The braided closed setting is a special case. -/
theorem isCofibrant_tensorPowObj
    (K : C) [IsCofibrant K] [IsCofibrant (𝟙_ C)] (r : ℕ) :
    IsCofibrant (TensorPower.tensorPowObj K r) := by
  let _ : ∀ n : ℕ, PreservesColimit (Functor.empty.{0} C)
      (tensorLeft (TensorPower.tensorPowObj K n)) := fun _ ↦ inferInstance
  exact isCofibrant_tensorPowObj_of_pushoutProduct hPP.cofibration_pushoutProduct K r

end MonoidalPushoutProductAxiom

end HomotopicalAlgebra
