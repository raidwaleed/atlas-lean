/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.FixedComparison
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Closure of the comparison property in the source

For a triangulated functor and a fixed target, the sources on which maps in every degree
are preserved bijectively form a triangulated subcategory. They are closed under any
coproduct carried to a coproduct.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FixedComparison

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [HasZeroObject C] [HasZeroObject D]
    [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    [F.IsTriangulated] (Y : C)

/- `F` is bijective on maps from all shifts of `X` to `Y`. -/
def Out (X : C) : Prop := ∀ n : ℤ, At F (X⟦n⟧) Y

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D] [F.Additive]
    [F.CommShift ℤ] [F.IsTriangulated] in
omit [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ] in
/- Bijectivity on maps to `Y` is invariant under isomorphism of the source. -/
theorem out_iso {X Z : C} (e : X ≅ Z) (h : At F Z Y) : At F X Y := by
  constructor
  · intro a b hab
    change F.map a = F.map b at hab
    rw [← cancel_epi e.inv]
    apply h.1
    rw [F.map_comp, F.map_comp, hab]
  · intro f
    obtain ⟨a, ha⟩ := h.2 (F.map e.inv ≫ f)
    exact ⟨e.hom ≫ a, by rw [F.map_comp, ha, ← Category.assoc, ← F.map_comp, Iso.hom_inv_id,
      F.map_id, Category.id_comp]⟩

variable {F Y} in
omit [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive] in
omit [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D] [F.Additive] in
omit [F.CommShift ℤ] [F.IsTriangulated] in
omit [Preadditive C] [Preadditive D] [HasShift D ℤ] in
/- The condition `Out F Y X` includes the unshifted maps. -/
theorem Out.at_zero {X : C} (h : Out F Y X) : At F X Y :=
  out_iso F Y ((shiftFunctorZero C ℤ).symm.app X) (h 0)

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive] in
omit [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D] [F.Additive] in
omit [F.CommShift ℤ] [F.IsTriangulated] in
omit [Preadditive C] [Preadditive D] [HasShift D ℤ] in
/- The condition `Out F Y` is closed under shifts. -/
theorem out_shift {X : C} (h : Out F Y X) (m : ℤ) : Out F Y (X⟦m⟧) := fun n =>
  out_iso F Y ((shiftFunctorAdd C m n).symm.app X) (h (m + n))

/- Bijectivity on maps to `Y` passes to the middle term of a triangle. -/
theorem out_middle (T : Triangle C) (hT : T ∈ distTriang C)
    (hl : At F T.obj₁ Y) (hr : At F T.obj₃ Y)
    (hl' : At F (T.obj₁⟦(1 : ℤ)⟧) Y) (hr' : At F (T.obj₃⟦(-1 : ℤ)⟧) Y) :
    At F T.obj₂ Y := by
  let S := F.mapTriangle.obj T
  have hs := F.map_distinguished T hT
  have hi := inv_rot_of_distTriang T hT
  constructor
  · suffices ∀ a : T.obj₂ ⟶ Y, F.map a = 0 → a = 0 from
      fun a b e => sub_eq_zero.mp (this _ (by rw [F.map_sub, e, sub_self]))
    intro a ha
    have hz : T.mor₁ ≫ a = 0 := hl.1 (by rw [F.map_comp, ha, comp_zero, F.map_zero])
    obtain ⟨b, rfl⟩ := T.yoneda_exact₂ hT a hz
    rw [F.map_comp] at ha
    obtain ⟨c, hc⟩ := S.yoneda_exact₃ hs (F.map b) ha
    obtain ⟨d, hd⟩ := hl'.2 ((F.commShiftIso (1 : ℤ)).hom.app T.obj₁ ≫ c)
    have he : b = T.mor₃ ≫ d := hr.1 (by
      rw [F.map_comp, hd, ← Category.assoc]
      exact hc)
    rw [he, ← Category.assoc, comp_distTriang_mor_zero₂₃ T hT, zero_comp]
  · intro f
    obtain ⟨b, hb⟩ := hl.2 (F.map T.mor₁ ≫ f)
    have hz : T.invRotate.mor₁ ≫ b = 0 := hr'.1 (by
      rw [F.map_comp, hb, ← Category.assoc, ← F.map_comp,
        show T.invRotate.mor₁ ≫ T.mor₁ = 0 from comp_distTriang_mor_zero₁₂ _ hi,
        F.map_zero, zero_comp, F.map_zero])
    obtain ⟨a, ha⟩ := T.invRotate.yoneda_exact₂ hi b hz
    change T.obj₂ ⟶ Y at a
    change b = T.mor₁ ≫ a at ha
    rw [ha, F.map_comp] at hb
    obtain ⟨c, hc⟩ := S.yoneda_exact₂ hs (f - F.map a)
      (show F.map T.mor₁ ≫ (f - F.map a) = 0 by rw [Preadditive.comp_sub, hb, sub_self])
    obtain ⟨d, hd⟩ := hr.2 c
    refine ⟨T.mor₂ ≫ d + a, ?_⟩
    rw [F.map_add, F.map_comp, hd]
    exact (congrArg (· + F.map a) hc.symm).trans (sub_add_cancel _ _)

/- The condition `Out F Y` passes to the third term of a triangle. -/
theorem out_third (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : Out F Y T.obj₁) (h₂ : Out F Y T.obj₂) : Out F Y T.obj₃ := by
  intro n
  let S := T.rotate⟦n⟧
  have h : S ∈ distTriang C := T.rotate.shift_distinguished (rot_of_distTriang _ hT) n
  exact out_middle F Y S h (h₂ n) (out_shift F Y h₁ 1 n)
    (out_shift F Y h₂ n 1) (out_shift F Y (out_shift F Y h₁ 1) n (-1))

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D] [F.Additive]
    [F.CommShift ℤ] [F.IsTriangulated] in
omit [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ] in
private theorem out_sum {J : Type*} (V : J → C) {U : C} (ι : ∀ i, V i ⟶ U)
    (h₁ : IsColimit (Cofan.mk U ι)) (h₂ : IsColimit (Cofan.mk (F.obj U) fun i => F.map (ι i)))
    (hv : ∀ i, At F (V i) Y) : At F U Y := by
  constructor
  · intro a b e
    refine Cofan.IsColimit.hom_ext h₁ _ _ fun i => (hv i).1 ?_
    rw [F.map_comp, F.map_comp, e]
  · intro f
    choose g hg using fun i => (hv i).2 (F.map (ι i) ≫ f)
    refine ⟨Cofan.IsColimit.desc h₁ g, Cofan.IsColimit.hom_ext h₂ _ _ fun i => ?_⟩
    change F.map (ι i) ≫ F.map _ = F.map (ι i) ≫ f
    have hi : ι i ≫ Cofan.IsColimit.desc h₁ g = g i := Cofan.IsColimit.fac h₁ g i
    rw [← F.map_comp, hi, hg]

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive] in
omit [HasZeroObject C] [HasZeroObject D] [Pretriangulated C] [Pretriangulated D] [F.Additive] in
omit [F.CommShift ℤ] [F.IsTriangulated] in
omit [Preadditive C] [Preadditive D] [HasShift D ℤ] in
/- The condition `Out F Y` is closed under coproducts preserved by `F`. -/
theorem out_coproduct {J : Type*} [PreservesColimitsOfShape (Discrete J) F]
    (V : J → C) {U : C} (ι : ∀ i, V i ⟶ U)
    (h : IsColimit (Cofan.mk U ι)) (hv : ∀ i, Out F Y (V i)) : Out F Y U := by
  intro n
  let H := shiftFunctor C n
  let a := isColimitCofanMkObjOfIsColimit H V ι h
  exact out_sum F Y (fun i => H.obj (V i)) (fun i => H.map (ι i)) a
    (isColimitCofanMkObjOfIsColimit F _ _ a) (fun i => hv i n)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FixedComparison
