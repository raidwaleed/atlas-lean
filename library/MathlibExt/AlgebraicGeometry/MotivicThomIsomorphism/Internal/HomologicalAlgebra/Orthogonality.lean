/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.TriangleShift

/-!
# Maps into shifts of an object that do not see a morphism

In a pretriangulated category, precomposition with `f` is bijective on maps into all shifts of `K`
exactly when there is no nonzero map from the cone of `f` to a shift of `K`. The objects `K` with
this property are closed under extensions.
-/

set_option autoImplicit false
@[expose] public section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomotopyInvariance
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {T : Type*} [Category* T] [HasZeroObject T] [Preadditive T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/- There is no nonzero map from `M` to a shift of `K`. -/
def Orthogonal (M K : T) : Prop := ∀ (n : ℤ) (v : M ⟶ K⟦n⟧), v = 0

variable {Y X M : T} {f : Y ⟶ X} {g : X ⟶ M} {h : M ⟶ Y⟦(1 : ℤ)⟧}

/- Bijectivity of precomposition with `f`, for all shifts, is orthogonality to the cone. -/
theorem bijective_iff_orthogonal (hT : Triangle.mk f g h ∈ distTriang T) (K : T) :
    (∀ n : ℤ, Function.Bijective (fun u : X ⟶ K⟦n⟧ => f ≫ u)) ↔ Orthogonal M K := by
  constructor
  · intro hb n v
    have h₁ : g ≫ v = 0 := by
      apply (hb n).1
      change f ≫ g ≫ v = f ≫ 0
      have hz : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
      rw [← Category.assoc, hz, zero_comp, comp_zero]
    obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ _ hT v h₁
    let e := (shiftFunctorAdd' T (n - 1) 1 n (by omega)).app K
    obtain ⟨w', hw'⟩ := (shiftFunctor T (1 : ℤ)).map_surjective (w ≫ e.hom)
    obtain ⟨u, hu⟩ := (hb (n - 1)).2 w'
    have h₂ : w = f⟦(1 : ℤ)⟧' ≫ u⟦(1 : ℤ)⟧' ≫ e.inv := by
      have hu' : f ≫ u = w' := hu
      rw [← Category.assoc, ← Functor.map_comp, hu', hw', Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have hz : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    have hw₁ : v = h ≫ w := hw
    rw [hw₁, h₂, ← Category.assoc, hz, zero_comp]
  · intro ho n
    constructor
    · intro u u' he
      have h₁ : f ≫ (u - u') = 0 := by rw [Preadditive.comp_sub, sub_eq_zero]; exact he
      obtain ⟨v, hv⟩ := Triangle.yoneda_exact₂ _ hT (u - u') h₁
      rw [ho n v, comp_zero] at hv
      exact sub_eq_zero.mp hv
    · intro v
      let e := (shiftFunctorAdd' T n 1 (n + 1) rfl).app K
      have h₁ : h ≫ v⟦(1 : ℤ)⟧' = 0 := by
        have := ho (n + 1) (h ≫ v⟦(1 : ℤ)⟧' ≫ e.inv)
        rw [← Category.assoc] at this
        exact (cancel_mono e.inv).mp (this.trans zero_comp.symm)
      obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) (v⟦(1 : ℤ)⟧') h₁
      obtain ⟨u, hu⟩ := (shiftFunctor T (1 : ℤ)).map_surjective
        (show X⟦(1 : ℤ)⟧ ⟶ (K⟦n⟧)⟦(1 : ℤ)⟧ from w)
      refine ⟨-u, (shiftFunctor T (1 : ℤ)).map_injective ?_⟩
      have hw' : v⟦(1 : ℤ)⟧' = (-f⟦(1 : ℤ)⟧') ≫ u⟦(1 : ℤ)⟧' := by rw [hu]; exact hw
      calc
        (f ≫ (-u))⟦(1 : ℤ)⟧' = -(f ≫ u)⟦(1 : ℤ)⟧' := by rw [Preadditive.comp_neg, Functor.map_neg]
        _ = -(f⟦(1 : ℤ)⟧' ≫ u⟦(1 : ℤ)⟧') := by rw [Functor.map_comp]
        _ = v⟦(1 : ℤ)⟧' := by rw [hw', Preadditive.neg_comp]

/- Orthogonality passes to extensions. -/
theorem Orthogonal.extension {K₁ K₂ K₃ : T} {a : K₁ ⟶ K₂} {b : K₂ ⟶ K₃} {c : K₃ ⟶ K₁⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a b c ∈ distTriang T) (h₁ : Orthogonal M K₁) (h₃ : Orthogonal M K₃) :
    Orthogonal M K₂ := by
  intro n v
  obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished _ hT n) v
    (h₃ n _)
  rw [hw, h₁ n w]
  exact zero_comp

omit [HasZeroObject T] [∀ (n : ℤ), (shiftFunctor T n).Additive] [Pretriangulated T] in
/- Orthogonality passes to shifts. -/
theorem Orthogonal.shift {K : T} (hK : Orthogonal M K) (m : ℤ) : Orthogonal M (K⟦m⟧) := by
  intro n v
  let e := (shiftFunctorAdd T m n).app K
  exact (cancel_mono e.inv).mp ((hK _ (v ≫ e.inv)).trans zero_comp.symm)

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomotopyInvariance
