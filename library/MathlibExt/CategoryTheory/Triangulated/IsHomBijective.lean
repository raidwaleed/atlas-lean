/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.TriangleShift
public import Mathlib.CategoryTheory.Triangulated.Triangulated

/-!
# Dévissage for the full faithfulness of a triangulated functor

Let `F : C ⥤ D` be a triangulated functor. We say that `F` is bijective on graded morphisms from `X`
to `Y` (`Functor.IsHomBijective`) if the maps `(X⟦m⟧ ⟶ Y⟦n⟧) → (F (X⟦m⟧) ⟶ F (Y⟦n⟧))` are
bijective for all integers `m` and `n`. We show that this condition is stable under extensions
(`IsHomBijective.of_triangle_left`, `IsHomBijective.of_triangle_right`), under isomorphisms and
retracts (`IsHomBijective.of_retract`), and that it suffices to consider the case `m = 0`
(`isHomBijective_of_shift`).
-/

public section

namespace CategoryTheory

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D]

/-- A functor which is bijective on morphisms from `X` to `Y` is bijective on morphisms between
retracts of `X` and `Y`. -/
theorem Functor.bijective_map_of_retract (F : C ⥤ D) {X Y X' Y' : C} (iX : X' ⟶ X) (pX : X ⟶ X')
    (hX : iX ≫ pX = 𝟙 X') (iY : Y' ⟶ Y) (pY : Y ⟶ Y') (hY : iY ≫ pY = 𝟙 Y')
    (h : Function.Bijective (F.map : (X ⟶ Y) → _)) :
    Function.Bijective (F.map : (X' ⟶ Y') → _) := by
  constructor
  · intro f g hfg
    have h₁ : pX ≫ f ≫ iY = pX ≫ g ≫ iY := h.1 (by rw [F.map_comp, F.map_comp, hfg]; simp)
    have h₂ := congrArg (fun φ ↦ iX ≫ φ ≫ pY) h₁
    simpa [reassoc_of% hX, hY] using h₂
  · intro f
    obtain ⟨g, hg⟩ := h.2 (F.map pX ≫ f ≫ F.map iY)
    refine ⟨iX ≫ g ≫ pY, ?_⟩
    rw [F.map_comp, F.map_comp, hg]
    simp only [Category.assoc]
    rw [← F.map_comp, hY, F.map_id, Category.comp_id, ← F.map_comp_assoc, hX, F.map_id,
      Category.id_comp]

/-- Bijectivity on a hom-set is invariant under isomorphisms of its two objects. -/
theorem Functor.bijective_map_of_iso (F : C ⥤ D) {X Y X' Y' : C} (eX : X ≅ X') (eY : Y ≅ Y')
    (h : Function.Bijective (F.map : (X ⟶ Y) → _)) :
    Function.Bijective (F.map : (X' ⟶ Y') → _) :=
  F.bijective_map_of_retract eX.inv eX.hom eX.inv_hom_id eY.inv eY.hom eY.inv_hom_id h

variable [HasShift C ℤ]

namespace Functor

/-! ### Bijectivity on graded morphisms -/

section Shift

variable (F : C ⥤ D)

/-- A functor is bijective on graded morphisms from `X` to `Y` if it is bijective on morphisms
between all shifts of `X` and `Y`. -/
def IsHomBijective (X Y : C) : Prop :=
  ∀ m n : ℤ, Function.Bijective (F.map : (X⟦m⟧ ⟶ Y⟦n⟧) → _)

variable {F}

/-- Bijectivity on all shifted hom-sets gives bijectivity on the unshifted hom-set. -/
theorem IsHomBijective.bijective_map {X Y : C} (h : F.IsHomBijective X Y) :
    Function.Bijective (F.map : (X ⟶ Y) → _) :=
  F.bijective_map_of_iso ((shiftFunctorZero C ℤ).app X) ((shiftFunctorZero C ℤ).app Y) (h 0 0)

private theorem IsHomBijective.bijective_map_shift {X Y : C} (h : F.IsHomBijective X Y) (n : ℤ) :
    Function.Bijective (F.map : (X ⟶ Y⟦n⟧) → _) :=
  F.bijective_map_of_iso ((shiftFunctorZero C ℤ).app X) (Iso.refl _) (h 0 n)

/-- Bijectivity on shifted hom-sets passes to retracts in both variables. -/
theorem IsHomBijective.of_retract {X Y X' Y' : C} (h : F.IsHomBijective X Y) (iX : X' ⟶ X)
    (pX : X ⟶ X') (hX : iX ≫ pX = 𝟙 X') (iY : Y' ⟶ Y) (pY : Y ⟶ Y') (hY : iY ≫ pY = 𝟙 Y') :
    F.IsHomBijective X' Y' :=
  fun m n ↦ F.bijective_map_of_retract (iX⟦m⟧') (pX⟦m⟧')
    (by rw [← Functor.map_comp, hX, Functor.map_id]) (iY⟦n⟧') (pY⟦n⟧')
    (by rw [← Functor.map_comp, hY, Functor.map_id]) (h m n)

/-- Bijectivity on shifted hom-sets is preserved by isomorphisms in both variables. -/
theorem IsHomBijective.of_iso {X Y X' Y' : C} (h : F.IsHomBijective X Y) (eX : X ≅ X')
    (eY : Y ≅ Y') : F.IsHomBijective X' Y' :=
  h.of_retract eX.inv eX.hom eX.inv_hom_id eY.inv eY.hom eY.inv_hom_id

/-- Shifting the source preserves bijectivity on shifted hom-sets. -/
theorem IsHomBijective.shift_left {X Y : C} (h : F.IsHomBijective X Y) (a : ℤ) :
    F.IsHomBijective (X⟦a⟧) Y :=
  fun m n ↦ F.bijective_map_of_iso ((shiftFunctorAdd C a m).app X) (Iso.refl _) (h (a + m) n)

/-- Shifting the target preserves bijectivity on shifted hom-sets. -/
theorem IsHomBijective.shift_right {X Y : C} (h : F.IsHomBijective X Y) (a : ℤ) :
    F.IsHomBijective X (Y⟦a⟧) :=
  fun m n ↦ F.bijective_map_of_iso (Iso.refl _) ((shiftFunctorAdd C a n).app Y) (h m (a + n))

variable [HasShift D ℤ] [F.CommShift ℤ]

/-- The vanishing of the graded morphisms of degree `n` can be tested after applying the functor. -/
theorem IsHomBijective.subsingleton_shift_iff {X Y : C} (h : F.IsHomBijective X Y)
    (n : ℤ) : Subsingleton (X ⟶ Y⟦n⟧) ↔ Subsingleton (F.obj X ⟶ (F.obj Y)⟦n⟧) :=
  (Equiv.subsingleton_congr (Equiv.ofBijective _ (h.bijective_map_shift n))).trans
    (Equiv.subsingleton_congr ((F.commShiftIso n).app Y).homToEquiv)

variable (F) in
/-- Bijectivity on graded morphisms may be checked without shifting the first variable. -/
theorem isHomBijective_of_shift {X Y : C}
    (h : ∀ n : ℤ, Function.Bijective (F.map : (X ⟶ Y⟦n⟧) → _)) : F.IsHomBijective X Y := by
  intro m n
  refine F.bijective_map_of_iso (Iso.refl _)
    ((shiftFunctorAdd' C (n - m) m n (by omega)).symm.app Y) ?_
  have h₁ : (F.map : (X⟦m⟧ ⟶ (Y⟦n - m⟧)⟦m⟧) → _) ∘ (shiftFunctor C m).map =
      (fun φ ↦ (F.commShiftIso m).hom.app X ≫ φ ≫ (F.commShiftIso m).inv.app (Y⟦n - m⟧)) ∘
        (shiftFunctor D m).map ∘ (F.map : (X ⟶ Y⟦n - m⟧) → _) := by
    funext φ
    have h₂ := F.commShiftIso_hom_naturality φ m
    refine (cancel_mono ((F.commShiftIso m).hom.app (Y⟦n - m⟧))).1 (h₂.trans ?_)
    simp
  rw [← Function.Bijective.of_comp_iff _ ((FullyFaithful.ofFullyFaithful
    (shiftFunctor C m)).map_bijective _ _), h₁]
  refine Function.Bijective.comp ?_ (((FullyFaithful.ofFullyFaithful
    (shiftFunctor D m)).map_bijective _ _).comp (h _))
  exact (Iso.homCongr ((F.commShiftIso m).symm.app X)
    ((F.commShiftIso m).symm.app (Y⟦n - m⟧))).bijective

end Shift

/-! ### Dévissage -/

variable [HasZeroObject C] [HasZeroObject D] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

/-- The five lemma for morphisms out of a distinguished triangle. -/
theorem bijective_map_of_triangle_left {T : Triangle C} (hT : T ∈ distTriang C) {Y : C}
    (h₁ : Function.Bijective (F.map : (T.obj₁ ⟶ Y) → _))
    (h₃ : Function.Bijective (F.map : (T.obj₃ ⟶ Y) → _))
    (h₁' : Function.Bijective (F.map : (T.obj₁⟦(1 : ℤ)⟧ ⟶ Y) → _))
    (h₃' : Function.Bijective (F.map : (T.obj₃⟦(-1 : ℤ)⟧ ⟶ Y) → _)) :
    Function.Bijective (F.map : (T.obj₂ ⟶ Y) → _) := by
  have hF := F.map_distinguished _ hT
  have hFr := F.map_distinguished _ (rot_of_distTriang _ hT)
  constructor
  · refine (injective_iff_map_eq_zero (F.mapAddHom (X := T.obj₂) (Y := Y))).2 ?_
    intro φ hφ
    replace hφ : F.map φ = 0 := hφ
    obtain ⟨ψ, rfl⟩ := Triangle.yoneda_exact₂ T hT φ (h₁.1 (by rw [F.map_comp, hφ]; simp))
    rw [F.map_comp] at hφ
    obtain ⟨χ', hχ'⟩ := Triangle.yoneda_exact₂ _ hFr (F.map ψ) hφ
    obtain ⟨χ, rfl⟩ := h₁'.2 χ'
    have hψ : ψ = T.mor₃ ≫ χ := h₃.1 (hχ'.trans (F.map_comp _ _).symm)
    rw [hψ, comp_distTriang_mor_zero₂₃_assoc _ hT, zero_comp]
  · intro φ'
    obtain ⟨α, hα⟩ := h₁.2 (F.map T.mor₁ ≫ φ')
    have hT' := inv_rot_of_distTriang _ hT
    obtain ⟨β, hβ⟩ : ∃ β : T.obj₂ ⟶ Y, α = T.mor₁ ≫ β :=
      Triangle.yoneda_exact₂ _ hT' α (h₃'.1 (by
        refine (F.map_comp _ _).trans ((congrArg (F.map T.invRotate.mor₁ ≫ ·) hα).trans ?_)
        have h : F.map T.invRotate.mor₁ ≫ F.map T.mor₁ = 0 :=
          (F.map_comp _ _).symm.trans ((congrArg F.map (comp_distTriang_mor_zero₁₂ _ hT')).trans
            (F.map_zero _ _))
        exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ') h).trans zero_comp)).trans
          (F.map_zero _ _).symm))
    obtain ⟨γ', hγ'⟩ := Triangle.yoneda_exact₂ _ hF (φ' - F.map β) (by
      refine (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 ?_)
      rw [hβ, F.map_comp] at hα
      exact hα.symm)
    obtain ⟨γ, rfl⟩ := h₃.2 γ'
    refine ⟨β + T.mor₂ ≫ γ, ?_⟩
    rw [F.map_add, F.map_comp]
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.1 hγ').symm

/-- The five lemma for morphisms to a distinguished triangle. -/
theorem bijective_map_of_triangle_right {T : Triangle C} (hT : T ∈ distTriang C) {X : C}
    (h₁ : Function.Bijective (F.map : (X ⟶ T.obj₁) → _))
    (h₃ : Function.Bijective (F.map : (X ⟶ T.obj₃) → _))
    (h₁' : Function.Bijective (F.map : (X ⟶ T.obj₁⟦(1 : ℤ)⟧) → _))
    (h₃' : Function.Bijective (F.map : (X ⟶ T.obj₃⟦(-1 : ℤ)⟧) → _)) :
    Function.Bijective (F.map : (X ⟶ T.obj₂) → _) := by
  have hF := F.map_distinguished _ hT
  have hT' := inv_rot_of_distTriang _ hT
  have hF' := F.map_distinguished _ hT'
  constructor
  · refine (injective_iff_map_eq_zero (F.mapAddHom (X := X) (Y := T.obj₂))).2 ?_
    intro φ hφ
    replace hφ : F.map φ = 0 := hφ
    obtain ⟨ψ, rfl⟩ := Triangle.coyoneda_exact₂ T hT φ (h₃.1 (by rw [F.map_comp, hφ]; simp))
    rw [F.map_comp] at hφ
    obtain ⟨χ', hχ'⟩ := Triangle.coyoneda_exact₂ _ hF' (F.map ψ) hφ
    obtain ⟨χ, rfl⟩ := h₃'.2 χ'
    have hψ : ψ = χ ≫ T.invRotate.mor₁ := h₁.1 (hχ'.trans (F.map_comp _ _).symm)
    have h₀ : T.invRotate.mor₁ ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hT'
    rw [hψ]
    exact (Category.assoc _ _ _).trans ((congrArg (χ ≫ ·) h₀).trans comp_zero)
  · intro φ'
    obtain ⟨γ, hγ⟩ := h₃.2 (φ' ≫ F.map T.mor₂)
    obtain ⟨β, hβ⟩ := Triangle.coyoneda_exact₃ _ hT γ (h₁'.1 (by
      rw [F.map_comp, hγ, Category.assoc, ← F.map_comp, comp_distTriang_mor_zero₂₃ _ hT, F.map_zero,
        F.map_zero, comp_zero]))
    obtain ⟨α', hα'⟩ := Triangle.coyoneda_exact₂ _ hF (φ' - F.map β) (by
      refine (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 ?_)
      rw [hβ, F.map_comp] at hγ
      exact hγ.symm)
    obtain ⟨α, rfl⟩ := h₁.2 α'
    refine ⟨β + α ≫ T.mor₁, ?_⟩
    rw [F.map_add, F.map_comp]
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.1 hα').symm

variable {F}

/-- Bijectivity on graded morphisms is stable under extensions in the first variable. -/
theorem IsHomBijective.of_triangle_left {T : Triangle C} (hT : T ∈ distTriang C) {Y : C}
    (h₁ : F.IsHomBijective T.obj₁ Y) (h₃ : F.IsHomBijective T.obj₃ Y) :
    F.IsHomBijective T.obj₂ Y := by
  intro m n
  exact F.bijective_map_of_triangle_left (Triangle.shift_distinguished T hT m) (h₁ m n) (h₃ m n)
    (F.bijective_map_of_iso ((shiftFunctorAdd C m 1).app T.obj₁) (Iso.refl _) (h₁ (m + 1) n))
    (F.bijective_map_of_iso ((shiftFunctorAdd C m (-1)).app T.obj₃) (Iso.refl _) (h₃ (m + -1) n))

/-- Bijectivity on graded morphisms is stable under extensions in the second variable. -/
theorem IsHomBijective.of_triangle_right {T : Triangle C} (hT : T ∈ distTriang C) {X : C}
    (h₁ : F.IsHomBijective X T.obj₁) (h₃ : F.IsHomBijective X T.obj₃) :
    F.IsHomBijective X T.obj₂ := by
  intro m n
  exact F.bijective_map_of_triangle_right (Triangle.shift_distinguished T hT n) (h₁ m n) (h₃ m n)
    (F.bijective_map_of_iso (Iso.refl _) ((shiftFunctorAdd C n 1).app T.obj₁) (h₁ m (n + 1)))
    (F.bijective_map_of_iso (Iso.refl _) ((shiftFunctorAdd C n (-1)).app T.obj₃) (h₃ m (n + -1)))

/-- Bijectivity on graded morphisms passes to finite sums of retracts in the first variable: it is
enough that the identity of `X'` is a finite sum of endomorphisms which factor through `X`. -/
theorem IsHomBijective.of_sum_left {X Y X' : C} (h : F.IsHomBijective X Y) {ι : Type*} [Fintype ι]
    (p : ι → (X' ⟶ X)) (i : ι → (X ⟶ X')) (hpi : ∑ j, p j ≫ i j = 𝟙 X') :
    F.IsHomBijective X' Y := by
  intro m n
  have h₁ : ∑ j, (p j)⟦m⟧' ≫ (i j)⟦m⟧' = 𝟙 (X'⟦m⟧) := by
    simp only [← Functor.map_comp]
    rw [← Functor.map_sum, hpi, Functor.map_id]
  constructor
  · intro f g hfg
    rw [← Category.id_comp f, ← Category.id_comp g, ← h₁, Preadditive.sum_comp,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Category.assoc, Category.assoc]
    refine congrArg _ ((h m n).1 ?_)
    rw [F.map_comp, F.map_comp, hfg]
  · intro f
    choose g hg using fun j ↦ (h m n).2 (F.map ((i j)⟦m⟧') ≫ f)
    refine ⟨∑ j, (p j)⟦m⟧' ≫ g j, ?_⟩
    rw [F.map_sum]
    simp only [F.map_comp, hg]
    simp only [← Category.assoc, ← F.map_comp]
    rw [← Preadditive.sum_comp, ← F.map_sum, h₁, F.map_id, Category.id_comp]

/-- Bijectivity on graded morphisms passes to finite sums of retracts in the second variable. -/
theorem IsHomBijective.of_sum_right {X Y Y' : C} (h : F.IsHomBijective X Y) {ι : Type*} [Fintype ι]
    (p : ι → (Y' ⟶ Y)) (i : ι → (Y ⟶ Y')) (hpi : ∑ j, p j ≫ i j = 𝟙 Y') :
    F.IsHomBijective X Y' := by
  intro m n
  have h₁ : ∑ j, (p j)⟦n⟧' ≫ (i j)⟦n⟧' = 𝟙 (Y'⟦n⟧) := by
    simp only [← Functor.map_comp]
    rw [← Functor.map_sum, hpi, Functor.map_id]
  constructor
  · intro f g hfg
    rw [← Category.comp_id f, ← Category.comp_id g, ← h₁, Preadditive.comp_sum,
      Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ (i j)⟦n⟧') ((h m n).1 ?_)
    rw [F.map_comp, F.map_comp, hfg]
  · intro f
    choose g hg using fun j ↦ (h m n).2 (f ≫ F.map ((p j)⟦n⟧'))
    refine ⟨∑ j, g j ≫ (i j)⟦n⟧', ?_⟩
    rw [F.map_sum]
    simp only [F.map_comp, hg, Category.assoc]
    simp only [← F.map_comp]
    rw [← Preadditive.comp_sum, ← F.map_sum, h₁, F.map_id, Category.comp_id]

variable (F) in
/-- A triangulated functor is bijective on shifted hom-sets when the source is a zero object. -/
theorem isHomBijective_of_isZero_left {X : C} (hX : IsZero X) (Y : C) : F.IsHomBijective X Y := by
  intro m n
  have h₁ : IsZero (X⟦m⟧) := (shiftFunctor C m).map_isZero hX
  have h₂ : IsZero (F.obj (X⟦m⟧)) := F.map_isZero h₁
  exact ⟨fun f g _ ↦ h₁.eq_of_src f g, fun f ↦ ⟨0, h₂.eq_of_src _ _⟩⟩

variable (F) in
/-- A triangulated functor is bijective on shifted hom-sets when the target is a zero object. -/
theorem isHomBijective_of_isZero_right (X : C) {Y : C} (hY : IsZero Y) : F.IsHomBijective X Y := by
  intro m n
  have h₁ : IsZero (Y⟦n⟧) := (shiftFunctor C n).map_isZero hY
  have h₂ : IsZero (F.obj (Y⟦n⟧)) := F.map_isZero h₁
  exact ⟨fun f g _ ↦ h₁.eq_of_tgt f g, fun f ↦ ⟨0, h₂.eq_of_tgt _ _⟩⟩

end Functor

end CategoryTheory
