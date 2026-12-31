/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.TriangleShift
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.Descent

/-!
# Mayer-Vietoris rows of a distinguished triangle

A distinguished triangle `A ⟶ B₁ ⊞ B₂ ⟶ Z ⟶ A⟦1⟧` gives exact rows on maps into the shifts of an
object, and two such triangles with compatible additive maps give the five-term ladder.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {T : Type*} [Category* T] [HasZeroObject T] [Preadditive T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/- A square `A, B₁, B₂, Z` with a boundary map, exact in the triangulated sense. -/
structure Square (A B₁ B₂ Z : T) where
  a₁ : A ⟶ B₁
  a₂ : A ⟶ B₂
  b₁ : B₁ ⟶ Z
  b₂ : B₂ ⟶ Z
  δ : Z ⟶ A⟦(1 : ℤ)⟧
  distinguished : Triangle.mk (biprod.lift a₁ (-a₂)) (biprod.desc b₁ b₂) δ ∈ distTriang T

variable {A B₁ B₂ Z : T} (S : Square A B₁ B₂ Z) (K : T)

/- The difference of the two restrictions to the intersection. -/
def Square.diff (n : ℤ) : (B₁ ⟶ K⟦n⟧) × (B₂ ⟶ K⟦n⟧) →+ (A ⟶ K⟦n⟧) where
  toFun u := S.a₁ ≫ u.1 - S.a₂ ≫ u.2
  map_zero' := by simp
  map_add' u v := by simp only [Prod.fst_add, Prod.snd_add, Preadditive.comp_add]; abel

/- The two restrictions. -/
def Square.restr (n : ℤ) : (Z ⟶ K⟦n⟧) →+ (B₁ ⟶ K⟦n⟧) × (B₂ ⟶ K⟦n⟧) where
  toFun z := (S.b₁ ≫ z, S.b₂ ≫ z)
  map_zero' := by simp
  map_add' u v := by simp

/- The connecting map. -/
def Square.conn (m n : ℤ) (h : m + 1 = n) : (A ⟶ K⟦m⟧) →+ (Z ⟶ K⟦n⟧) where
  toFun w := S.δ ≫ w⟦(1 : ℤ)⟧' ≫ (shiftFunctorAdd' T m 1 n h).inv.app K
  map_zero' := by simp
  map_add' u v := by simp

lemma Square.lift_desc {n : ℤ} (u : B₁ ⟶ K⟦n⟧) (v : B₂ ⟶ K⟦n⟧) :
    biprod.lift S.a₁ (-S.a₂) ≫ biprod.desc u v = S.a₁ ≫ u - S.a₂ ≫ v := by
  rw [biprod.lift_desc, Preadditive.neg_comp, sub_eq_add_neg]

theorem Square.exact_restr_diff (n : ℤ) : Function.Exact (S.restr K n) (S.diff K n) := by
  have hz : biprod.lift S.a₁ (-S.a₂) ≫ biprod.desc S.b₁ S.b₂ = 0 :=
    comp_distTriang_mor_zero₁₂ _ S.distinguished
  rintro ⟨u, v⟩
  constructor
  · intro h
    have h' : biprod.lift S.a₁ (-S.a₂) ≫ biprod.desc u v = 0 := (S.lift_desc K u v).trans h
    obtain ⟨z, hz⟩ := Triangle.yoneda_exact₂ _ S.distinguished (biprod.desc u v) h'
    have hz' : biprod.desc u v = biprod.desc S.b₁ S.b₂ ≫ z := hz
    refine ⟨z, Prod.ext ?_ ?_⟩
    · have := congrArg (biprod.inl ≫ ·) hz'
      change S.b₁ ≫ z = u
      simpa using this.symm
    · have := congrArg (biprod.inr ≫ ·) hz'
      change S.b₂ ≫ z = v
      simpa using this.symm
  · rintro ⟨z, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    change S.a₁ ≫ S.b₁ ≫ z - S.a₂ ≫ S.b₂ ≫ z = 0
    rw [← S.lift_desc K (S.b₁ ≫ z) (S.b₂ ≫ z)]
    have hd : biprod.desc (S.b₁ ≫ z) (S.b₂ ≫ z) = biprod.desc S.b₁ S.b₂ ≫ z := by
      apply biprod.hom_ext' <;> simp
    rw [hd, ← Category.assoc, hz, zero_comp]

theorem Square.exact_conn_restr (m n : ℤ) (h : m + 1 = n) :
    Function.Exact (S.conn K m n h) (S.restr K n) := by
  have hz : biprod.desc S.b₁ S.b₂ ≫ S.δ = 0 := comp_distTriang_mor_zero₂₃ _ S.distinguished
  have h₁ : S.b₁ ≫ S.δ = 0 := by simpa using congrArg (biprod.inl ≫ ·) hz
  have h₂ : S.b₂ ≫ S.δ = 0 := by simpa using congrArg (biprod.inr ≫ ·) hz
  let e := (shiftFunctorAdd' T m 1 n h).app K
  intro z
  constructor
  · intro hr
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj hr
    have h' : biprod.desc S.b₁ S.b₂ ≫ z = 0 := by
      apply biprod.hom_ext'
      · simpa using e₁
      · simpa using e₂
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ S.distinguished z h'
    obtain ⟨w, hw⟩ := (shiftFunctor T (1 : ℤ)).map_surjective
      (show A⟦(1 : ℤ)⟧ ⟶ (K⟦m⟧)⟦(1 : ℤ)⟧ from g ≫ e.hom)
    refine ⟨w, ?_⟩
    change S.δ ≫ w⟦(1 : ℤ)⟧' ≫ e.inv = z
    rw [hw, Category.assoc, Iso.hom_inv_id]
    exact (congrArg (S.δ ≫ ·) (Category.comp_id g)).trans hg.symm
  · rintro ⟨w, rfl⟩
    refine Prod.ext ?_ ?_
    · change S.b₁ ≫ S.δ ≫ _ = 0
      rw [← Category.assoc, h₁, zero_comp]
    · change S.b₂ ≫ S.δ ≫ _ = 0
      rw [← Category.assoc, h₂, zero_comp]

theorem Square.exact_diff_conn (m n : ℤ) (h : m + 1 = n) :
    Function.Exact (S.diff K m) (S.conn K m n h) := by
  have hz : S.δ ≫ (biprod.lift S.a₁ (-S.a₂))⟦(1 : ℤ)⟧' = 0 :=
    comp_distTriang_mor_zero₃₁ _ S.distinguished
  let e := (shiftFunctorAdd' T m 1 n h).app K
  intro w
  constructor
  · intro hw
    have h₁ : S.δ ≫ w⟦(1 : ℤ)⟧' = 0 := by
      have h₂ : (S.δ ≫ w⟦(1 : ℤ)⟧') ≫ e.inv = 0 := (Category.assoc _ _ _).trans hw
      exact (cancel_mono e.inv).mp (h₂.trans zero_comp.symm)
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ S.distinguished)
      (w⟦(1 : ℤ)⟧') h₁
    obtain ⟨u, hu⟩ := (shiftFunctor T (1 : ℤ)).map_surjective
      (show (B₁ ⊞ B₂)⟦(1 : ℤ)⟧ ⟶ (K⟦m⟧)⟦(1 : ℤ)⟧ from g)
    have hg' : w⟦(1 : ℤ)⟧' = (-(biprod.lift S.a₁ (-S.a₂))⟦(1 : ℤ)⟧') ≫ u⟦(1 : ℤ)⟧' := by
      rw [hu]; exact hg
    have hw' : w = biprod.lift S.a₁ (-S.a₂) ≫ (-u) := by
      apply (shiftFunctor T (1 : ℤ)).map_injective
      rw [hg', Preadditive.comp_neg, Functor.map_neg, Functor.map_comp, Preadditive.neg_comp]
    refine ⟨(biprod.inl ≫ (-u), biprod.inr ≫ (-u)), ?_⟩
    change S.a₁ ≫ biprod.inl ≫ (-u) - S.a₂ ≫ biprod.inr ≫ (-u) = w
    rw [← S.lift_desc K, hw']
    congr 1
    apply biprod.hom_ext' <;> simp
  · rintro ⟨⟨u, v⟩, rfl⟩
    change S.δ ≫ (S.a₁ ≫ u - S.a₂ ≫ v)⟦(1 : ℤ)⟧' ≫ e.inv = 0
    rw [← S.lift_desc K, Functor.map_comp, Category.assoc, ← Category.assoc, hz, zero_comp]

variable {A' B₁' B₂' Z' : T} (S' : Square A' B₁' B₂' Z') (K' : T)

/- Two exact squares and additive maps compatible with restrictions and connecting maps give the
five-term ladder. -/
def ladder (m n m' n' : ℤ) (h : m + 1 = n) (h' : m' + 1 = n')
    (fA : (A ⟶ K⟦m⟧) →+ (A' ⟶ K'⟦m'⟧)) (fA' : (A ⟶ K⟦n⟧) →+ (A' ⟶ K'⟦n'⟧))
    (f₁ : (B₁ ⟶ K⟦m⟧) →+ (B₁' ⟶ K'⟦m'⟧)) (f₁' : (B₁ ⟶ K⟦n⟧) →+ (B₁' ⟶ K'⟦n'⟧))
    (f₂ : (B₂ ⟶ K⟦m⟧) →+ (B₂' ⟶ K'⟦m'⟧)) (f₂' : (B₂ ⟶ K⟦n⟧) →+ (B₂' ⟶ K'⟦n'⟧))
    (fZ : (Z ⟶ K⟦n⟧) →+ (Z' ⟶ K'⟦n'⟧))
    (e₁ : ∀ u, fA (S.a₁ ≫ u) = S'.a₁ ≫ f₁ u) (e₂ : ∀ u, fA (S.a₂ ≫ u) = S'.a₂ ≫ f₂ u)
    (e₁' : ∀ u, fA' (S.a₁ ≫ u) = S'.a₁ ≫ f₁' u) (e₂' : ∀ u, fA' (S.a₂ ≫ u) = S'.a₂ ≫ f₂' u)
    (z₁ : ∀ u, f₁' (S.b₁ ≫ u) = S'.b₁ ≫ fZ u) (z₂ : ∀ u, f₂' (S.b₂ ≫ u) = S'.b₂ ≫ fZ u)
    (c : ∀ w, fZ (S.conn K m n h w) = S'.conn K' m' n' h' (fA w)) :
    Ladder (f₁.prodMap f₂) fA fZ (f₁'.prodMap f₂') fA' where
  f := S.diff K m
  g := S.conn K m n h
  h := S.restr K n
  i := S.diff K n
  f' := S'.diff K' m'
  g' := S'.conn K' m' n' h'
  h' := S'.restr K' n'
  i' := S'.diff K' n'
  sq₁ := AddMonoidHom.ext fun u => by
    change S'.a₁ ≫ f₁ u.1 - S'.a₂ ≫ f₂ u.2 = fA (S.a₁ ≫ u.1 - S.a₂ ≫ u.2)
    rw [map_sub, e₁, e₂]
  sq₂ := AddMonoidHom.ext fun w => (c w).symm
  sq₃ := AddMonoidHom.ext fun u => Prod.ext (z₁ u).symm (z₂ u).symm
  sq₄ := AddMonoidHom.ext fun u => by
    change S'.a₁ ≫ f₁' u.1 - S'.a₂ ≫ f₂' u.2 = fA' (S.a₁ ≫ u.1 - S.a₂ ≫ u.2)
    rw [map_sub, e₁', e₂']
  ex₁ := S.exact_diff_conn K m n h
  ex₂ := S.exact_conn_restr K m n h
  ex₃ := S.exact_restr_diff K n
  ex₁' := S'.exact_diff_conn K' m' n' h'
  ex₂' := S'.exact_conn_restr K' m' n' h'
  ex₃' := S'.exact_restr_diff K' n'

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
