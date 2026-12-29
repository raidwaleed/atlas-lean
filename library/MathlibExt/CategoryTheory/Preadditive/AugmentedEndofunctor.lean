/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# The complex of iterates of an augmented endofunctor

Let `T : W ⥤ W` be an endofunctor with an augmentation `p : T ⟶ 𝟭 W`, let `x : W` and let
`G : W ⥤ A` be a functor to a preadditive category. We define a complex
`⋯ ⟶ G (T (T x)) ⟶ G (T x) ⟶ G x` by the recursive formula `d₀ = G p` and
`d (n + 1) = G p - (d n for the functor T ⋙ G)`. When `T w = u × w` is the product with a fixed
object, this is the augmented Čech complex of `u`, with its last factors written first.

We show that the differentials are natural in `G` (`diff_naturality`), that they compose to zero
(`diff_comp_diff`), and that a natural section of the augmentation after applying `G` gives the
identity of a contracting homotopy in positive degrees (`contraction`), so that the complex is exact
there (`exact_diff`).
-/

@[expose] public section

namespace CategoryTheory.AugmentedEndofunctor

open Category

variable {W : Type*} [Category* W] (T : W ⥤ W) (p : T ⟶ 𝟭 W) (x : W)

/-- The iterates of an endofunctor on an object. -/
def iter : ℕ → W
  | 0 => x
  | n + 1 => T.obj (iter n)

variable {A B : Type*} [Category* A] [Preadditive A] [Category* B] [Preadditive B]

/-- The image of the augmentation at an iterate. -/
def aug (G : W ⥤ A) (n : ℕ) : G.obj (iter T x (n + 1)) ⟶ G.obj (iter T x n) :=
  G.map (p.app (iter T x n))

/-- Reindexing of a morphism between iterates for the functor `T ⋙ G`. -/
def shiftHom {G : W ⥤ A} {m n : ℕ} (f : (T ⋙ G).obj (iter T x m) ⟶ (T ⋙ G).obj (iter T x n)) :
    G.obj (iter T x (m + 1)) ⟶ G.obj (iter T x (n + 1)) := f

/-- The component of a natural transformation at an iterate, for the functor `T ⋙ G`. -/
def sectionHom {G : W ⥤ A} (s : G ⟶ T ⋙ G) (n : ℕ) :
    G.obj (iter T x n) ⟶ G.obj (iter T x (n + 1)) := s.app (iter T x n)

/-- The differentials of the complex of iterates. -/
def diff : ∀ (n : ℕ) (G : W ⥤ A), G.obj (iter T x (n + 1)) ⟶ G.obj (iter T x n)
  | 0, G => aug T p x G 0
  | n + 1, G => aug T p x G (n + 1) - shiftHom T x (diff n (T ⋙ G))

private theorem diff_zero (G : W ⥤ A) : diff T p x 0 G = aug T p x G 0 := rfl

/-- Each successive differential subtracts the shifted previous one from the augmentation. -/
theorem diff_succ (n : ℕ) (G : W ⥤ A) :
    diff T p x (n + 1) G = aug T p x G (n + 1) - shiftHom T x (diff T p x n (T ⋙ G)) := rfl

omit [Preadditive A] in
private theorem aug_naturality {G G' : W ⥤ A} (α : G ⟶ G') (n : ℕ) :
    aug T p x G n ≫ α.app (iter T x n) = α.app (iter T x (n + 1)) ≫ aug T p x G' n :=
  α.naturality (p.app (iter T x n))

/-- The differentials are natural in the functor. -/
theorem diff_naturality (n : ℕ) {G G' : W ⥤ A} (α : G ⟶ G') :
    diff T p x n G ≫ α.app (iter T x n) = α.app (iter T x (n + 1)) ≫ diff T p x n G' := by
  induction n generalizing G G' with
  | zero => exact α.naturality (p.app x)
  | succ n ih =>
    rw [diff_succ, diff_succ, Preadditive.sub_comp, Preadditive.comp_sub]
    exact congrArg₂ (· - ·) (aug_naturality T p x α _) (ih (T.whiskerLeft α))

/-- Additive functors commute with the differentials. -/
theorem diff_comp (n : ℕ) (G : W ⥤ A) (F : A ⥤ B) [F.Additive] :
    diff T p x n (G ⋙ F) = F.map (diff T p x n G) := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    rw [diff_succ, diff_succ, F.map_sub]
    exact congrArg (aug T p x (G ⋙ F) (n + 1) - ·) (ih (T ⋙ G))

/-- Two consecutive differentials compose to zero. -/
theorem diff_comp_diff (n : ℕ) (G : W ⥤ A) :
    diff T p x (n + 1) G ≫ diff T p x n G = 0 := by
  induction n generalizing G with
  | zero =>
    rw [diff_succ, diff_zero, Preadditive.sub_comp, sub_eq_zero]
    refine (G.map_comp _ _).symm.trans (Eq.trans ?_ (G.map_comp _ _))
    exact congrArg G.map (p.naturality (p.app x)).symm
  | succ n ih =>
    have h : shiftHom T x (diff T p x (n + 1) (T ⋙ G)) ≫ aug T p x G (n + 1) =
        aug T p x G (n + 1 + 1) ≫ diff T p x (n + 1) G :=
      diff_naturality T p x (n + 1) (Functor.whiskerRight p G)
    have h' : shiftHom T x (diff T p x (n + 1) (T ⋙ G)) ≫ shiftHom T x (diff T p x n (T ⋙ G)) = 0 :=
      ih (T ⋙ G)
    rw [diff_succ T p x (n + 1) G, Preadditive.sub_comp, ← h, sub_eq_zero]
    conv_rhs => rw [diff_succ T p x n G, Preadditive.comp_sub, h', sub_zero]

/-- The identity of a contracting homotopy, in positive degrees, given by a natural section of the
augmentation. -/
theorem contraction (n : ℕ) (G : W ⥤ A) (s : G ⟶ T ⋙ G)
    (hs : ∀ n, sectionHom T x s (n + 1) ≫ aug T p x G (n + 1) = 𝟙 _) :
    sectionHom T x s (n + 1) ≫ diff T p x (n + 1) G + diff T p x n G ≫ sectionHom T x s n =
      𝟙 (G.obj (iter T x (n + 1))) := by
  have h : diff T p x n G ≫ sectionHom T x s n =
      sectionHom T x s (n + 1) ≫ shiftHom T x (diff T p x n (T ⋙ G)) := diff_naturality T p x n s
  rw [diff_succ, Preadditive.comp_sub, h, sub_add_cancel, hs]

end CategoryTheory.AugmentedEndofunctor

namespace CategoryTheory.AugmentedEndofunctor

variable {W : Type*} [Category* W] (T : W ⥤ W) (p : T ⟶ 𝟭 W) (x : W)
  {A : Type*} [Category* A] [Abelian A]

/-- The complex of iterates is exact in positive degrees if the augmentation has a natural
section. -/
theorem exact_diff (n : ℕ) (G : W ⥤ A) (s : G ⟶ T ⋙ G)
    (hs : ∀ n, sectionHom T x s (n + 1) ≫ aug T p x G (n + 1) = 𝟙 _) :
    (ShortComplex.mk (diff T p x (n + 1) G) (diff T p x n G) (diff_comp_diff T p x n G)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro X f hf
  refine ⟨X, 𝟙 X, inferInstance, f ≫ sectionHom T x s (n + 1), ?_⟩
  replace hf : f ≫ diff T p x n G = 0 := hf
  have h := congrArg (f ≫ ·) (contraction T p x n G s hs)
  dsimp only at h
  rw [Preadditive.comp_add, Category.comp_id, reassoc_of% hf, Limits.zero_comp, add_zero] at h
  rw [Category.id_comp, Category.assoc]
  exact h.symm

/-- For a comonad `T`, the complex of iterates of a composition `T ⋙ G` is exact in positive
degrees, because it is contracted by the comultiplication. -/
theorem exact_diff_comonad (T : Comonad W) (n : ℕ) (G : W ⥤ A) :
    (ShortComplex.mk (diff T.toFunctor T.ε x (n + 1) (T.toFunctor ⋙ G))
      (diff T.toFunctor T.ε x n (T.toFunctor ⋙ G))
      (diff_comp_diff T.toFunctor T.ε x n (T.toFunctor ⋙ G))).Exact :=
  exact_diff T.toFunctor T.ε x n (T.toFunctor ⋙ G) (Functor.whiskerRight T.δ G) fun _ ↦
    (G.map_comp _ _).symm.trans ((congrArg G.map (T.right_counit _)).trans (G.map_id _))

/-- Exactness of the complex of iterates is transported along a natural transformation which is
invertible on the relevant iterates. -/
theorem exact_diff_of_natTrans (n : ℕ) {G G' : W ⥤ A} (β : G ⟶ G')
    (hβ : ∀ m, IsIso (β.app (iter T x m)))
    (h : (ShortComplex.mk (diff T p x (n + 1) G) (diff T p x n G)
      (diff_comp_diff T p x n G)).Exact) :
    (ShortComplex.mk (diff T p x (n + 1) G') (diff T p x n G')
      (diff_comp_diff T p x n G')).Exact := by
  let S := ShortComplex.mk (diff T p x (n + 1) G) (diff T p x n G) (diff_comp_diff T p x n G)
  let S' := ShortComplex.mk (diff T p x (n + 1) G') (diff T p x n G') (diff_comp_diff T p x n G')
  let e : S ≅ S' := ShortComplex.isoMk (asIso (β.app (iter T x (n + 1 + 1))))
    (asIso (β.app (iter T x (n + 1)))) (asIso (β.app (iter T x n)))
    (diff_naturality T p x (n + 1) β).symm (diff_naturality T p x n β).symm
  exact ShortComplex.exact_of_iso e h

/-- Let `F` be an additive functor. The complex of iterates for `G ⋙ F` is exact in degree `n + 1`
if and only if the image under `F` of the complex of iterates for `G` is. -/
theorem exact_diff_comp_iff {B : Type*} [Category* B] [Abelian B] (n : ℕ) (G : W ⥤ A) (F : A ⥤ B)
    [F.Additive] :
    (ShortComplex.mk (diff T p x (n + 1) (G ⋙ F)) (diff T p x n (G ⋙ F))
      (diff_comp_diff T p x n (G ⋙ F))).Exact ↔
    ((ShortComplex.mk (diff T p x (n + 1) G) (diff T p x n G)
      (diff_comp_diff T p x n G)).map F).Exact := by
  have key {X Y Z : B} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f = f') (hg : g = g') (h : f ≫ g = 0)
      (h' : f' ≫ g' = 0) : (ShortComplex.mk f g h).Exact ↔ (ShortComplex.mk f' g' h').Exact := by
    subst hf hg
    rfl
  exact key (diff_comp T p x (n + 1) G F) (diff_comp T p x n G F) _ _

end CategoryTheory.AugmentedEndofunctor
