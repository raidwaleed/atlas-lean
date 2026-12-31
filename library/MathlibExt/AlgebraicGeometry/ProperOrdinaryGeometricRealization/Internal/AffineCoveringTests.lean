/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.CoveringComplex
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# The affine étale covering endofunctor

A surjective affine étale test over an affine scheme acts on affine tests by taking the fibre
product. The second projection is the augmentation. After one base change it admits a natural
section given by the diagonal; on geometric fibres a choice of lift gives a natural section
already before base change.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry

universe u

variable {X B V : Scheme.{u}}

/- The étale schemes over `B` whose source is affine. -/
def affine (B : Scheme.{u}) : ObjectProperty B.Etale := fun U => IsAffine U.left

/- The affine schemes étale over `B`. -/
abbrev Tests (B : Scheme.{u}) := (affine B).FullSubcategory

/- The source of a test. -/
abbrev base (U : Tests B) : Scheme.{u} := U.obj.left
/- The structure map of a test. -/
abbrev leg (U : Tests B) : base U ⟶ B := U.obj.hom
/- The map of schemes underlying a map of tests. -/
abbrev arrow {U U' : Tests B} (a : U ⟶ U') : base U ⟶ base U' := a.hom.left

/- The source of a test is affine. -/
instance affine_base (U : Tests B) : IsAffine (base U) := U.property
/- The structure map of a test is étale. -/
instance etale_leg (U : Tests B) : Etale (leg U) := U.obj.prop

/- The map underlying a map of tests commutes with the structure maps. -/
theorem over {U U' : Tests B} (a : U ⟶ U') : arrow a ≫ leg U' = leg U :=
  MorphismProperty.Over.w a.hom

/- Maps of tests are equal if their underlying maps of schemes are equal. -/
theorem arrow_ext {U U' : Tests B} {a b : U ⟶ U'} (e : arrow a = arrow b) : a = b :=
  (ObjectProperty.ι (affine B) ⋙ Scheme.Etale.forget _ ⋙ Over.forget _).map_injective e

/- The test given by an étale map from an affine scheme. -/
def mk {Z : Scheme.{u}} [IsAffine Z] (a : Z ⟶ B) [Etale a] : Tests B :=
  ⟨Scheme.Etale.mk a, inferInstanceAs (IsAffine Z)⟩

/- The map of tests given by a map of schemes over `B`. -/
def hom {U U' : Tests B} (f : base U ⟶ base U') (e : f ≫ leg U' = leg U) : U ⟶ U' :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk f e)

variable (w : B ⟶ X) [Etale w]

/- Composition with `w`, from the tests of `B` to the étale site of `X`. -/
def toSite : Tests B ⥤ X.Etale where
  obj U := Scheme.Etale.mk (leg U ≫ w)
  map {U U'} a := MorphismProperty.Over.homMk (arrow a) (by
    change arrow a ≫ leg U' ≫ w = leg U ≫ w
    rw [← Category.assoc, over])
  map_id _ := (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective rfl
  map_comp _ _ := (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective rfl

variable [IsAffine B] [IsAffine V] (p : V ⟶ B) [Etale p]

/- The identity test of an affine scheme. -/
def top (B : Scheme.{u}) [IsAffine B] : Tests B := mk (𝟙 B)

/- The fibre product of a test with `p`, as a test of `B`. -/
def step (U : Tests B) : Tests B := by
  letI : IsAffineHom p := isAffineHom_of_isAffine p
  exact mk (pullback.snd p (leg U) ≫ leg U)

/- The first projection of `step p U`. -/
abbrev first (U : Tests B) : base (step p U) ⟶ V := pullback.fst p (leg U)
/- The second projection of `step p U`. -/
abbrev second (U : Tests B) : base (step p U) ⟶ base U := pullback.snd p (leg U)

/- The fibre product square defining `step p U` is cartesian. -/
theorem square (U : Tests B) : IsPullback (first p U) (second p U) p (leg U) :=
  IsPullback.of_hasPullback _ _

/- The first projection followed by `p` is the structure map of `step p U`. -/
theorem first_over (U : Tests B) : first p U ≫ p = leg (step p U) := (square p U).w

/- The second projection followed by the structure map of `U` is that of `step p U`. -/
theorem second_over (U : Tests B) : second p U ≫ leg U = leg (step p U) := rfl

/- The map of tests into `step p U` given by its two components. -/
def lift {U Z : Tests B} (a : base Z ⟶ V) (b : Z ⟶ U) (h : a ≫ p = leg Z) : Z ⟶ step p U :=
  hom ((square p U).lift a (arrow b) (h.trans (over b).symm)) (by
    rw [← second_over, ← Category.assoc, IsPullback.lift_snd, over])

private theorem lift_first {U Z : Tests B} (a : base Z ⟶ V) (b : Z ⟶ U) (h : a ≫ p = leg Z) :
    arrow (lift p a b h) ≫ first p U = a := (square p U).lift_fst _ _ _

private theorem lift_second {U Z : Tests B} (a : base Z ⟶ V) (b : Z ⟶ U) (h : a ≫ p = leg Z) :
    arrow (lift p a b h) ≫ second p U = arrow b := (square p U).lift_snd _ _ _

/- The second projection of `step p U`, as a map of tests. -/
def drop (U : Tests B) : step p U ⟶ U := hom (second p U) (second_over p U)

/- The map between fibre products with `p` induced by a map of tests. -/
def extend {U U' : Tests B} (a : U ⟶ U') : step p U ⟶ step p U' :=
  lift p (first p U) (drop p U ≫ a) (first_over p U)

/- The map `extend p a` commutes with the first projections. -/
theorem extend_first {U U' : Tests B} (a : U ⟶ U') :
    arrow (extend p a) ≫ first p U' = first p U := lift_first p _ _ _

/- The map `extend p a` commutes with the second projections. -/
theorem extend_second {U U' : Tests B} (a : U ⟶ U') :
    arrow (extend p a) ≫ second p U' = second p U ≫ arrow a := lift_second p _ _ _

omit [IsAffine B] in
private theorem arrow_comp {U U' U'' : Tests B} (a : U ⟶ U') (b : U' ⟶ U'') :
    arrow (a ≫ b) = arrow a ≫ arrow b := rfl

omit [IsAffine B] in
private theorem arrow_id (U : Tests B) : arrow (𝟙 U) = 𝟙 _ := rfl

/- The fibre product with `p`, as an endofunctor of the tests. -/
def product : Tests B ⥤ Tests B where
  obj := step p
  map := extend p
  map_id U := by
    apply arrow_ext
    apply (square p U).hom_ext
    · rw [extend_first, arrow_id, Category.id_comp]
    · rw [extend_second, arrow_id, arrow_id, Category.comp_id, Category.id_comp]
  map_comp {U U' U''} a b := by
    apply arrow_ext
    apply (square p U'').hom_ext
    · rw [arrow_comp, Category.assoc, extend_first, extend_first, extend_first]
    · rw [arrow_comp, Category.assoc, extend_second, extend_second, arrow_comp,
        ← Category.assoc (arrow (extend p a)), extend_second, Category.assoc]

/- The second projection, as a natural transformation from `product p` to the identity. -/
def projection : product p ⟶ 𝟭 _ where
  app := drop p
  naturality _ _ a := arrow_ext (extend_second p a)

/- The map from `step p U` to `step p (step p U)` that repeats the first component. -/
def dup (U : Tests B) : step p U ⟶ step p (step p U) :=
  lift p (first p U) (𝟙 (step p U)) (first_over p U)

private theorem dup_first (U : Tests B) : arrow (dup p U) ≫ first p (step p U) = first p U :=
  lift_first p (first p U) (𝟙 (step p U)) (first_over p U)

private theorem dup_second (U : Tests B) : arrow (dup p U) ≫ second p (step p U) = 𝟙 _ :=
  lift_second p (first p U) (𝟙 (step p U)) (first_over p U)

/- The maps `dup p`, as a natural transformation. -/
def diagonal : product p ⟶ product p ⋙ product p where
  app U := dup p U
  naturality U U' a := by
    change extend p a ≫ dup p U' = dup p U ≫ extend p (extend p a)
    apply arrow_ext
    apply (square p (step p U')).hom_ext
    · rw [arrow_comp, arrow_comp, Category.assoc, Category.assoc, dup_first, extend_first,
        extend_first, dup_first]
    · rw [arrow_comp, arrow_comp, Category.assoc, Category.assoc, dup_second,
        extend_second, ← Category.assoc, dup_second, Category.id_comp, Category.comp_id]

/- The diagonal followed by the image of the projection is the identity. -/
theorem diagonal_projection (U : Tests B) :
    (diagonal p).app U ≫ (product p).map ((projection p).app U) = 𝟙 _ := by
  change dup p U ≫ extend p (drop p U) = 𝟙 (step p U)
  apply arrow_ext
  apply (square p U).hom_ext
  · rw [arrow_comp, Category.assoc, arrow_id, Category.id_comp, extend_first, dup_first]
  · rw [arrow_comp, Category.assoc, arrow_id, Category.id_comp, extend_second,
      ← Category.assoc, dup_second, Category.id_comp]
    rfl

section Geometric

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) [Surjective p]

/- The fibre functor at the geometric point `x`, on the tests of `B`. -/
abbrev points := toSite w ⋙ (Scheme.pointSmallEtale x).fiber

omit [IsAffine B] [IsAffine V] in
/- A point of `B` over a separably closed field lifts to `V`. -/
theorem exists_lift (a : Spec (.of Ω) ⟶ B) : ∃ b : Spec (.of Ω) ⟶ V, b ≫ p = a := by
  obtain ⟨z, hz⟩ := p.surjective (a default)
  obtain ⟨b, hb, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed p a z hz
  exact ⟨b, hb⟩

/- A lift of a point of `U` to a point of `step p U`. -/
def augment (U : Tests B) (y : (points w x).obj U) : (points w x).obj (step p U) := by
  let a := y.left ≫ leg U
  let z := (square p U).lift (exists_lift p a).choose y.left (exists_lift p a).choose_spec
  refine Over.homMk z ?_
  change z ≫ leg (step p U) ≫ w = x
  have he : z ≫ second p U = y.left := (square p U).lift_snd _ _ _
  rw [← second_over, Category.assoc (second p U), ← Category.assoc z (second p U), he]
  exact Over.w y

/- The first projection of `augment w p x U y` is the chosen lift. -/
theorem augment_first (U : Tests B) (y : (points w x).obj U) :
    (augment w p x U y).left ≫ first p U = (exists_lift p (y.left ≫ leg U)).choose :=
  (square p U).lift_fst _ _ _

/- The second projection of `augment w p x U y` is `y`. -/
theorem augment_second (U : Tests B) (y : (points w x).obj U) :
    (augment w p x U y).left ≫ second p U = y.left := (square p U).lift_snd _ _ _

/- The lifts `augment w p x`, as a natural transformation. -/
def pointSection : points w x ⟶ product p ⋙ points w x where
  app U := ↾(augment w p x U)
  naturality U U' a := by
    apply ConcreteCategory.hom_ext
    intro y
    apply (Over.forget X).map_injective
    change (augment w p x U' ((points w x).map a y)).left =
      (augment w p x U y).left ≫ arrow (extend p a)
    apply (square p U').hom_ext
    · rw [augment_first, Category.assoc, extend_first, augment_first]
      change (exists_lift p ((y.left ≫ arrow a) ≫ leg U')).choose = _
      rw [Category.assoc, over]
    · rw [augment_second, Category.assoc, extend_second, ← Category.assoc, augment_second]
      rfl

/- The map `pointSection w p x` splits the projection on points. -/
theorem pointSection_projection (U : Tests B) :
    (pointSection w p x).app U ≫ (points w x).map ((projection p).app U) = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro y
  apply (Over.forget X).map_injective
  exact augment_second w p x U y

end Geometric

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering
