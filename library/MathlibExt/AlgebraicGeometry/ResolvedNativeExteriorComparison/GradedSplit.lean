/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Disk
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Comparison
public import Mathlib.Algebra.DirectSum.Module

/-!
# The graded free cover of a cofibrant module

For a DG algebra over a commutative ring, use one shifted copy of the algebra for each
homogeneous element of a graded module. If the module underlies a cofibrant native module,
there exists a graded section of the cover. With the given action model, balanced tensoring
with that cofibrant module preserves degreewise injections and exact pairs of equivariant
cochain maps between associative right actions. For degreewise surjections only the target
right action needs to be associative.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.Algebra.Homology
open scoped DirectSum
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence renaming pair → tensorBilin

universe u

variable {k : Type u} [CommRing k] {S : DGAlgebra k} {p q r i j t : ℤ}

namespace GradedAction

variable (U : GradedAction S)

/-- A label records a degree and a module element in that degree. -/
abbrev Label := Σ i, U.V i

/-- The coefficient of label `m` in total degree `i` has degree `i - m.1`. -/
abbrev Slot (i : ℤ) (m : U.Label) := DGHom k (i - m.1) (vertex S) (vertex S)

private def multiply (h : i + p = j) (a : DGHom k p (vertex S) (vertex S)) (m : U.Label) :
    U.Slot i m →ₗ[k] U.Slot j m where
  toFun b := dgComp k a b (by omega)
  map_add' b c := dgComp_add k a b c _
  map_smul' c b := dgComp_smul k c a b _

private def operate (h : i + p = j) :
    DGHom k p (vertex S) (vertex S) →ₗ[k] (⨁ m, U.Slot i m) →ₗ[k] (⨁ m, U.Slot j m) where
  toFun a := DirectSum.lmap (U.multiply h a)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro m
    exact add_dgComp k a b (x m) _
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro m
    exact smul_dgComp k c a (x m) _

/-- The sum of the shifted regular actions indexed by all homogeneous elements
of `U`. -/
@[no_expose] def free : GradedAction S where
  V i := ModuleCat.of k (⨁ m, U.Slot i m)
  act h := U.operate h
  unit x := by
    apply DFinsupp.ext
    intro m
    exact dgId_dgComp k (x m)
  mul {p q r i j t} a b h hi ht x := by
    apply DFinsupp.ext
    intro m
    exact dgComp_assoc k a b (x m) h (show q + (i - m.1) = j - m.1 by omega)
      (show p + q + (i - m.1) = t - m.1 by omega)

private def onSlot (i : ℤ) (m : U.Label) : U.Slot i m →ₗ[k] U.V i :=
  (U.act (show m.1 + (i - m.1) = i by omega)).flip m.2

private def evaluateSum (i : ℤ) : (⨁ m, U.Slot i m) →ₗ[k] U.V i :=
  open Classical in DirectSum.toModule k _ _ (U.onSlot i)

private lemma evaluateSum_comm (h : i + p = j) (a : DGHom k p (vertex S) (vertex S))
    (x : ⨁ m, U.Slot i m) :
    U.evaluateSum j (U.operate h a x) = U.act h a (U.evaluateSum i x) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | of m b =>
    change U.evaluateSum j (DirectSum.lmap (U.multiply h a) (DirectSum.lof k _ _ m b)) =
      U.act h a (U.evaluateSum i (DirectSum.lof k _ _ m b))
    rw [DirectSum.lmap_lof, evaluateSum, evaluateSum, DirectSum.toModule_lof,
      DirectSum.toModule_lof]
    exact U.mul a b (show p + (i - m.1) = j - m.1 by omega)
      (show m.1 + (i - m.1) = i by omega) (show m.1 + (j - m.1) = j by omega) m.2

/-- Inclusion of a single shifted coefficient in the graded free cover. -/
@[no_expose] def includeSlot (i : ℤ) (m : U.Label) : U.Slot i m →ₗ[k] U.free.V i := by
  classical
  exact DirectSum.lof k _ (U.Slot i) m

/-- For a graded action over a DG algebra over a commutative ring, two linear maps from a
fixed degree of the free cover to the same module agree on every element if they agree
on every coefficient included at every label. -/
private lemma slot_ext {N : Type u} [instAdd : AddCommMonoid N] [instModule : Module k N]
    (f g : U.free.V i →ₗ[k] N) (x : U.free.V i)
    (h : ∀ m a, f (U.includeSlot i m a) = g (U.includeSlot i m a)) : f x = g x := by
  classical
  exact LinearMap.congr_fun (DirectSum.linearMap_ext k (M := U.Slot i)
    (ψ := f) (ψ' := g) fun m => LinearMap.ext (h m)) x

/-- The action map from the graded free cover of `U` to `U`. -/
@[no_expose] def cover : Hom U.free U where
  f := U.evaluateSum
  comm h a x := U.evaluateSum_comm h a x

/-- On each shifted summand the cover applies its coefficient to the label's element. -/
theorem cover_slot (i : ℤ) (m : U.Label) (a : U.Slot i m) :
    U.cover.f i (U.includeSlot i m a) =
      U.act (show m.1 + (i - m.1) = i by omega) a m.2 := by
  classical
  exact DirectSum.toModule_lof k (φ := U.onSlot i) m a

/-- The graded cover is surjective in every degree. -/
theorem cover_surjective (i : ℤ) : Function.Surjective (U.cover.f i) := by
  intro x
  let m : U.Label := ⟨i, x⟩
  refine ⟨U.includeSlot i m (castDeg k (show 0 = i - i by omega) (dgId k (vertex S))), ?_⟩
  rw [cover_slot]
  have h (p : ℤ) (hp : 0 = p) : U.act (show i + p = i by omega)
      (castDeg k hp (dgId k (vertex S))) x = x := by
    subst p
    rw [castDeg_self]
    exact U.unit x
  exact h _ _

/-- For a graded action over a DG algebra and `i + p = j`, acting by a degree-`p` element
on a shifted summand in degree `i` multiplies its coefficient on the left and keeps its
label in degree `j`. -/
theorem act_slot (h : i + p = j) (a : DGHom k p (vertex S) (vertex S)) (m : U.Label)
    (b : U.Slot i m) :
    U.free.act h a (U.includeSlot i m b) =
      U.includeSlot j m (dgComp k a b (show p + (i - m.1) = j - m.1 by omega)) := by
  classical
  exact DirectSum.lmap_lof (U.multiply h a) m b

/-- For a cofibrant native module over a DG algebra `S` over a commutative ring, there exists a
section of the free cover of its underlying graded action. The section respects degrees and the
action, with no condition on the differential. -/
theorem split_cover (M : DGDerivedModules k (algebraCategory S)) :
    ∃ s : Hom (graded M.obj) (graded M.obj).free,
      ∀ i x, (graded M.obj).cover.f i (s.f i x) = x :=
  exists_section M.property _ (graded M.obj).cover_surjective

end GradedAction

namespace Balanced

variable {X Y Z : Cochains k}

/-- Associativity of a right chain action, written on homogeneous inputs in terms of
composition in the one-object category of the coefficient algebra. -/
def RightAssociative (S : DGAlgebra k) (R : X ⊗ S.X ⟶ X) : Prop :=
  ∀ {p q r i j t : ℤ} (h : p + q = i) (e : q + r = j) (w : i + r = t)
    (x : X.X p) (a : DGHom k q (vertex S) (vertex S)) (b : DGHom k r (vertex S) (vertex S)),
    R.f t (tensorElement X S.X w (R.f i (tensorElement X S.X h x a)) b) =
      R.f t (tensorElement X S.X (show p + j = t by omega) x (dgComp k a b e))

variable {M : RightModule k (algebraCategory S)}
    (L : ActionModel (algebraCategory S) (vertex S) M)
    {R : X ⊗ S.X ⟶ X} {R' : Y ⊗ S.X ⟶ Y} {R'' : Z ⊗ S.X ⟶ Z}
    (s : (graded M).Hom (graded M).free)

private abbrev Copies (X : Cochains k) (U : GradedAction S) (t : ℤ) :=
  ⨁ m : U.Label, X.X (t - m.1)

private def put (U : GradedAction S) (X : Cochains k) (t : ℤ) (m : U.Label) :
    X.X (t - m.1) →ₗ[k] Copies X U t := by
  classical
  exact DirectSum.lof k U.Label (fun m => X.X (t - m.1)) m

private def collect (R : X ⊗ S.X ⟶ X) (U : GradedAction S) (h : p + q = t) :
    X.X p →ₗ[k] U.free.V q →ₗ[k] Copies X U t := by
  classical
  exact (DirectSum.toModule k U.Label (X.X p →ₗ[k] Copies X U t) (M := U.Slot q)
    (fun m => ((tensorBilin X S.X (show p + (q - m.1) = t - m.1 by omega)).flip.compr₂
      ((put U X t m).comp (R.f _).hom)))).flip

private lemma collect_slot (U : GradedAction S) (h : p + q = t) (x : X.X p)
    (m : U.Label) (a : U.Slot q m) :
    collect R U h x (U.includeSlot q m a) =
      put U X t m (R.f _ (tensorElement X S.X (show p + (q - m.1) = t - m.1 by omega) x a)) := by
  classical
  rw [collect, GradedAction.includeSlot, LinearMap.flip_apply]
  erw [DirectSum.toModule_lof]
  rfl

private lemma collect_balance (hR : RightAssociative S R) (U : GradedAction S)
    (h : p + q = i) (e : q + r = j) (w : i + r = t) (x : X.X p)
    (a : DGHom k q (vertex S) (vertex S)) (y : U.free.V r) :
    collect R U w (R.f i (tensorElement X S.X h x a)) y =
      collect R U (show p + j = t by omega) x (U.free.act (show r + q = j by omega) a y) := by
  refine U.slot_ext _ ((collect R U (show p + j = t by omega) x).comp
    (U.free.act (show r + q = j by omega) a)) y fun m b => ?_
  rw [LinearMap.comp_apply, GradedAction.act_slot, collect_slot, collect_slot]
  exact congrArg (put U X t m) (hR h (show q + (r - m.1) = j - m.1 by omega)
    (show i + (r - m.1) = t - m.1 by omega) x a b)

private lemma embed_balanced (hR : RightAssociative S R) (t : ℤ) :
    IsBalanced R L.map t (P := ModuleCat.of k (Copies X (graded M) t))
      (fun _ q h => (collect R (graded M) h).compl₂ (s.f q)) := by
  intro p q r i j h e w x a y
  refine (collect_balance hR (graded M) h e w x a (s.f r y)).trans ?_
  rw [← s.comm]
  exact congrArg (fun z => collect R (graded M) (show p + j = t by omega) x (s.f j z))
    (L.normalized q r j e a y).symm

private def embed (hR : RightAssociative S R) (t : ℤ) :
    (obj R L.map).X t ⟶ ModuleCat.of k (Copies X (graded M) t) :=
  desc R L.map (fun _ q h => (collect R (graded M) h).compl₂ (s.f q))
    (embed_balanced L s hR t)

private def project (R : X ⊗ S.X ⟶ X) (t : ℤ) :
    ModuleCat.of k (Copies X (graded M) t) ⟶ (obj R L.map).X t := by
  classical
  exact ModuleCat.ofHom <| DirectSum.toModule k (graded M).Label _
    (M := fun m => X.X (t - m.1))
    (fun m => (pair R L.map (show t - m.1 + m.1 = t by omega)).flip m.2)

private lemma project_collect (h : p + q = t) (x : X.X p) (y : (graded M).free.V q) :
    project L R t (collect R (graded M) h x y) =
      pair R L.map h x ((graded M).cover.f q y) := by
  refine (graded M).slot_ext ((project L R t).hom.comp (collect R (graded M) h x))
    ((pair R L.map h x).comp ((graded M).cover.f q)) y fun m a => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, collect_slot, project, put,
    ModuleCat.hom_ofHom, DirectSum.toModule_lof, LinearMap.flip_apply,
    pair_balance R L.map _ (sub_add_cancel q m.1)]
  erw [GradedAction.cover_slot]
  exact congrArg (pair R L.map h x) (L.normalized _ _ q (sub_add_cancel q m.1) a m.2)

private lemma retract (hR : RightAssociative S R)
    (hs : ∀ i x, (graded M).cover.f i (s.f i x) = x)
    (x : (obj R L.map).X t) : project L R t (embed L s hR t x) = x := by
  have he : embed L s hR t ≫ project L R t = 𝟙 _ := by
    apply hom_ext R L.map
    intro p q h x y
    rw [ModuleCat.comp_apply, embed, desc_pair _ _ _ (embed_balanced L s hR t),
      LinearMap.compl₂_apply, project_collect]
    exact congrArg (pair R L.map h x) (hs q y)
  exact ConcreteCategory.congr_hom he x

private def onCopies (U : GradedAction S) (f : X ⟶ Y) (t : ℤ) :
    Copies X U t →ₗ[k] Copies Y U t :=
  DirectSum.lmap (fun m : U.Label => (f.f (t - m.1)).hom)

private lemma project_natural (f : X ⟶ Y) (hf : RightLinear R R' f) (x : Copies X (graded M) t) :
    (mapLeft (S := S.X) L.map f hf).f t (project L R t x) =
      project L R' t (onCopies (graded M) f t x) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | of m x =>
    rw [← DirectSum.lof_eq_of k, onCopies, DirectSum.lmap_lof, project, project,
      ModuleCat.ofHom_apply, ModuleCat.ofHom_apply]
    simp only [DirectSum.toModule_lof, LinearMap.flip_apply, mapLeft_pair]

private lemma collect_natural (U : GradedAction S) (f : X ⟶ Y) (hf : RightLinear R R' f)
    (h : p + q = t) (x : X.X p) (y : U.free.V q) :
    collect R' U h (f.f p x) y = onCopies U f t (collect R U h x y) := by
  refine U.slot_ext _ ((onCopies U f t).comp (collect R U h x)) y fun m a => ?_
  simp only [LinearMap.comp_apply, collect_slot, onCopies, put, DirectSum.lmap_lof]
  rw [hf]

private lemma embed_natural (hR : RightAssociative S R) (hR' : RightAssociative S R')
    (f : X ⟶ Y) (hf : RightLinear R R' f) (x : (obj R L.map).X t) :
    embed L s hR' t ((mapLeft (S := S.X) L.map f hf).f t x) =
      onCopies (graded M) f t (embed L s hR t x) := by
  have he : (mapLeft (S := S.X) L.map f hf).f t ≫ embed L s hR' t =
      embed L s hR t ≫ ModuleCat.ofHom (onCopies (graded M) f t) := by
    apply hom_ext R L.map
    intro p q h x y
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, mapLeft_pair, embed, embed,
      desc_pair _ _ _ (embed_balanced L s hR' t), desc_pair _ _ _ (embed_balanced L s hR t)]
    exact collect_natural _ f hf h x _
  exact ConcreteCategory.congr_hom he x

private lemma onCopies_exact (U : GradedAction S) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hex : ∀ i, Function.Exact (f.f i).hom (g.f i).hom) (t : ℤ) :
    Function.Exact (onCopies U f t) (onCopies U g t) := by
  rw [LinearMap.exact_iff, onCopies, onCopies, DirectSum.ker_lmap, DirectSum.range_lmap]
  simp only [← LinearMap.exact_iff.mp (hex _)]

/-- For a cofibrant native module with its given action, the balanced tensor
in the first variable preserves degreewise injectivity of equivariant cochain
maps between associative right actions. -/
theorem mapLeft_injective (hM : IsCofibrantModule M)
    (hR : RightAssociative S R) (hR' : RightAssociative S R')
    (f : X ⟶ Y) (hf : RightLinear R R' f) (hi : ∀ i, Function.Injective (f.f i)) (t : ℤ) :
    Function.Injective ((mapLeft (S := S.X) L.map f hf).f t) := by
  obtain ⟨s, hs⟩ := GradedAction.split_cover (S := S) ⟨M, hM⟩
  intro x y he
  have inj : Function.Injective (onCopies (graded M) f t) :=
    (DirectSum.lmap_injective _).mpr fun _ => hi _
  have e := congrArg (embed L s hR' t) he
  rw [embed_natural L s hR hR', embed_natural L s hR hR'] at e
  exact (retract L s hR hs x).symm.trans ((congrArg (project L R t) (inj e)).trans
    (retract L s hR hs y))

/-- For a cofibrant native module with its given action, the balanced tensor
in the first variable preserves degreewise surjectivity of an equivariant
cochain map whose target has associative right action. -/
theorem mapLeft_surjective (hM : IsCofibrantModule M) (hR' : RightAssociative S R')
    (f : X ⟶ Y) (hf : RightLinear R R' f) (hu : ∀ i, Function.Surjective (f.f i)) (t : ℤ) :
    Function.Surjective ((mapLeft (S := S.X) L.map f hf).f t) := by
  obtain ⟨s, hs⟩ := GradedAction.split_cover (S := S) ⟨M, hM⟩
  intro y
  have surj : Function.Surjective (onCopies (graded M) f t) :=
    (DirectSum.lmap_surjective _).mpr fun _ => hu _
  obtain ⟨x, hx⟩ := surj (embed L s hR' t y)
  refine ⟨project L R t x, ?_⟩
  rw [project_natural, hx]
  exact retract L s hR' hs y

/-- For a cofibrant native module with its given action, the balanced tensor
in the first variable preserves degreewise exactness of a pair of equivariant
cochain maps between associative right actions. -/
theorem mapLeft_exact (hM : IsCofibrantModule M)
    (hR : RightAssociative S R) (hR' : RightAssociative S R') (hR'' : RightAssociative S R'')
    (f : X ⟶ Y) (hf : RightLinear R R' f) (g : Y ⟶ Z) (hg : RightLinear R' R'' g)
    (hex : ∀ i, Function.Exact (f.f i).hom (g.f i).hom) (t : ℤ) :
    Function.Exact ((mapLeft (S := S.X) L.map f hf).f t).hom
      ((mapLeft (S := S.X) L.map g hg).f t).hom := by
  obtain ⟨s, hs⟩ := GradedAction.split_cover (S := S) ⟨M, hM⟩
  intro y
  change (mapLeft (S := S.X) L.map g hg).f t y = 0 ↔
    ∃ x, (mapLeft (S := S.X) L.map f hf).f t x = y
  constructor
  · intro hy
    have he := embed_natural L s hR' hR'' g hg y
    rw [hy, map_zero] at he
    obtain ⟨x, hx⟩ := (onCopies_exact (graded M) f g hex t _).mp he.symm
    refine ⟨project L R t x, ?_⟩
    rw [project_natural, hx]
    exact retract L s hR' hs y
  · rintro ⟨x, rfl⟩
    have hz := (onCopies_exact (graded M) f g hex t _).mpr ⟨embed L s hR t x, rfl⟩
    rw [← embed_natural L s hR hR' f hf x, ← embed_natural L s hR' hR'' g hg] at hz
    refine (retract L s hR'' hs _).symm.trans ?_
    rw [hz, map_zero]

end Balanced

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
