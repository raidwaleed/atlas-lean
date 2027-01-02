/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SumSectionsComparison
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

/-!
# Direct sums on a quasi-compact test

Compare a sum of module presheaves with the sum of the corresponding sheaves. Its sections
locally represent all sections of the latter by the unit of sheafification. On a test admitting
finite refinements this gives finite support, and hence preservation of coproducts by evaluation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SumSections

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v w

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {I : Type u} (V : I → SheafOfModules.{u} R) {M : SheafOfModules.{u} R}
    (ι : ∀ i, V i ⟶ M) (h : IsColimit (Cofan.mk M ι))

private abbrev parts (i : I) := (V i).val

private def sumTo : (∐ parts V) ⟶ M.val := Sigma.desc fun i => (ι i).val

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
private theorem part_sumTo (i : I) : Sigma.ι (parts V) i ≫ sumTo V ι = (ι i).val :=
    Sigma.ι_comp_desc _ _

include h in
private theorem sumTo_local :
    Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R.obj).map
    (sumTo V ι)) := by
  let A := PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj)
  let S := ∐ parts V
  let N := (PresheafOfModules.sheafification.{u} (R := R) (𝟙 R.obj)).obj S
  let t : S ⟶ N.val := A.unit.app S
  let a : N ⟶ M := (A.homEquiv S M).symm (sumTo V ι)
  have ea : t ≫ a.val = sumTo V ι := (A.homEquiv S M).apply_symm_apply _
  let j (i : I) : V i ⟶ N := ⟨Sigma.ι (parts V) i ≫ t⟩
  let b := Cofan.IsColimit.desc h j
  have eb : b ≫ a = 𝟙 M := by
    refine Cofan.IsColimit.hom_ext h _ _ fun i => ?_
    change ι i ≫ b ≫ a = ι i ≫ 𝟙 M
    rw [← Category.assoc, show ι i ≫ b = j i from Cofan.IsColimit.fac h j i, Category.comp_id]
    apply SheafOfModules.hom_ext
    change (Sigma.ι (parts V) i ≫ t) ≫ a.val = _
    rw [Category.assoc, ea, part_sumTo]
  let F := PresheafOfModules.toPresheaf R.obj
  have ht : Presheaf.IsLocallySurjective J (F.map t) := by
    change Presheaf.IsLocallySurjective J (toSheafify J S.presheaf)
    infer_instance
  constructor
  intro W y
  apply J.superset_covering _ (Presheaf.imageSieve_mem J (F.map t) (U := op W)
    ((b.val.app _).hom y))
  rintro Z f ⟨x, hx⟩
  refine ⟨x, ?_⟩
  change ((sumTo V ι).app (op Z)).hom x = (M.val.map f.op).hom y
  rw [← ea]
  change (a.val.app (op Z)).hom ((t.app (op Z)).hom x) = _
  change (t.app (op Z)).hom x = (N.val.map f.op).hom ((b.val.app (op W)).hom y) at hx
  rw [hx, PresheafOfModules.naturality_apply a.val f.op]
  exact congrArg (fun g : M ⟶ M => (M.val.map f.op).hom ((g.val.app (op W)).hom y)) eb

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
private theorem part_support (W : Cᵒᵖ) (x : (∐ parts V).obj W) :
    ∃ s : Finset I, ∀ a : M ⟶ M, (∀ i ∈ s, ι i ≫ a = 0) →
      (a.val.app W).hom (((sumTo V ι).app W).hom x) = 0 := by
  let F := PresheafOfModules.evaluation.{u} R.obj W ⋙ forget₂ _ AddCommGrpCat.{u}
  obtain ⟨s, hs⟩ := supported (fun i => F.map (Sigma.ι (parts V) i)) (F.obj M.val)
    (isColimitOfHasCoproductOfPreservesColimit F (parts V)) x
  refine ⟨s, fun a ha => hs (F.map (sumTo V ι ≫ a.val)) ?_⟩
  intro i hi
  rw [← F.map_comp, ← Category.assoc, part_sumTo]
  change F.map (ι i ≫ a).val = 0
  rw [ha i hi]
  rfl

/- Every covering of `W` contains a finite family that generates a covering. -/
def FiniteRefinements (J : GrothendieckTopology C) (W : C) : Prop := ∀ S ∈ J W,
  ∃ (A : Type u) (_ : Fintype A) (Z : A → C) (f : ∀ i, Z i ⟶ W),
    (∀ i, S (f i)) ∧ Sieve.ofArrows Z f ∈ J W

include h in
/- Each section over `W` is killed by all `a` that kill a certain finite set of the `ι i`. -/
theorem finite_on {W : C} (hc : FiniteRefinements.{u} J W) (y : M.val.obj (op W)) :
    ∃ s : Finset I, ∀ a : M ⟶ M, (∀ i ∈ s, ι i ≫ a = 0) → (a.val.app (op W)).hom y = 0 := by
  classical
  have := sumTo_local V ι h
  have hs := Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R.obj).map (sumTo V ι))
    (U := op W) y
  obtain ⟨A, ha, Z, f, hx, he⟩ := hc _ hs
  have hh (i : A) : ∃ x : (∐ parts V).obj (op (Z i)),
      ((sumTo V ι).app (op (Z i))).hom x = (M.val.map (f i).op).hom y := hx i
  choose x h using hh
  choose s ht using fun i => part_support V ι _ (x i)
  refine ⟨Finset.univ.biUnion s, fun a ha => ?_⟩
  have hz (i : A) : (M.val.map (f i).op).hom ((a.val.app (op W)).hom y) = 0 := by
    rw [← PresheafOfModules.naturality_apply a.val, ← h]
    exact ht i a fun j hj => ha j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)
  have e : Presieve.IsSheaf J (M.val.presheaf ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (((sheafCompose J (forget AddCommGrpCat.{u})).obj
      ((SheafOfModules.toSheaf _).obj M)).property)
  apply (e _ he).isSeparatedFor.ext (t₁ := (a.val.app (op W)).hom y) (t₂ := (0 : M.val.obj (op W)))
  intro T g hg
  obtain ⟨_, k, _, ⟨i⟩, rfl⟩ := hg
  change (M.val.map (k ≫ f i).op).hom _ = (M.val.map (k ≫ f i).op).hom 0
  rw [op_comp, PresheafOfModules.map_comp_apply, hz, map_zero, map_zero]

/- Evaluation at a test with finite refinements preserves coproducts. -/
theorem eval_sums (R : Sheaf J RingCat.{u}) {W : C} (hc : FiniteRefinements.{u} J W) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (SheafOfModules.evaluation.{u} R (op W)) := by
  have h : HasColimitsOfSize.{u, u} (SheafOfModules.{u} R) := by infer_instance
  let : HasColimitsOfShape (Discrete I) (SheafOfModules.{u} R) := h.has_colimits_of_shape _
  let F := SheafOfModules.evaluation.{u} R (op W)
  have ha : F.Additive := ⟨by intros; rfl⟩
  have (V : I → SheafOfModules.{u} R) : PreservesColimit (Discrete.functor V) F :=
    preserves F V (finite_on V (Sigma.ι V) (coproductIsCoproduct V) hc)
  exact preservesColimitsOfShape_of_discrete F

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SumSections
