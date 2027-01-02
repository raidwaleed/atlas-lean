/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashSection

/-!
# Maps out of a smash product with a Thom space

The quotient map to a cofiber is surjective in each degree (`cofiber_onto`). So a map out of
`W ∧ Th(G)` is determined by its values on the simplices `w ∧ v`, where `v` is given by a map to the
total space of the bundle (`thom_ext`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.CartesianMonoidalCategory (isTerminalTensorUnit)
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels MotivicBundleModels GeneralMotivicBundleFrameMaps
open PointedMotivicModels PointedMotivicQuotients PointedMotivicQuotientMaps
open MotivicCohomologyProducts GeneralMotivicBundleThom

variable {k : Type} [Field k]

section
variable {R S T : PointedSpaces (k := k)}

theorem cofiber_onto (a : R ⟶ S) (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ) :
    Function.Surjective (((cofiberQuotient a).right.app U).app n) := by
  have ht : R.hom ≫ isTerminalTensorUnit.from R.right = 𝟙 _ :=
    isTerminalTensorUnit.hom_ext _ _
  have := epi_of_epi_fac ht
  have : Epi (cofiberQuotient a).right := pushout.inl_of_epi
  exact (ofHom_epi_iff_surjective _).mp (by exact inferInstanceAs
    (Epi (((cofiberQuotient a).right.app U).app n)))

/- Pairing with the basepoint of the second factor lands at the smash basepoint. -/
theorem smash_base (R S : PointedSpaces (k := k)) (n : SimplexCategoryᵒᵖ)
    (U : (SmoothScheme k)ᵒᵖ) (x : (R.right.obj U).obj n) :
    smashSection R S n U x ((S.hom.app U).app n
      (((isTerminalTensorUnit.from R.right).app U).app n x)) =
    ((smash R S).hom.app U).app n (((isTerminalTensorUnit.from R.right).app U).app n x) := by
  let t := isTerminalTensorUnit.from R.right
  let j := prod.lift (𝟙 R.right) (t ≫ S.hom)
  have eq : j ≫ smashQuotient R S = t ≫ (smash R S).hom := by
    have hj : pushout.inl R.hom S.hom ≫ wedgeToProduct R S = j := by
      simp [j, t, wedgeToProduct]
    rw [← hj, Category.assoc]
    unfold smashQuotient
    rw [pushout.condition, ← Category.assoc]
    exact congrArg (fun z => z ≫ (smash R S).hom) (show pushout.inl R.hom S.hom ≫
      isTerminalTensorUnit.from (wedge R S) = t from isTerminalTensorUnit.hom_ext _ _)
  have hx : productSimplex R S n U x ((S.hom.app U).app n (((t.app U).app n) x)) =
      ((j.app U).app n) x := by
    apply SSet.yonedaEquiv.symm.injective
    unfold productSimplex
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp x (j.app U)]
    let ev := (evaluation (SmoothScheme k)ᵒᵖ SSet.{1}).obj U
    change _ = SSet.yonedaEquiv.symm x ≫ ev.map j
    apply (cancel_mono (prodComparison ev R.right S.right)).mp
    rw [Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.comp_id]
    apply prod.hom_ext
    · erw [prod.lift_fst, Category.assoc, Category.assoc, prodComparison_fst,
        ← Functor.map_comp, prod.lift_fst, ev.map_id, Category.comp_id]
    · erw [prod.lift_snd, Category.assoc, Category.assoc, prodComparison_snd,
        ← Functor.map_comp, prod.lift_snd]
      exact (SSet.yonedaEquiv_symm_comp x ((t ≫ S.hom).app U)).symm
  unfold smashSection
  rw [hx]
  exact congrArg (fun f => (f.app U).app n x) eq

theorem at_base (a : S ⟶ T) (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ)
    (t : ((𝟙_ (Spaces (k := k))).obj U).obj n) :
    (a.right.app U).app n ((S.hom.app U).app n t) = (T.hom.app U).app n t :=
  congrArg (fun f => (f.app U).app n t) (Under.w a)
end

variable {X Y : SmoothScheme k} {M : X.scheme.left.Modules} {L : Y.scheme.left.Modules}
  {d e : ℕ} (G : BundleGeometry X M d) (G' : BundleGeometry Y L e)
  (j : X ⟶ Y) (m : M ⟶ (Scheme.Modules.pullback j.left).obj L)
  (c : ComplementMap G G' j m)

/- Equality on ordinary total-space sections detects maps out of a smashed Thom quotient. -/
theorem thom_ext {W Z : PointedSpaces (k := k)} {a b : smash W G.thom ⟶ Z}
    (h : ∀ (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ)
      (x : (W.right.obj U).obj n) (v : U.unop ⟶ G.smoothTotal),
      (a.right.app U).app n (smashSection W G.thom n U x (totalThomSection G n U v)) =
      (b.right.app U).app n (smashSection W G.thom n U x (totalThomSection G n U v))) : a = b := by
  apply smash_ext
  intro n U x y
  obtain ⟨z, rfl⟩ := cofiber_onto (representedMap G.complementInclusion) n U y
  change Option (ULift.{1} (U.unop ⟶ G.smoothTotal)) at z
  cases z with
  | some v => exact h n U x v.down
  | none =>
    let t := ((isTerminalTensorUnit.from W.right).app U).app n x
    have hz := at_base (cofiberQuotient (representedMap G.complementInclusion)) n U t
    change (((cofiberQuotient (representedMap G.complementInclusion)).right.app U).app n)
        none = (G.thom.hom.app U).app n t at hz
    rw [hz, smash_base, at_base, at_base]

theorem smoothMap_over : moduleSmoothMap G G' j m ≫ G'.projection = G.projection ≫ j := by
  apply Over.OverMorphism.ext
  change (G.totalIso.hom ≫ moduleTotalMap G G' j m ≫ G'.totalIso.inv) ≫
    G'.totalIso.hom ≫ G'.total.projection = (G.totalIso.hom ≫ G.total.projection) ≫ j.left
  simp only [Category.assoc, Iso.inv_hom_id_assoc, moduleTotalMap_over]

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
