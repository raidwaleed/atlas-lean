/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticBundlePrestackModels

/-!
# The prestack of analytic torsors

The unit and composition isomorphisms for restriction of sheaves are equivariant:
their slice maps have identity left legs. This lifts the comparisons to torsors.
Faithfulness of the forgetful functor then reduces coherence to the sheaf identities.
-/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AnalyticGroupTorsorSites
open MathlibExt.AlgebraicGeometry.AnalyticBundlePrestackModels

noncomputable section

namespace WantedExt.AlgebraicGeometry.AnalyticBundlePrestack

variable (p : ℕ) [Fact p.Prime] (E : Type) [Field E]
  (G : Over (Spec (.of E))) [GrpObj G]
  (H : ∀ X : ESpace p E, GroupDescent p E G X)
  (P : PullbackPreservation p E G H)

private instance forgetFaithful (X : ESpace p E) : (forgetBundles p E G H X).Faithful := by
  unfold forgetBundles
  infer_instance

omit [Fact p.Prime] in
private lemma action_restrict {X U : ESpace p E} (M : Bundles p E G H X)
    {a b : U ⟶ X} (e : Over.mk a ⟶ Over.mk b) (he : e.left = 𝟙 U)
    (x : M.of.obj.sheaf.obj.obj (op (Over.mk b))) (g : (pointGroups p E G).obj (op U)) :
    M.of.obj.sheaf.obj.map e.op (M.of.obj.action.app (op (Over.mk b)) (x, g)) =
      M.of.obj.action.app (op (Over.mk a)) (M.of.obj.sheaf.obj.map e.op x, g) := by
  have hg : (pointGroups p E G).map e.left.op g = g := by
    rw [he]
    exact ConcreteCategory.congr_hom ((pointGroups p E G).map_id (op U)) g
  have h := congrArg (fun m => m (x, g)) (M.of.obj.action.naturality e.op).symm
  exact h.trans (congrArg (fun t => M.of.obj.action.app (op (Over.mk a))
    (M.of.obj.sheaf.obj.map e.op x, t)) hg)

private def bundleId (X : ESpace p E) : bundlePullback p E G H P (𝟙 X) ≅ 𝟭 _ := by
  let i := (ambientTopology p E).overMapPullbackId (Type 0) X
  refine NatIso.ofComponents (fun M => Core.isoMk (ObjectProperty.isoMk _ ?_)) ?_
  · let A := (forgetBundles p E G H X).obj M
    refine
      { hom := ⟨i.hom.app A, ?_⟩
        inv := ⟨i.inv.app A, ?_⟩
        hom_inv_id := Subtype.ext (i.hom_inv_id_app A)
        inv_hom_id := Subtype.ext (i.inv_hom_id_app A) }
    · intro T x g
      exact action_restrict p E G H M ((Over.mapId X).inv.app T.unop) rfl x g
    · intro T x g
      exact action_restrict p E G H M ((Over.mapId X).hom.app T.unop) rfl x g
  · intro M N f
    apply (forgetBundles p E G H X).map_injective
    exact i.hom.naturality ((forgetBundles p E G H X).map f)

private def bundleComp {X Y Z : ESpace p E} (f : X ⟶ Y) (g : Y ⟶ Z) :
    bundlePullback p E G H P g ⋙ bundlePullback p E G H P f ≅
      bundlePullback p E G H P (f ≫ g) := by
  let i := (ambientTopology p E).overMapPullbackComp (Type 0) f g
  refine NatIso.ofComponents (fun M => Core.isoMk (ObjectProperty.isoMk _ ?_)) ?_
  · let A := (forgetBundles p E G H Z).obj M
    refine
      { hom := ⟨i.hom.app A, ?_⟩
        inv := ⟨i.inv.app A, ?_⟩
        hom_inv_id := Subtype.ext (i.hom_inv_id_app A)
        inv_hom_id := Subtype.ext (i.inv_hom_id_app A) }
    · intro T x t
      exact action_restrict p E G H M ((Over.mapComp f g).hom.app T.unop) rfl x t
    · intro T x t
      exact action_restrict p E G H M ((Over.mapComp f g).inv.app T.unop) rfl x t
  · intro M N h
    apply (forgetBundles p E G H X).map_injective
    exact i.hom.naturality ((forgetBundles p E G H Z).map h)

private def diagram : Pseudofunctor (LocallyDiscrete (ESpace p E)ᵒᵖ) Cat.{1, 1} := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun X => bundleObject p E G H X.unop)
    (fun f => (bundlePullback p E G H P f.unop).toCatHom)
    (fun X => Cat.Hom.isoMk (bundleId p E G H P X.unop))
    (fun f g => Cat.Hom.isoMk (bundleComp p E G H P g.unop f.unop).symm) ?_ ?_ ?_
  · intro W X Y Z f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext M
    apply (forgetBundles p E G H Z.unop).map_injective
    erw [Cat.eqToHom_app, eqToHom_map]
    have e := (ambientTopology p E).overMapPullback_assoc (Type 0) h.unop g.unop f.unop
    rw [GrothendieckTopology.overMapPullbackCongr_eq_eqToIso, eqToIso.hom] at e
    exact (NatTrans.congr_app e ((forgetBundles p E G H W.unop).obj M)).trans (eqToHom_app _ _)
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext M
    apply (forgetBundles p E G H Y.unop).map_injective
    erw [Cat.eqToHom_app, eqToHom_map]
    have e := (ambientTopology p E).overMapPullback_comp_id (Type 0) f.unop
    rw [GrothendieckTopology.overMapPullbackCongr_eq_eqToIso, eqToIso.hom] at e
    exact (NatTrans.congr_app e ((forgetBundles p E G H X.unop).obj M)).trans (eqToHom_app _ _)
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext M
    apply (forgetBundles p E G H Y.unop).map_injective
    erw [Cat.eqToHom_app, eqToHom_map]
    have e := (ambientTopology p E).overMapPullback_id_comp (Type 0) f.unop
    rw [GrothendieckTopology.overMapPullbackCongr_eq_eqToIso, eqToIso.hom] at e
    exact (NatTrans.congr_app e ((forgetBundles p E G H X.unop).obj M)).trans (eqToHom_app _ _)

private def forgetDiagram : Pseudofunctor.StrongTrans (diagram p E G H P) (sheafDiagram p E) where
  app X := (forgetBundles p E G H X.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (underlyingPullback p E G H P f.as.unop)
  naturality_naturality η := by
    obtain rfl := obj_ext_of_isDiscrete η
    exact Cat.Hom₂.ext rfl
  naturality_id _ := Cat.Hom₂.ext rfl
  naturality_comp _ _ := Cat.Hom₂.ext rfl

/-- Bundle the fixed native torsors and pullbacks, with the specified forgetting coherence. -/
public def bundlePrestack (H : ∀ X : ESpace p E, GroupDescent p E G X)
    (P : PullbackPreservation p E G H) : BundlePrestack p E G H P where
  functor := diagram p E G H P
  object_normalized _ := rfl
  map_normalized _ := HEq.rfl
  forget := forgetDiagram p E G H P
  forget_normalized _ := HEq.rfl
  naturality_normalized _ := HEq.rfl

end WantedExt.AlgebraicGeometry.AnalyticBundlePrestack
