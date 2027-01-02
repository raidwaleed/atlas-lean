/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CompletedFibrePullback

/-! # Tests for the completed fibres of a pulled-back module sheaf -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ValuedLineFibres MetrizedLineOperationModels GenericSectionMaps
open WantedExt.AlgebraicGeometry.MetrizedLineOperations
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [NormedField K] {X Y : Over (Spec (.of K))} {L : X.left.Modules} {f : Y ⟶ X}

-- Follow scalars from both completed fields; neither need come from a regular section.
private theorem comparison_smul (F : PullbackFibre K X L f) (U : X.left.Opens) (s : Γ(L, U))
    (p : Point K Y) (hp : f.left p.schemePoint ∈ U) (a : CompletedResidue K Y p)
    (b : CompletedResidue K X (mapPoint K Y f p)) :
    letI := (F.embedding p).toAlgebra
    F.comparison p (a ⊗ₜ (b • evaluateSection K X L s (mapPoint K Y f p) hp)) =
      (a * F.embedding p b) • evaluateSection K Y ((Scheme.Modules.pullback f.left).obj L)
        (localPullbackSection f.left L U (f.left ⁻¹ᵁ U) le_rfl s) p hp := by
  let : Algebra (CompletedResidue K X (mapPoint K Y f p)) (CompletedResidue K Y p) :=
    (F.embedding p).toAlgebra
  have h : a ⊗ₜ[CompletedResidue K X (mapPoint K Y f p)]
      (b • evaluateSection K X L s (mapPoint K Y f p) hp) =
        (a * F.embedding p b) • ((1 : CompletedResidue K Y p) ⊗ₜ
          evaluateSection K X L s (mapPoint K Y f p) hp) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, Algebra.smul_def, mul_comm]
    rfl
  rw [h, map_smul]
  exact congrArg _ (F.section_normalized U s p hp)

-- A scalar from the residue field at the image point acts through the residue-field map of `f`.
example (U : X.left.Opens) (s : Γ(L, U)) (p : Point K Y) (hp : f.left p.schemePoint ∈ U)
    (a : X.left.residueField (f.left p.schemePoint)) :
    let F := linePullbackFibre K X L f
    letI := (F.embedding p).toAlgebra
    F.comparison p (1 ⊗ₜ (completionUnit K X (mapPoint K Y f p) a •
      evaluateSection K X L s (mapPoint K Y f p) hp)) =
        completionUnit K Y p (f.left.residueFieldMap p.schemePoint a) •
          evaluateSection K Y ((Scheme.Modules.pullback f.left).obj L)
            (localPullbackSection f.left L U (f.left ⁻¹ᵁ U) le_rfl s) p hp := by
  intro F
  refine (comparison_smul F U s p hp 1 _).trans ?_
  rw [one_mul, F.unit_normalized]

-- The normalizations determine the embedding by density, and then the comparison, since the
-- values of local sections generate the completed fibre. No rank assumption on `L` enters.
example (F : PullbackFibre K X L f) : F = linePullbackFibre K X L f := by
  have cont (G : PullbackFibre K X L f) (p : Point K Y) : Continuous (G.embedding p) :=
    ((AddMonoidHomClass.isometry_iff_norm (G.embedding p)).mpr (G.isometry p)).continuous
  have emb : F.embedding = (linePullbackFibre K X L f).embedding := funext fun p ↦
    DFunLike.coe_injective <| UniformSpace.Completion.ext (cont _ p) (cont _ p) fun a ↦
      (F.unit_normalized p a).trans ((linePullbackFibre K X L f).unit_normalized p a).symm
  generalize linePullbackFibre K X L f = G at emb
  have hF := comparison_smul F
  have hG := comparison_smul G
  obtain ⟨e, _, _, c, _⟩ := F
  obtain ⟨_, _, _, d, _⟩ := G
  obtain rfl : e = _ := emb
  congr 1
  funext p
  let : Algebra (CompletedResidue K X (mapPoint K Y f p)) (CompletedResidue K Y p) :=
    (e p).toAlgebra
  refine LinearEquiv.ext fun t ↦ ?_
  induction t with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a v =>
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | tmul b m =>
      obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq L.val.presheaf m
      have h : b ⊗ₜ[X.left.presheaf.stalk (mapPoint K Y f p).schemePoint]
          TopCat.Presheaf.germ L.val.presheaf U _ hU s =
            b • evaluateSection K X L s (mapPoint K Y f p) hU := by
        rw [evaluateSection, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h]
      exact (hF U s p hU a b).trans (hG U s p hU a b).symm
