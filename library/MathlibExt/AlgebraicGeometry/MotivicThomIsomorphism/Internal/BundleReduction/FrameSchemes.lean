/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.FrameCalculus

/-!
# The total space of a framed bundle

Maps to affine space are determined by their coordinate functions (`affineEval`, `affine_ext`). For
a bundle on `X` of rank `d` with a frame, a map to its total space is the same as a map to `X` and a
map to `𝔸^d` (`frame_bijective`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes MotivicBundleModels GeneralMotivicBundleFrameMaps
open GeneralModuleTotalSpaces GenericSectionMaps

namespace Coordinates
variable {k : Type} [Field k] {P : SmoothProductSystem k} (A : StandardSchemes P)
  {X T : SmoothScheme k} {M : X.scheme.left.Modules} {d : ℕ}

/- Ring map corresponding to a scheme point in the fixed affine chart. -/
def affineEval (v : T ⟶ A.affine d) : CommRingCat.of (affineRing k d) ⟶ Γ(T.scheme.left, ⊤) :=
  (Scheme.ΓSpecIso _).inv ≫ (v.left ≫ (A.affineIso d).hom).appTop

theorem constants (v : T ⟶ A.affine d) (x : k) :
    affineEval A v (MvPolynomial.C x) = scalarMap T.scheme x := by
  let a := CommRingCat.ofHom (algebraMap k (affineRing k d))
  have he : (v.left ≫ (A.affineIso d).hom) ≫ Spec.map a = T.scheme.hom := by
    rw [Category.assoc, ← A.affine_base, Over.w]
  change (a ≫ (Scheme.ΓSpecIso _).inv ≫ (v.left ≫ (A.affineIso d).hom).appTop) x =
    ((Scheme.ΓSpecIso _).inv ≫ T.scheme.hom.appTop) x
  rw [← he, Scheme.Hom.comp_appTop _ (Spec.map a), Scheme.ΓSpecIso_inv_naturality_assoc]

theorem affine_ext (a b : T ⟶ A.affine d)
    (h : ∀ i, affineEval A a (MvPolynomial.X i) = affineEval A b (MvPolynomial.X i)) : a = b := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (A.affineIso d).hom).mp
  apply ext_to_Spec
  change affineEval A a = affineEval A b
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro x
    exact (constants A a x).trans (constants A b x).symm
  · exact h

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (G : BundleGeometry X M d)
  (φ : M ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin d))

theorem frame_eval (v : T ⟶ G.smoothTotal) (i : Fin d) :
    affineEval A (v ≫ frameMap A G φ (nativeFrameOver A G φ)) (MvPolynomial.X i) =
      v.left.appTop (frameCoordinate G φ i) := by
  let r := CommRingCat.ofHom (framePolynomial G φ)
  have he : (v ≫ frameMap A G φ (nativeFrameOver A G φ)).left ≫ (A.affineIso d).hom =
      v.left ≫ G.smoothTotal.scheme.left.toSpecΓ ≫ Spec.map r := by
    change (v.left ≫ frameSchemeMap A G φ) ≫ (A.affineIso d).hom = _
    simp [frameSchemeMap, r]
  unfold affineEval
  rw [he, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id_assoc]
  change v.left.appTop (framePolynomial G φ (MvPolynomial.X i)) = _
  rw [framePolynomial, MvPolynomial.eval₂Hom_X']

private theorem coordinate_pull (v : T ⟶ G.smoothTotal) (f : T.scheme.left ⟶ X.scheme.left)
    (h : (v.left ≫ G.totalIso.hom) ≫ G.total.projection = f) (i : Fin d) :
    evalCoord f (φ.hom ≫ freeCoordinate X.scheme.left d i)
      (pulledSection M G.total.projection G.total.universalSection f
        (v.left ≫ G.totalIso.hom) h) =
      affineEval A (v ≫ frameMap A G φ (nativeFrameOver A G φ)) (MvPolynomial.X i) := by
  rw [frame_eval, evalCoord_pulled, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  let p := φ.hom ≫ freeCoordinate X.scheme.left d i
  change _ = v.left.appTop (evalCoord G.projection.left p (smoothUniversal G))
  rw [smoothUniversal, evalCoord_pulled]

/- The frame coordinates on the actual total scheme represent pairs consisting of a
base point and an affine point. No frame property beyond the module isomorphism is assumed. -/
theorem frame_bijective (T : SmoothScheme k) : Function.Bijective
    (fun v : T ⟶ G.smoothTotal =>
      (v ≫ G.projection, v ≫ frameMap A G φ (nativeFrameOver A G φ))) := by
  let b := frameMap A G φ (nativeFrameOver A G φ)
  constructor
  · intro v w h
    have h₁ : v.left ≫ G.projection.left = w.left ≫ G.projection.left :=
      congrArg (fun a : T ⟶ X => a.left) (congrArg Prod.fst h)
    have h₂ : v ≫ b = w ≫ b := congrArg Prod.snd h
    let f := w.left ≫ G.projection.left
    have hv : (v.left ≫ G.totalIso.hom) ≫ G.total.projection = f :=
      (Category.assoc _ _ _).trans h₁
    have hw : (w.left ≫ G.totalIso.hom) ≫ G.total.projection = f := Category.assoc _ _ _
    have he : pulledSection M G.total.projection G.total.universalSection f
        (v.left ≫ G.totalIso.hom) hv = pulledSection M G.total.projection
          G.total.universalSection f (w.left ≫ G.totalIso.hom) hw := by
      apply (eval_bijective f φ).1
      funext i
      exact (coordinate_pull A G φ v f hv i).trans
        ((congrArg (fun a => affineEval A a (MvPolynomial.X i)) h₂).trans
          (coordinate_pull A G φ w f hw i).symm)
    apply Over.OverMorphism.ext
    apply (cancel_mono G.totalIso.hom).mp
    exact (G.total.lift_unique f _ _ hv he).trans (G.total.lift_unique f _ _ hw rfl).symm
  · rintro ⟨f, y⟩
    obtain ⟨s, hs⟩ := (eval_bijective f.left φ).2 (fun i => affineEval A y (MvPolynomial.X i))
    let g := G.total.lift f.left s
    have hg : g ≫ G.total.projection = f.left := G.total.lift_over _ _
    let v : T ⟶ G.smoothTotal := Over.homMk (g ≫ G.totalIso.inv) (by
      rw [G.base_eq, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hg, Over.w])
    have hv : v.left ≫ G.totalIso.hom = g := by
      change (g ≫ G.totalIso.inv) ≫ G.totalIso.hom = g
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hf : (v.left ≫ G.totalIso.hom) ≫ G.total.projection = f.left := by rw [hv, hg]
    refine ⟨v, Prod.ext ?_ ?_⟩
    · change v ≫ G.projection = f
      exact Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans hf)
    · apply affine_ext A
      intro i
      have hp : pulledSection M G.total.projection G.total.universalSection f.left
          (v.left ≫ G.totalIso.hom) hf = s := by
        revert hf
        rw [hv]
        intro _
        exact G.total.lift_section f.left s
      have hi := coordinate_pull A G φ v f.left hf i
      rw [hp] at hi
      exact hi.symm.trans (congrFun hs i)

end Coordinates

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
