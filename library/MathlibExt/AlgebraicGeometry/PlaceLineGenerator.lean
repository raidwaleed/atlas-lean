/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GenericSectionMaps
public import MathlibExt.AlgebraicGeometry.Modules.IsFrameOn
public import MathlibExt.AlgebraicGeometry.ValuedLineFibres
import MathlibExt.AlgebraicGeometry.HermitianLinePullback

/-!
# Local frames under pullback and nonvanishing at valued points

For a line bundle on a scheme and a point of the scheme, there is an open neighborhood
with a section that frames the line there and whose pullback frames it on every open
mapping into the neighborhood under any scheme morphism.

On a scheme over a normed field, a frame of a module sheaf evaluates to a nonzero vector
at any valued point whose underlying scheme point lies in the domain of the frame.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (IsFrameOn)
open WantedExt.AlgebraicGeometry.HermitianModels
  (sectionOnOpen frame_of_iso sectionOnOpen_pullback_iso coord_frame)
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.GenericSectionMaps

namespace MathlibExt.AlgebraicGeometry

variable {X : Scheme.{0}}

/-- For a line bundle and a point of a scheme, there exist a neighborhood of the point
and a frame there whose pullback along every scheme morphism is a frame on every open
mapping into that neighborhood. -/
public lemma exists_frame_pullbacks (M : X.Modules) (hM : IsLineBundle M) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (s : Γ(M,U)), IsFrameOn s U ∧
      ∀ {Y : Scheme.{0}} (f : Y ⟶ X) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U),
        IsFrameOn (localPullbackSection f M U W h s) W := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hM x
  let s := (openSectionsIso (Over.mk X.toSpecΓ) M U).hom
    (homSection (Over.mk U.toScheme.toSpecΓ) e.inv)
  have hs : IsIso (sectionOnOpen M U s) := by
    unfold sectionOnOpen s
    rw [Iso.hom_inv_id_apply, show topSectionHom U.toScheme _ _ = e.inv from
      sectionHom_homSection (Over.mk U.toScheme.toSpecΓ) _ e.inv]
    infer_instance
  refine ⟨U, hx, s, frame_of_iso M U s hs, ?_⟩
  intro Y f W h
  exact frame_of_iso _ _ _ (sectionOnOpen_pullback_iso f M U W h s hs)

namespace ValuedLineFibres

/-- On a scheme over a normed field, a frame of a module sheaf on an open evaluates to
a nonzero vector at every valued point whose underlying point lies in that open. -/
public lemma evaluateSection_ne_zero_of_isFrameOn {K : Type} [NormedField K]
    {X : Over (Spec (.of K))} {L : X.left.Modules} {U : X.left.Opens}
    {s : Γ(L,U)} (hs : IsFrameOn s U) (p : Point K X) (hp : p.schemePoint ∈ U) :
    evaluateSection K X L s p hp ≠ 0 := by
  obtain ⟨e, he⟩ := coord_frame p hp s hs
  intro h
  rw [h, map_zero] at he
  exact zero_ne_one he

end ValuedLineFibres

end MathlibExt.AlgebraicGeometry
