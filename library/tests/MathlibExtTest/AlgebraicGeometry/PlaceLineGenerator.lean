/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PlaceLineGenerator

/-!
# Nonvanishing on the preimage of a trivializing open

Fix a line bundle and a point on a scheme. Suppose a morphism from a scheme over a
normed field maps the underlying point of a valued point to the given point. There is
an open neighborhood of the given point and a section there whose pullback to the
preimage evaluates to a nonzero vector at the valued point.
-/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries GenericSectionMaps ValuedLineFibres

example {X : Scheme.{0}} (M : X.Modules) (hM : IsLineBundle M) (x : X)
    {K : Type} [NormedField K] (Y : Over (Spec (.of K))) (f : Y.left ⟶ X) (p : Point K Y)
    (h : f p.schemePoint = x) :
    ∃ (U : X.Opens) (hp : p.schemePoint ∈ f ⁻¹ᵁ U) (s : Γ(M,U)),
      evaluateSection K Y _ (localPullbackSection f M U (f ⁻¹ᵁ U) le_rfl s) p hp ≠ 0 := by
  obtain ⟨U, hx, s, _, hs⟩ := exists_frame_pullbacks M hM x
  have hp : p.schemePoint ∈ f ⁻¹ᵁ U := show f p.schemePoint ∈ U from h.symm ▸ hx
  exact ⟨U, hp, s, evaluateSection_ne_zero_of_isFrameOn (hs f _ le_rfl) p hp⟩
