/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.AmpleLine
import MathlibExt.AlgebraicGeometry.Modules.Internal.FrameLocus

/-!
# Tests for the two definitions of an ample invertible sheaf

The structure sheaf of an affine Noetherian scheme is ample, by the section `1 ⊗ 1` of its first
twist, so it satisfies Serre's criterion. On a Noetherian scheme proper over a field, a sheaf which
satisfies Serre's criterion has the vanishing of Serre's theorem B, here over a point. Serre's
theorem A on a scheme proper over a field is the case of such a Noetherian scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.AlgebraicGeometry.Scheme.Modules (isFrameOn_one tensorSections)

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

-- The structure sheaf of an affine Noetherian scheme satisfies Serre's criterion.
private theorem isAmpleLine_structureModule {X : Scheme.{u}} [IsAffine X] [IsNoetherian X] :
    ProjectiveLineSystems.IsAmpleLine ⟨structureModule X, isLineBundle_structureModule X⟩ :=
  (isAmple_iff_isAmpleLine ⟨structureModule X, isLineBundle_structureModule X⟩).1 fun x ↦
    ⟨1, tensorSections (1 : Γ(X, ⊤)) (1 : Γ(X, ⊤)), ⊤, one_pos, Opens.mem_top x,
      isAffineOpen_top X, (isFrameOn_one ⊤).tensorSections (isFrameOn_one ⊤),
      fun _ _ _ _ _ ↦ le_top⟩

-- Serre's theorem B over a point, from Serre's criterion.
example {l : Type u} [Field l] {F : (Spec (.of l)).Modules} (hF : IsCoh F) :
    ∀ᶠ t : ℕ in atTop, ∀ k : ℕ, 0 < k →
      Subsingleton (H (𝟙 (Spec (.of l))) (twists (structureModule _) F t) k) :=
  eventually_subsingleton_H_of_isAmpleLine (𝟙 (Spec (.of l))) isAmpleLine_structureModule hF

-- `eventually_generatedAt_of_isAmple`, Serre's theorem A on a scheme proper over a field.
example {l : Type u} [Field l] {X : Scheme.{u}} (q : X ⟶ Spec (.of l)) [IsProper q] {L : X.Modules}
    (hL : IsLineBundle L) (hA : IsAmple L) {F : X.Modules} (hF : IsCoh F) :
    ∀ᶠ t : ℕ in atTop, ∀ x, GeneratedAt (twists L F t) x :=
  have := isLocallyNoetherian_of_locallyOfFiniteType q
  have := compactSpace_of_quasiCompact q
  have : IsNoetherian X := {}
  eventually_forall_generatedAt_of_isAmple hL hA hF

end MathlibExt.AlgebraicGeometry.ModulesCohomology
