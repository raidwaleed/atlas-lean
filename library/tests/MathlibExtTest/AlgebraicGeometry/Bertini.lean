/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Bertini
import MathlibExt.AlgebraicGeometry.Modules.ZeroSchemeSupport
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Tests for Bertini's theorem in characteristic zero

Without base points, some section has a smooth zero scheme. This applies to a finite-dimensional
space of functions which contains the constant `1`. On a smooth complex variety, some section in a
linear system without fixed components has a zero scheme which is smooth outside of the base locus.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.SchemeModuleLinear

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] modulesLinear

-- Some section in a linear system without fixed components on a smooth complex variety.
example {X : Over (Spec (.of ℂ))} [IsVariety ℂ X.left] [Smooth X.hom] {L : X.left.Modules}
    (hL : IsLineBundle L) (W : Submodule ℂ (𝟙_ X.left.Modules ⟶ L)) [FiniteDimensional ℂ W]
    (hW : ∀ z : X.left, Order.coheight z = 1 →
      ¬ ∀ s ∈ W, s ≠ 0 → z ∈ (zeroSchemeIdeal s).support) :
    ∃ s ∈ W, ∀ z : zeroScheme s,
      (∃ t ∈ W, (zeroSchemeIdeal s).subschemeι z ∉ (zeroSchemeIdeal t).support) →
        ∃ V : (zeroScheme s).Opens, z ∈ V ∧
          Smooth (V.ι ≫ (zeroSchemeIdeal s).subschemeι ≫ X.hom) := by
  obtain ⟨U, ⟨s, hs⟩, -, hU⟩ :=
    exists_forall_smooth_zeroScheme_of_notMem_baseLocus_complex hL W hW
  exact ⟨s.1, s.2, fun z ⟨t, ht, hz⟩ ↦ hU s hs z fun h ↦ hz (h t ht)⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (.of k))} [Smooth X.hom]
  [QuasiCompact X.hom]

private theorem exists_smooth_zeroScheme {L : X.left.Modules} (hL : IsLineBundle L)
    (W : Submodule k (𝟙_ X.left.Modules ⟶ L)) [FiniteDimensional k W]
    (hW : ∀ z : X.left, ∃ t ∈ W, z ∉ (zeroSchemeIdeal t).support) :
    ∃ s ∈ W, Smooth ((zeroSchemeIdeal s).subschemeι ≫ X.hom) := by
  obtain ⟨P, ⟨s, hs⟩, hP⟩ := exists_forall_smooth_zeroScheme hL W (Module.finBasis k W) hW
  exact ⟨s.1, s.2, (hP s hs).1⟩

-- A space of functions which contains the constant `1`, here the identity of the structure sheaf.
example (W : Submodule k (𝟙_ X.left.Modules ⟶ 𝟙_ X.left.Modules)) [FiniteDimensional k W]
    (hW : 𝟙 _ ∈ W) : ∃ s ∈ W, Smooth ((zeroSchemeIdeal s).subschemeι ≫ X.hom) := by
  have hL : IsLineBundle (𝟙_ X.left.Modules) := isLineBundle_structureModule X.left
  refine exists_smooth_zeroScheme hL W fun z ↦ ⟨𝟙 _, hW, fun h ↦ ?_⟩
  have h₁ : z ∈ (isoLocus (𝟙 (𝟙_ X.left.Modules)) : Set X.left)ᶜ :=
    (support_zeroSchemeIdeal hL (𝟙 _)).le h
  have h₂ : (⊤ : X.left.Opens) ≤ isoLocus (𝟙 (𝟙_ X.left.Modules)) :=
    le_isoLocus_iff.2 fun V _ ↦ (Function.bijective_id : Function.Bijective
      (id : Γ(𝟙_ X.left.Modules, V) → Γ(𝟙_ X.left.Modules, V)))
  exact h₁ (h₂ (Set.mem_univ z))

end AlgebraicGeometry.Scheme.Modules
