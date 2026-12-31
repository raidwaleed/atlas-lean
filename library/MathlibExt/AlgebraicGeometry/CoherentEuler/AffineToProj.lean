/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.SerreAmple
public import MathlibExt.AlgebraicGeometry.ProjSpace.Basic
import MathlibExt.AlgebraicGeometry.Modules.Internal.FrameLocus
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.ProjectiveSpectrum.BasicOpenAway

/-!
# Ampleness from an affine morphism to projective space

Let `L` be a sheaf of modules on a scheme `X`, with global sections `σ 0, …, σ n`, and `p` a
morphism from `X` to the projective space `ℙⁿ` over a commutative ring. Suppose that `σ i` is a
frame of `L` over the inverse image of the standard chart `D₊(X i)`, and that `σ j` is there the
product of `σ i` with the inverse image of the coordinate ratio `X j / X i`. (So `L` plays the role
of the inverse image of `𝒪(1)`, and `σ i` that of the coordinate `X i`.)

* `isAmple_of_isAffineHom`: if `p` is affine, then `L` is ample.

Indeed the nonvanishing locus of `σ i` is the inverse image of the affine open subset `D₊(X i)`.

If `p` is a closed immersion, this says that a very ample invertible sheaf is ample. The version for
affine morphisms is formalized here.

## References

* [The Stacks project authors, *The Stacks Project* (Tag 01VN, Lemma 29.39.2)][stacks-project],
  where an invertible sheaf which is relatively very ample along a quasi-compact morphism is shown
  to be relatively ample. This covers the case of a closed immersion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.AlgebraicGeometry.Scheme.Modules (IsFrameOn tensorSections)

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

section Frames

variable {X : Scheme.{u}} {L : X.Modules} {ι : Type*} {V : ι → X.Opens} {σ : ι → Γ(L, ⊤)}
  {r : ∀ i, ι → Γ(X, V i)}

-- Let the `V i` cover `X`, and let `σ i` be a frame of `L` on `V i`. If `σ j = r i j σ i` on `V i`,
-- where `r i j` is invertible exactly on `V i ∩ V j`, then `V j` is the nonvanishing locus of
-- `σ j`, here as a section `σ j ⊗ 1` of the first twist `L ⊗ 𝒪`.
private theorem isNonvanishingLocus_of_ratios (hV : ∀ x, ∃ i, x ∈ V i)
    (hσ : ∀ i, IsFrameOn (σ i) (V i))
    (hr : ∀ i j, r i j • rs L (le_top : V i ≤ ⊤) (σ i) = rs L le_top (σ j))
    (hb : ∀ i j, X.basicOpen (r i j) = V i ⊓ V j) (j : ι) :
    IsNonvanishingLocus (N := twists L (structureModule X) 1)
      (tensorSections (σ j) (1 : Γ(X, ⊤))) (V j) := by
  refine isNonvanishingLocus_iff.2 (Opens.ext (Set.ext fun x ↦ ?_))
  obtain ⟨i, hi⟩ := hV x
  have hτ : rs (L ⊗ structureModule X) (le_top : V i ≤ ⊤)
      (tensorSections (σ j) (1 : Γ(X, ⊤))) = r i j •
        rs (L ⊗ structureModule X) le_top (tensorSections (σ i) (1 : Γ(X, ⊤))) := by
    refine (Scheme.Modules.map_homOfLE_tensorSections _ _ _).trans
      (Eq.trans ?_ (congrArg (r i j • ·) (Scheme.Modules.map_homOfLE_tensorSections _ _ _)).symm)
    exact (congrArg (tensorSections · _) (hr i j).symm).trans
      (Scheme.Modules.tensorSections_smul_left _ _ _)
  -- on `V i`, both open subsets are the locus where `r i j` is invertible
  have h := (isNonvanishingLocus_iff.2 rfl).basicOpen_eq
    (((hσ i).tensorSections (Scheme.Modules.isFrameOn_one _)).map (homOfLE le_top)) hτ
  have h := SetLike.ext_iff.1 ((hb i j).symm.trans h) x
  exact ⟨fun hx ↦ (h.1 ⟨hi, hx⟩).1, fun hx ↦ (h.2 ⟨hx, hi⟩).2⟩

end Frames

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Let `p` be an affine morphism from a scheme `X` to the projective space `ℙⁿ` over a commutative
ring, `L` a sheaf of modules on `X` and `σ 0, …, σ n` global sections of `L`. Suppose that, for all
`i` and `j`, the section `σ i` is a frame of `L` over the inverse image of the standard chart
`D₊(X i)`, and that `σ j` is there the product of `σ i` with the inverse image of the coordinate
ratio `X j / X i`. Then `L` is ample, in the sense of `IsAmple`.

Source: [The Stacks project authors, *The Stacks Project* (Tag 01VN,
Lemma 29.39.2)][stacks-project], for a relatively very ample invertible sheaf along a quasi-compact
morphism; formalized here for sections which define an affine morphism to a projective space over a
ring. -/
theorem isAmple_of_isAffineHom {R : Type u} [CommRing R] {X : Scheme.{u}} {L : X.Modules} {n : ℕ}
    (p : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsAffineHom p]
    (σ : Fin (n + 1) → Γ(L, ⊤))
    (hσ : ∀ i, IsFrameOn (σ i)
      (p ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)))
    (hr : ∀ i j, p.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X i)) (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
          (MvPolynomial.X i) (ProjSpace.ratio R n i j)) •
        L.presheaf.map (homOfLE (le_top : p ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) ≤ ⊤)).op (σ i) =
      L.presheaf.map (homOfLE (le_top : p ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) ≤ ⊤)).op (σ j)) :
    IsAmple L := by
  have hV (x : X) : ∃ i, x ∈ p ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) := by
    have h : p x ∈ ⨆ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X i) := by
      rw [Proj.iSup_basicOpen_eq_top _ _ (ProjSpace.irrelevant_le_span_X R n)]
      trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 h
    exact ⟨i, hi⟩
  intro x
  obtain ⟨i, hi⟩ := hV x
  refine ⟨1, _, _, one_pos, hi, (Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R n i)
    one_pos).preimage p, isNonvanishingLocus_of_ratios hV hσ hr (fun i j ↦ ?_) i⟩
  exact (p.preimage_basicOpen _).symm.trans
    (congrArg (p ⁻¹ᵁ ·) (Proj.basicOpen_awayToSection_mk _ (ProjSpace.X_mem_one R n i) 1 _))

end MathlibExt.AlgebraicGeometry.ModulesCohomology
