/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The nonvanishing locus of a homogeneous fraction on `Proj`

Let `𝒜` be an `ℕ`-grading of a commutative ring and `f` a homogeneous element of degree `d`. On the
standard open subset `D₊(f)` of `Proj 𝒜`, a homogeneous element `a` of degree `n d` gives the
function `a / f ^ n`.

* `Proj.basicOpen_awayToSection_mk`: this function is invertible exactly on `D₊(f) ∩ D₊(a)`.

Mathlib has this fact for the map from the restricted space `D₊(f)` to `Spec A_(f)`, also in degree
zero (`ProjectiveSpectrum.Proj.toSpec_preimage_basicOpen`). The equality here is its form for
sections of the structure sheaf of `Proj 𝒜`, and is deduced from the pointwise version there. If `f`
and `g` have positive degrees `d` and `e`, `Proj.awayι_preimage_basicOpen` describes `D₊(g)` on the
affine chart `Spec A_(f)`, as the basic open subset of `g ^ d / f ^ e`.
-/

@[expose] public section

open CategoryTheory HomogeneousLocalization

universe u

namespace AlgebraicGeometry.Proj

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜]

/-- Let `𝒜` be an `ℕ`-grading of a commutative ring, `f` a homogeneous element of degree `d` and `a`
a homogeneous element of degree `n d`. The function `a / f ^ n` on the open subset `D₊(f)` of
`Proj 𝒜` is invertible exactly on `D₊(f) ∩ D₊(a)`.

This is the form of Mathlib's `ProjectiveSpectrum.Proj.toSpec_preimage_basicOpen` for sections of
the structure sheaf of `Proj 𝒜`. -/
theorem basicOpen_awayToSection_mk {f a : A} {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℕ)
    (ha : a ∈ 𝒜 (n • d)) :
    (Proj 𝒜).basicOpen ((awayToSection 𝒜 f).hom (Away.mk 𝒜 hf n a ha)) =
      basicOpen 𝒜 f ⊓ basicOpen 𝒜 a := by
  ext y
  suffices h : ∀ hy : y ∈ basicOpen 𝒜 f, y ∈ (Proj 𝒜).basicOpen
      ((awayToSection 𝒜 f).hom (Away.mk 𝒜 hf n a ha)) ↔ y ∈ basicOpen 𝒜 a from
    ⟨fun hy ↦ ⟨(Proj 𝒜).basicOpen_le _ hy, (h ((Proj 𝒜).basicOpen_le _ hy)).1 hy⟩,
      fun hy ↦ (h hy.1).2 hy.2⟩
  intro hy
  have hP : y.asHomogeneousIdeal.toIdeal.IsPrime := y.isPrime
  have hS : Submonoid.powers f ≤ y.asHomogeneousIdeal.toIdeal.primeCompl :=
    Submonoid.powers_le.mpr hy
  -- the germ at `y` of the function `a / f ^ n` is the element `a / f ^ n` of the local ring
  let w := HomogeneousLocalization.mapId 𝒜 hS (Away.mk 𝒜 hf n a ha)
  have h₀ : IsUnit ((stalkIso' 𝒜 y).toCommRingCatIso.inv.hom w) ↔ IsUnit w :=
    MulEquiv.isUnit_map (stalkIso' 𝒜 y).symm
  have h₁ : IsUnit ((Proj 𝒜).presheaf.germ (basicOpen 𝒜 f) y hy
      ((awayToSection 𝒜 f).hom (Away.mk 𝒜 hf n a ha))) ↔ IsUnit w := by
    rw [← ConcreteCategory.comp_apply]
    exact (Iff.of_eq (congrArg (fun φ ↦ IsUnit (φ.hom (Away.mk 𝒜 hf n a ha)))
      (ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 f y hy))).trans h₀
  rw [(Proj 𝒜).mem_basicOpen _ y hy, h₁]
  -- the prime ideal of the point below `y` on `Spec A_(f)` contains `a / f ^ n` if and only if that
  -- of `y` contains `a`
  let z : NumDenSameDeg 𝒜 (.powers f) :=
    ⟨n • d, ⟨a, ha⟩, ⟨f ^ n, SetLike.pow_mem_graded n hf⟩, ⟨n, rfl⟩⟩
  have hm := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 (f := f) ⟨y, hy⟩ z
  rw [ProjectiveSpectrum.Proj.toSpec_base_apply_eq_comap 𝒜 (f := f) ⟨y, hy⟩] at hm
  change ¬ IsUnit w ↔ a ∈ y.asHomogeneousIdeal at hm
  exact not_not.symm.trans hm.not

end AlgebraicGeometry.Proj
