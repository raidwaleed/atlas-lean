/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProjSpace.Basic
public import MathlibExt.AlgebraicGeometry.ProjectiveSpectrum.BasicOpenAway

/-!
# Tests for the nonvanishing locus of a homogeneous fraction on `Proj`

On projective space the coordinate ratio `X j / X i` is invertible exactly where neither coordinate
vanishes. The fraction of a homogeneous element by itself is invertible on its whole chart, also in
degree zero, and the fraction `0 / f` nowhere.
-/

@[expose] public section

open CategoryTheory HomogeneousLocalization AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra in
-- The coordinate ratio `X j / X i` on projective space.
example (R : Type u) [CommRing R] (n : ℕ) (i j : Fin (n + 1)) :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).basicOpen
      ((Proj.awayToSection _ (MvPolynomial.X i)).hom (ProjSpace.ratio R n i j)) =
        Proj.basicOpen _ (MvPolynomial.X i) ⊓ Proj.basicOpen _ (MvPolynomial.X j) :=
  Proj.basicOpen_awayToSection_mk _ (ProjSpace.X_mem_one R n i) 1 _

section Graded

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜] {f : A}

-- The fraction `f / f` is invertible on the whole of `D₊(f)`, whatever the degree of `f`.
example {d : ℕ} (hf : f ∈ 𝒜 d) : (Proj 𝒜).basicOpen ((Proj.awayToSection 𝒜 f).hom
    (Away.mk 𝒜 hf 1 f (by rwa [one_smul]))) = Proj.basicOpen 𝒜 f := by
  rw [Proj.basicOpen_awayToSection_mk, inf_idem]

-- The fraction `0 / f` is invertible nowhere.
example {d : ℕ} (hf : f ∈ 𝒜 d) : (Proj 𝒜).basicOpen ((Proj.awayToSection 𝒜 f).hom
    (Away.mk 𝒜 hf 1 0 (zero_mem _))) = ⊥ := by
  rw [Proj.basicOpen_awayToSection_mk, Proj.basicOpen_zero, inf_bot_eq]

end Graded
