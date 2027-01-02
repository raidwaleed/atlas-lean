/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Finite sets of points of `Proj` are in affine open subsets

Let `𝒜` be a graded ring, graded by the natural numbers.

* `Proj.exists_mem_forall_mem_basicOpen` (homogeneous prime avoidance): for finitely many points of
  `Proj 𝒜`, closed or not, there is a homogeneous element of positive degree which vanishes at none
  of them.
* `Proj.exists_isAffineOpen_of_finite`: every finite set of points of `Proj 𝒜` is contained in an
  affine open subset.
* `exists_isAffineOpen_of_finite_of_isAffineHom`: the same for every scheme with an affine morphism
  to `Proj 𝒜`, for example a closed subscheme of a projective space over a ring.

There is no condition on the ring. In particular, the first statement holds for projective spaces
over finite fields, where the degree of the homogeneous element cannot be one in general.

## Proof

The proof of the first statement is by induction on the number of points. Let `x` be one of the
points whose homogeneous prime ideal is minimal among those of the points. By induction, there is a
homogeneous element `f` of positive degree which vanishes at none of the other points. Suppose that
it vanishes at `x`. For each of the other points `y`, there is a homogeneous element which vanishes
at `y` and not at `x`. Let `b` be the product of these elements and of a homogeneous element of
positive degree which does not vanish at `x`. If `d` is the degree of `f` and `m` the degree of `b`,
then `f ^ m + b ^ d` is homogeneous of degree `m * d` and vanishes at none of the points. -/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

namespace Proj

variable {σ : Type*} {R : Type u} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : ℕ → σ)
  [GradedRing 𝒜]

/-- **Homogeneous prime avoidance.** Let `𝒜` be a graded ring, graded by the natural numbers, and
`T` a finite set of points of `Proj 𝒜`. There is a homogeneous element `f` of positive degree which
vanishes at none of the points of `T`: they are all in the basic open subset of `f`. -/
theorem exists_mem_forall_mem_basicOpen (T : Finset (Proj 𝒜)) :
    ∃ (d : ℕ) (f : R), 0 < d ∧ f ∈ 𝒜 d ∧ ∀ x ∈ T, x ∈ basicOpen 𝒜 f := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  obtain rfl | hne := T.eq_empty_or_nonempty
  · exact ⟨1, 0, one_pos, zero_mem _, by simp⟩
  -- a point `x` whose ideal contains none of the ideals of the other points
  obtain ⟨x, hx⟩ := T.exists_minimalFor (fun x : Proj 𝒜 ↦ x.asHomogeneousIdeal.toIdeal) hne
  have hmem (y : Proj 𝒜) (f : R) : y ∈ basicOpen 𝒜 f ↔ f ∉ y.asHomogeneousIdeal.toIdeal :=
    mem_basicOpen 𝒜 f y
  obtain ⟨d, f, hd, hf, hfT⟩ := ih (T.erase x) (Finset.erase_ssubset hx.prop)
  by_cases hfx : f ∈ x.asHomogeneousIdeal.toIdeal
  swap
  · exact ⟨d, f, hd, hf, fun y hy ↦ if h : y = x then h ▸ (hmem x f).2 hfx else
      hfT y (Finset.mem_erase.2 ⟨h, hy⟩)⟩
  -- homogeneous elements which vanish at one of the other points and not at `x`
  have h₁ (y : Proj 𝒜) (hy : y ∈ T.erase x) : ∃ (e : ℕ) (g : R), g ∈ 𝒜 e ∧
      g ∈ y.asHomogeneousIdeal.toIdeal ∧ g ∉ x.asHomogeneousIdeal.toIdeal := by
    by_contra! h
    have hle : y.asHomogeneousIdeal.toIdeal ≤ x.asHomogeneousIdeal.toIdeal := fun a ha ↦ by
      rw [← DirectSum.sum_support_decompose 𝒜 a]
      exact Ideal.sum_mem _ fun i _ ↦ h i _ (SetLike.coe_mem _)
        (y.asHomogeneousIdeal.isHomogeneous i ha)
    have hge := hx.le_of_le (Finset.mem_of_mem_erase hy) hle
    exact Finset.ne_of_mem_erase hy (ProjectiveSpectrum.ext
      (HomogeneousIdeal.toIdeal_injective (le_antisymm hle hge)))
  -- a homogeneous element of positive degree which does not vanish at `x`
  obtain ⟨e₀, a, he₀, ha, hax⟩ : ∃ (e : ℕ) (a : R), 0 < e ∧ a ∈ 𝒜 e ∧
      a ∉ x.asHomogeneousIdeal.toIdeal := by
    by_contra! h
    refine x.not_irrelevant_le fun a ha ↦ ?_
    change a ∈ x.asHomogeneousIdeal.toIdeal
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    obtain rfl | hi := Nat.eq_zero_or_pos i
    · have h₀ : (DirectSum.decompose 𝒜 a 0 : R) = 0 := ha
      rw [h₀]
      exact Ideal.zero_mem _
    · exact h i _ hi (SetLike.coe_mem _)
  choose! e g hg hgy hgx using h₁
  have hP := x.isPrime
  let b := a * ∏ y ∈ T.erase x, g y
  let m := e₀ + ∑ y ∈ T.erase x, e y
  have hb : b ∈ 𝒜 m := SetLike.mul_mem_graded ha (SetLike.prod_mem_graded 𝒜 e g fun y hy ↦ hg y hy)
  have hbx : b ∉ x.asHomogeneousIdeal.toIdeal := fun h ↦ by
    rcases hP.mem_or_mem h with h | h
    · exact hax h
    · obtain ⟨y, hy, h⟩ := (Ideal.IsPrime.prod_mem_iff).1 h
      exact hgx y hy h
  have hm : 0 < m := Nat.add_pos_left he₀ _
  refine ⟨m * d, f ^ m + b ^ d, Nat.mul_pos hm hd, add_mem (SetLike.pow_mem_graded m hf) ?_,
    fun y hy ↦ (hmem _ _).2 fun h ↦ ?_⟩
  · rw [mul_comm]
    exact SetLike.pow_mem_graded d hb
  · by_cases hyx : y = x
    · subst hyx
      exact hbx (hP.mem_of_pow_mem _ ((Ideal.add_mem_iff_right _
        (Ideal.pow_mem_of_mem _ hfx m hm)).1 h))
    · have hy' := Finset.mem_erase.2 ⟨hyx, hy⟩
      have h₂ : b ∈ y.asHomogeneousIdeal.toIdeal := Ideal.mul_mem_left _ _
        ((y.asHomogeneousIdeal.toIdeal).mem_of_dvd (Finset.dvd_prod_of_mem g hy') (hgy y hy'))
      exact (hmem _ _).1 (hfT y hy') (y.isPrime.mem_of_pow_mem _ ((Ideal.add_mem_iff_left _
        (Ideal.pow_mem_of_mem _ h₂ d hd)).1 h))

/-- **Finite sets of points of `Proj` are in affine open subsets.** Let `𝒜` be a graded ring, graded
by the natural numbers, and `T` a finite set of points of `Proj 𝒜`. There is an affine open subset
of `Proj 𝒜` which contains `T`. -/
theorem exists_isAffineOpen_of_finite {T : Set (Proj 𝒜)} (hT : T.Finite) :
    ∃ U : (Proj 𝒜).Opens, IsAffineOpen U ∧ T ⊆ U := by
  obtain ⟨d, f, hd, hf, h⟩ := exists_mem_forall_mem_basicOpen 𝒜 hT.toFinset
  exact ⟨_, isAffineOpen_basicOpen 𝒜 f hf hd, fun x hx ↦ h x (hT.mem_toFinset.2 hx)⟩

end Proj

/-- **Finite sets of points in schemes over `Proj`.** Let `𝒜` be a graded ring, graded by the
natural numbers, and `φ : X ⟶ Proj 𝒜` an affine morphism, for example a closed immersion. Every
finite set of points of `X` is contained in an affine open subset of `X`. -/
theorem exists_isAffineOpen_of_finite_of_isAffineHom {σ : Type*} {R : Type u} [CommRing R]
    [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜] {X : Scheme.{u}}
    (φ : X ⟶ Proj 𝒜) [IsAffineHom φ] {T : Set X} (hT : T.Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ T ⊆ U := by
  obtain ⟨U, hU, h⟩ := Proj.exists_isAffineOpen_of_finite 𝒜 (hT.image φ)
  exact ⟨_, hU.preimage φ, Set.image_subset_iff.1 h⟩

end AlgebraicGeometry
