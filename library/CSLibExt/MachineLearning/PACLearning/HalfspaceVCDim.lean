/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Insert
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # VC dimension of affine halfspaces

The class of affine halfspaces in `ℝᵈ` has VC dimension `d + 1`.

## Main statements

- `halfspaceClass_shatters`: the origin plus the standard basis vectors are shattered.
- `halfspaceClass_not_shatters`: no set of `d + 2` points is shattered.
- `halfspaceClass_vcDim`: the VC dimension is exactly `d + 1`.

The upper bound goes through Radon's theorem (`Convex.radon_partition`): the convex
hulls of the two sides of a Radon partition sit inside complementary halfspaces, so an
affine functional separating them cannot exist at a common point.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Cslib.MachineLearning.PACLearning

/-- The concept class of affine halfspaces in `ℝᵈ`: each concept decides the strict
positive side `0 < ⟪w, x⟫ + b` of an affine functional. -/
noncomputable def halfspaceClass (d : ℕ) :
    ConceptClass (EuclideanSpace ℝ (Fin d)) Bool :=
  {c | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
    c = fun x => decide (0 < ⟪w, x⟫_ℝ + b)}

open scoped Classical in
/-- Lower-bound witness: the origin together with the standard basis vectors. -/
noncomputable def halfspaceWitness (d : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  insert 0 (Finset.image (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))
    Finset.univ)

open scoped Classical in
/-- The witness set has `d + 1` points. -/
theorem halfspaceWitness_card (d : ℕ) : (halfspaceWitness d).card = d + 1 := by
  rw [halfspaceWitness, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
    fun i j h => by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) h,
    Finset.card_univ, Fintype.card_fin]

/-- The witness set is shattered: given target values, set the bias from the value at
the origin and each weight coordinate from the value at the matching basis vector. -/
theorem halfspaceClass_shatters (d : ℕ) :
    SetShatters (halfspaceClass d) ↑(halfspaceWitness d) := by
  classical
  intro W' hW'
  set b : ℝ := if (0 : EuclideanSpace ℝ (Fin d)) ∈ W' then 1 else -1 with hb
  set w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i =>
    (if EuclideanSpace.single i (1 : ℝ) ∈ W' then (1 : ℝ) else -1) - b) with hw
  have key : ∀ x ∈ halfspaceWitness d, (0 < ⟪w, x⟫_ℝ + b ↔ x ∈ W') := by
    intro x hx
    simp only [halfspaceWitness, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | ⟨j, rfl⟩
    · by_cases h : (0 : EuclideanSpace ℝ (Fin d)) ∈ W' <;> simp [hb, h]
    · by_cases h : EuclideanSpace.single j (1 : ℝ) ∈ W' <;>
        simp [EuclideanSpace.inner_single_right, hw, h]
  exact ⟨_, ⟨w, b, rfl⟩, Set.ext fun x => ⟨fun h => (key x h.2).1 (of_decide_eq_true h.1),
    fun h => ⟨decide_eq_true ((key x (hW' h)).2 h), hW' h⟩⟩⟩

/-- No set of `d + 2` points is shattered. The points are affinely dependent, so a
Radon partition has intersecting convex hulls; an affine functional positive on one
side and nonpositive on the other is impossible at a common point. -/
theorem halfspaceClass_not_shatters (d : ℕ)
    (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : s.card = d + 2) :
    ¬ SetShatters (halfspaceClass d) ↑s := by
  intro hshat
  have hdep : ¬ AffineIndependent ℝ ((↑) : ↥s → EuclideanSpace ℝ (Fin d)) := by
    rw [← finrank_vectorSpan_le_iff_not_affineIndependent ℝ _ (by rw [Fintype.card_coe, hs])]
    exact (Submodule.finrank_le _).trans finrank_euclideanSpace_fin.le
  obtain ⟨I, p, hpI, hpIc⟩ := Convex.radon_partition hdep
  obtain ⟨_, ⟨w, b, rfl⟩, hc⟩ := hshat (Subtype.val '' I) (Subtype.coe_image_subset _ _)
  have hmem (y : ↥s) : -b < ⟪w, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ ↔ y ∈ I := by
    simpa [neg_lt_iff_pos_add] using Set.ext_iff.1 hc y
  have hlin : IsLinearMap ℝ fun x => ⟪w, x⟫_ℝ := (innerₛₗ ℝ w).isLinear
  have h1 : -b < ⟪w, p⟫_ℝ := (convex_halfSpace_gt hlin (-b)).convexHull_subset_iff.2
    (Set.image_subset_iff.2 fun y hy => (hmem y).2 hy) hpI
  have h2 : ⟪w, p⟫_ℝ ≤ -b := (convex_halfSpace_le hlin (-b)).convexHull_subset_iff.2
    (Set.image_subset_iff.2 fun y hy => not_lt.1 (mt (hmem y).1 hy)) hpIc
  exact h2.not_gt h1

/-- Any shattered finite set has at most `d + 1` points. -/
theorem halfspaceClass_card_le_of_shatters (d : ℕ)
    {W : Finset (EuclideanSpace ℝ (Fin d))}
    (hW : SetShatters (halfspaceClass d) ↑W) :
    W.card ≤ d + 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, htsub, htcard⟩ :=
    Finset.exists_subset_card_eq (show d + 2 ≤ W.card by omega)
  exact halfspaceClass_not_shatters d t htcard
    (hW.subset (Finset.coe_subset.mpr htsub))

/-- Affine halfspaces have finite VC dimension. -/
theorem halfspaceClass_hasFiniteVCDim (d : ℕ) :
    HasFiniteVCDim (halfspaceClass d) := by
  rw [hasFiniteVCDim_iff]
  exact ⟨d + 1, fun W hW => halfspaceClass_card_le_of_shatters d hW⟩

/-- The VC dimension of affine halfspaces in `ℝᵈ` is `d + 1`. -/
theorem halfspaceClass_vcDim (d : ℕ) : vcDim (halfspaceClass d) = d + 1 := by
  have hmem : d + 1 ∈ {n : ℕ | ∃ W : Finset (EuclideanSpace ℝ (Fin d)),
      W.card = n ∧ SetShatters (halfspaceClass d) ↑W} :=
    ⟨halfspaceWitness d, halfspaceWitness_card d, halfspaceClass_shatters d⟩
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup (halfspaceClass_hasFiniteVCDim d) hmem)
  rintro _ ⟨W, rfl, hW⟩
  exact halfspaceClass_card_le_of_shatters d hW

end Cslib.MachineLearning.PACLearning
