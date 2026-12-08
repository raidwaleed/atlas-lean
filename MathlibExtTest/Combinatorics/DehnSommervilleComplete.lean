/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DehnSommervilleComplete
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `MathlibExt.Combinatorics.DehnSommervilleComplete`

Positive tests on explicit finite simplicial spheres (`S⁻¹` in `ℝ⁰` with `h = (1)` and
`S⁰` in `ℝ¹` with `h = (1, 1)`), plus a negative boundary test showing that
`dehn_sommerville` fails when the hypothesis `j ≤ d` is dropped.
-/

namespace MathlibExtTest.Combinatorics.DehnSommervilleComplete

open MathlibExt.Combinatorics.SimplicialSphereShared
open MathlibExt.Combinatorics.DehnSommervilleWanted.Combinatorics.DehnSommerville

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Explicit simplicial `0`-sphere `S⁰ ⊂ ℝ¹` -/

private noncomputable def ptPos : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable def ptNeg : Euc 1 := EuclideanSpace.single 0 (-1 : ℝ)

private lemma ptPos_ne_ptNeg : ptPos ≠ ptNeg := by
  intro h
  have h0 := congrArg (fun x : Euc 1 => x 0) h
  simp [ptPos, ptNeg] at h0
  linarith

private noncomputable def s0Complex : Geometry.SimplicialComplex ℝ (Euc 1) where
  faces := {{ptPos}, {ptNeg}}
  isRelLowerSet_faces := by
    rintro s (rfl | rfl)
    · refine ⟨Finset.singleton_nonempty _, fun {t} hts hne => ?_⟩
      left; exact (Finset.subset_singleton_iff.mp hts).resolve_left hne.ne_empty
    · refine ⟨Finset.singleton_nonempty _, fun {t} hts hne => ?_⟩
      right; exact (Finset.subset_singleton_iff.mp hts).resolve_left hne.ne_empty
  indep := by
    rintro s (rfl | rfl) <;> exact affineIndependent_of_subsingleton ℝ _
  inter_subset_convexHull := by
    rintro s t (rfl | rfl) (rfl | rfl)
    · simp
    · intro x hx
      simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_inter_iff,
        Set.mem_singleton_iff] at hx
      exact (ptPos_ne_ptNeg (hx.1.symm.trans hx.2)).elim
    · intro x hx
      simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_inter_iff,
        Set.mem_singleton_iff] at hx
      exact (ptPos_ne_ptNeg (hx.2.symm.trans hx.1)).elim
    · simp

private lemma s0Complex_space_eq :
    s0Complex.space = Metric.sphere (0 : Euc 1) 1 := by
  ext x
  constructor
  · intro hx
    rw [Geometry.SimplicialComplex.mem_space_iff] at hx
    rcases hx with ⟨s, rfl | rfl, hxs⟩
    · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxs
      rw [hxs, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [ptPos]
    · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxs
      rw [hxs, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [ptNeg]
  · intro hx
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at hx
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] at hx
    rw [abs_eq zero_le_one] at hx
    rw [Geometry.SimplicialComplex.mem_space_iff]
    rcases hx with h1 | h1
    · refine ⟨{ptPos}, Or.inl rfl, ?_⟩
      simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
      ext i
      rw [Fin.eq_zero i, h1]
      simp [ptPos]
    · refine ⟨{ptNeg}, Or.inr rfl, ?_⟩
      simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
      ext i
      rw [Fin.eq_zero i, h1]
      simp [ptNeg]

private noncomputable def sphere0 : FiniteSimplicialSphere 1 where
  K := s0Complex
  finite_faces := (Set.finite_singleton _).insert _
  sphere_homeomorph := ⟨Homeomorph.setCongr s0Complex_space_eq⟩

private lemma sphere0_faceCount_zero : faceCount sphere0 0 = 2 := by
  unfold faceCount
  have hset : {s : Finset (Euc 1) | s ∈ sphere0.K.faces ∧ s.card = 0 + 1} =
      {{ptPos}, {ptNeg}} := by
    ext s
    simp only [Set.mem_ofPred_eq, sphere0, s0Complex, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact And.left
    · rintro (rfl | rfl) <;> simp
  rw [hset, Set.ncard_pair]
  intro h
  exact ptPos_ne_ptNeg (Finset.singleton_injective h)

private lemma sphere0_faceCount_succ (k : ℕ) : faceCount sphere0 (k + 1) = 0 := by
  unfold faceCount
  have hset : {s : Finset (Euc 1) | s ∈ sphere0.K.faces ∧ s.card = k + 1 + 1} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, sphere0, s0Complex, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) <;> simp
  rw [hset, Set.ncard_empty]

private lemma sphere0_hVector_zero : hVector sphere0 0 = 1 := by
  simp [hVector, extendedFaceCount]

private lemma sphere0_hVector_one : hVector sphere0 1 = 1 := by
  simp [hVector, Finset.sum_range_succ, extendedFaceCount, sphere0_faceCount_zero]

/-- Positive test on `S⁰` (`d = 1`): `dehn_sommerville` yields `h_0(S⁰) = h_1(S⁰) = 1` (nonzero). -/
example : hVector sphere0 0 = hVector sphere0 (1 - 0) ∧ hVector sphere0 0 = 1 :=
  ⟨dehn_sommerville sphere0 (by omega), sphere0_hVector_zero⟩

example : hVector sphere0 1 = hVector sphere0 (1 - 1) ∧ hVector sphere0 1 = 1 :=
  ⟨dehn_sommerville sphere0 (by omega), sphere0_hVector_one⟩

/-! ### Explicit simplicial `(-1)`-sphere `S⁻¹ ⊂ ℝ⁰` -/

private noncomputable def sEmptyComplex : Geometry.SimplicialComplex ℝ (Euc 0) where
  faces := ∅
  isRelLowerSet_faces := fun _ h => (Set.notMem_empty _ h).elim
  indep := fun h => (Set.notMem_empty _ h).elim
  inter_subset_convexHull := fun h => (Set.notMem_empty _ h).elim

private lemma sEmptyComplex_space_eq :
    sEmptyComplex.space = Metric.sphere (0 : Euc 0) 1 := by
  ext x
  constructor
  · intro hx
    rw [Geometry.SimplicialComplex.mem_space_iff] at hx
    rcases hx with ⟨_, hs, _⟩
    exact (Set.notMem_empty _ hs).elim
  · intro hx
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at hx
    simp at hx

private noncomputable def sphereEmpty : FiniteSimplicialSphere 0 where
  K := sEmptyComplex
  finite_faces := Set.finite_empty
  sphere_homeomorph := ⟨Homeomorph.setCongr sEmptyComplex_space_eq⟩

/-- Positive test on `S⁻¹` (`d = 0`): `dehn_sommerville` yields `h_0(S⁻¹) = h_0(S⁻¹) = 1`. -/
example : hVector sphereEmpty 0 = hVector sphereEmpty (0 - 0) ∧ hVector sphereEmpty 0 = 1 :=
  ⟨dehn_sommerville sphereEmpty (by omega), by simp [hVector, extendedFaceCount]⟩

/-! ### Negative boundary test: `dehn_sommerville` fails without `j ≤ d` -/

/-- Genuine negative boundary test: dropping `j ≤ d` causes `hVector X j = hVector X (d - j)`
to fail on `sphere0` (`d = 1`) at `j = 2`, where `h_2(S⁰) = 0 ≠ 1 = h_{1 - 2}(S⁰)`. -/
example : ¬ (hVector sphere0 2 = hVector sphere0 (1 - 2)) := by
  have h2 : hVector sphere0 2 = 0 := by
    simp [hVector, Finset.sum_range_succ, extendedFaceCount, sphere0_faceCount_zero,
      sphere0_faceCount_succ]
  have h0 : hVector sphere0 (1 - 2) = 1 := by
    simpa using sphere0_hVector_zero
  rw [h2, h0]
  omega

end MathlibExtTest.Combinatorics.DehnSommervilleComplete
