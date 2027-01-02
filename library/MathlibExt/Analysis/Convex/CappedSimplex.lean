/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Data.Fin.Tuple.Sort
import MathlibExt.LinearAlgebra.Matrix.MajorizationPermutations

/-! # Linear minima and vertices of the capped simplex -/

open Set Matrix MathlibExt.LinearAlgebra.Matrix.MajorizationWanted

namespace MathlibExt

-- The first r sorted indices work even with ties. Use the last cost as cutoff if r = d.
private theorem exists_cost_cutoff {d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d) (c : Fin d → ℝ) :
    ∃ (S : Finset (Fin d)) (t : ℝ), S.card = r ∧ (∀ i ∈ S, c i ≤ t) ∧ (∀ i ∉ S, t ≤ c i) := by
  let σ := Tuple.sort c
  let S := Finset.univ.map ((Fin.castLEEmb hr).trans σ.toEmbedding)
  let k : Fin d := ⟨min r (d - 1), by omega⟩
  have hmem (i : Fin d) : i ∈ S ↔ (σ.symm i).val < r := by
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      change (σ.symm (σ (j.castLE hr))).val < r
      rw [σ.symm_apply_apply]
      exact j.isLt
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨_, hi⟩, Finset.mem_univ _, σ.apply_symm_apply i⟩
  have hm : Monotone (c ∘ σ) := Tuple.monotone_sort c
  refine ⟨S, c (σ k), by simp [S], ?_, ?_⟩
  · intro i hi
    have h := (hmem i).mp hi
    have hle : σ.symm i ≤ k := Fin.le_def.mpr (by simp only [k]; omega)
    simpa only [Function.comp_apply, σ.apply_symm_apply] using hm hle
  · intro i hi
    have h := mt (hmem i).mpr hi
    have hle : k ≤ σ.symm i := Fin.le_def.mpr (by simp only [k]; omega)
    simpa only [Function.comp_apply, σ.apply_symm_apply] using hm hle

/-- Let `1 ≤ d` and `0 ≤ r ≤ d` be integers. The capped simplex consists of real vectors on
`Fin d` with coordinates in `[0,1]` and sum `r`. For any cost vector `c`, an `r`-element subset
with costs at most `t` inside and at least `t` outside gives a lower bound on every feasible
linear cost by summing its selected costs. A subset of the `r` smallest costs attains the
minimum, allowing ties. The simplex is the convex hull of the indicators of all `r`-element
subsets, and these indicators are precisely its extreme points. -/
public theorem capped_simplex_min_hull_extreme (d r : ℕ) (hd : 1 ≤ d) (hr : r ≤ d) :
    let D := {p : Fin d → ℝ | (∀ i, p i ∈ Icc 0 1) ∧ ∑ i, p i = r}
    let b := fun (S : Finset (Fin d)) i ↦ if i ∈ S then (1 : ℝ) else 0
    let B := {p | ∃ S : Finset (Fin d), S.card = r ∧ p = b S}
    (∀ (c : Fin d → ℝ) (t : ℝ) (S : Finset (Fin d)), S.card = r → (∀ i ∈ S, c i ≤ t) →
      (∀ i ∉ S, t ≤ c i) → ∀ p ∈ D, (∑ i ∈ S, c i) ≤ ∑ i, c i * p i) ∧
    (∀ c : Fin d → ℝ, ∃ S : Finset (Fin d), S.card = r ∧ (∀ i ∈ S, ∀ j ∉ S, c i ≤ c j) ∧
      IsLeast ((fun p ↦ ∑ i, c i * p i) '' D) (∑ i ∈ S, c i)) ∧
    D = convexHull ℝ B ∧ D.extremePoints ℝ = B := by
  intro D b B
  have hsum (S T : Finset (Fin d)) : ∑ i ∈ T, b S i = ((T ∩ S).card : ℝ) := by
    simp only [b, Finset.sum_boole, Finset.filter_mem_eq_inter]
  have hb (S : Finset (Fin d)) (hS : S.card = r) : b S ∈ D := by
    refine ⟨fun i ↦ ?_, by rw [hsum, Finset.univ_inter, hS]⟩
    by_cases hi : i ∈ S <;> simp [b, hi]
  have hcost (c : Fin d → ℝ) (S : Finset (Fin d)) : ∑ i, c i * b S i = ∑ i ∈ S, c i := by
    simp only [b, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  -- Subtracting the cutoff times the common mass lets us compare coordinate by coordinate.
  have bound (c : Fin d → ℝ) (t : ℝ) (S : Finset (Fin d)) (hS : S.card = r)
      (hin : ∀ i ∈ S, c i ≤ t) (hout : ∀ i ∉ S, t ≤ c i) (p : Fin d → ℝ) (hp : p ∈ D) :
      (∑ i ∈ S, c i) ≤ ∑ i, c i * p i := by
    have h : ∑ i, (c i - t) * b S i ≤ ∑ i, (c i - t) * p i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · rw [show b S i = 1 from ite_eq_left hi]
        exact mul_le_mul_of_nonpos_left (hp.1 i).2 (sub_nonpos.mpr (hin i hi))
      · rw [show b S i = 0 from ite_eq_right hi, mul_zero]
        exact mul_nonneg (sub_nonneg.mpr (hout i hi)) (hp.1 i).1
    simpa only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hcost c S, (hb S hS).2,
      hp.2, sub_le_sub_iff_right] using h
  refine ⟨bound, ?_, ?_⟩
  · intro c
    obtain ⟨S, t, hS, hin, hout⟩ := exists_cost_cutoff hd hr c
    refine ⟨S, hS, fun i hi j hj ↦ (hin i hi).trans (hout j hj), ⟨b S, hb S hS, hcost c S⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bound c t S hS hin hout p hp
  have hsub : B ⊆ D := by
    rintro _ ⟨S, hS, rfl⟩
    exact hb S hS
  have hconv : Convex ℝ D := by
    intro p hp q hq a b ha hb hab
    refine ⟨fun i ↦ (convex_Icc (0 : ℝ) 1) (hp.1 i) (hq.1 i) ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.2, hq.2, ← add_mul, hab, one_mul]
  have hull : D = convexHull ℝ B := by
    refine Subset.antisymm ?_ (convexHull_min hsub hconv)
    intro p hp
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin d))) (n := r) (by simpa using hr)
    -- Any k coordinates sum to at most min(k,r), attained by k coordinates of b S.
    have hmajor (s : Finset (Fin d)) :
        ∃ T : Finset (Fin d), T.card = s.card ∧ ∑ i ∈ s, p i ≤ ∑ i ∈ T, b S i := by
      rcases le_total s.card S.card with h | h
      · obtain ⟨T, ht, hT⟩ := Finset.exists_subset_card_eq h
        refine ⟨T, hT, ?_⟩
        rw [hsum, Finset.inter_eq_left.mpr ht, hT]
        simpa using (Finset.sum_le_sum (s := s) fun i _ ↦ (hp.1 i).2)
      · obtain ⟨T, ht, hT⟩ := Finset.exists_superset_card_eq h (Finset.card_le_univ s)
        refine ⟨T, hT, ?_⟩
        rw [hsum, Finset.inter_eq_right.mpr ht, hS, ← hp.2]
        exact Finset.sum_le_sum_of_subset_of_nonneg s.subset_univ fun i _ _ ↦ (hp.1 i).1
    obtain ⟨w, hw, hw₁, hwₚ⟩ := majorize_iff_exists_sum_perm.mp
      ⟨hp.2.trans (hb S hS).2.symm, hmajor⟩
    refine mem_convexHull_of_exists_fintype w (fun σ ↦ σ.permMatrix ℝ *ᵥ b S) hw hw₁ ?_ hwₚ.symm
    intro σ
    refine ⟨S.map σ.symm.toEmbedding, by rw [Finset.card_map, hS], ?_⟩
    rw [permMatrix_mulVec]
    funext i
    simp only [b, Function.comp_apply, Finset.mem_map_equiv, Equiv.symm_symm]
  refine ⟨hull, Subset.antisymm ?_ ?_⟩
  · rw [hull]
    exact extremePoints_convexHull_subset
  · -- An indicator is already extreme in the entire cube.
    have hcube : D ⊆ univ.pi (fun _ : Fin d ↦ Icc (0 : ℝ) 1) :=
      fun _ hp ↦ mem_univ_pi.mpr hp.1
    rintro _ ⟨S, hS, rfl⟩
    refine inter_extremePoints_subset_extremePoints_of_subset hcube ⟨hb S hS, ?_⟩
    rw [extremePoints_pi]
    refine mem_univ_pi.mpr fun i ↦ ?_
    rw [extremePoints_Icc zero_le_one]
    by_cases hi : i ∈ S <;> simp [b, hi]

end MathlibExt
