/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ConservativeThreePointComplete
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace MathlibExtTest.Analysis.ConservativeThreePointComplete

open MathlibExt.Analysis.FiniteVolume

private def upwindFlux : ℝ × ℝ → ℝ := fun p => p.1

private noncomputable def testUℤ : ℕ → ℤ → ℝ
  | 0, j => if j = 0 then 3 else if j = 1 then -1 else 0
  | n + 1, j => threePointUpdate upwindFlux ((1 / 4 : ℝ) / (1 / 2 : ℝ)) (testUℤ n) j

private noncomputable def testUZ : ℕ → ZMod 3 → ℝ
  | 0, j => if j = 0 then 2 else if j = 1 then 5 else -1
  | n + 1, j => threePointUpdate upwindFlux ((1 / 4 : ℝ) / (1 / 2 : ℝ)) (testUZ n) j

/-- Positive nonzero test: linear upwind flux `f u = u`, `F (u, v) = u`, `Δx = 1/2`, `Δt = 1/4`
on both the integer grid `ℤ` (compactly supported nonzero state with mass `1`) and the
3-cell periodic grid `ZMod 3` (nonzero state `(2, 5, -1)` with mass `3`). -/
theorem test_threePoint_mass_eq_positive :
    let Δx : ℝ := 1 / 2
    (Summable (testUℤ 1) ∧ (∑' j : ℤ, testUℤ 1 j * Δx) = 1) ∧
    ((∑ j : ZMod 3,
        (upwindFlux (testUZ 0 j, testUZ 0 (j + 1)) -
          upwindFlux (testUZ 0 (j - 1), testUZ 0 j))) = 0 ∧
      (∑ j : ZMod 3, testUZ 1 j * Δx) = 3) := by
  intro Δx
  have hmain := threePoint_mass_eq (fun u : ℝ => u) continuous_id upwindFlux continuous_fst
    (fun _ => rfl) (1 / 2 : ℝ) (1 / 4 : ℝ) (by norm_num) (by norm_num)
  constructor
  · have hLip : LocallyLipschitz upwindFlux := fun _ =>
      ⟨1, Set.univ, Filter.univ_mem, fun a _ b _ => by
        simp [upwindFlux, Prod.edist_eq]⟩
    have hsupp : Function.support (testUℤ 0) ⊆ ({0, 1} : Finset ℤ) := by
      intro j hj
      simp only [Function.mem_support, testUℤ] at hj
      by_cases h0 : j = 0
      · simp [h0]
      · by_cases h1 : j = 1
        · simp [h1]
        · simp [h0, h1] at hj
    have hU0_sum : Summable (testUℤ 0) :=
      summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun j hj => by
        by_contra hne
        exact hj (hsupp hne)
    obtain ⟨_, _, hU1_sum, hmass⟩ := hmain.1 hLip rfl testUℤ 0 hU0_sum (fun _ => rfl)
    refine ⟨hU1_sum, ?_⟩
    rw [hmass]
    have hmass0 : (∑' j : ℤ, testUℤ 0 j * Δx) = ∑ j ∈ ({0, 1} : Finset ℤ), testUℤ 0 j * Δx :=
      tsum_eq_sum fun j hj => by
        have h0 : testUℤ 0 j = 0 := by
          by_contra hne
          exact hj (hsupp hne)
        rw [h0, zero_mul]
    rw [hmass0]
    simp [testUℤ, Δx]
    norm_num
  · obtain ⟨htel, hmass⟩ := hmain.2 3 testUZ 0 (fun _ => rfl)
    refine ⟨htel, ?_⟩
    rw [hmass]
    have hsum : (∑ j : ZMod 3, testUZ 0 j * Δx) =
        testUZ 0 0 * Δx + testUZ 0 1 * Δx + testUZ 0 2 * Δx :=
      Fin.sum_univ_three (fun j : Fin 3 => testUZ 0 j * Δx)
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    rw [hsum]
    simp [testUZ, Δx, h20, h21]
    norm_num

/-- Genuine negative boundary test: dropping ONLY `hzero : f 0 = 0` (taking constant nonzero
flux `f u = 1`, `F (u, v) = 1`, which is continuous, locally Lipschitz, and consistent, with
`Δx = 1`, `Δt = 1`, and the summable zero state `U n j = 0`) breaks summability of the
interface fluxes `j ↦ F (U n j, U n (j + 1))` on `ℤ`. -/
theorem test_threePoint_negative_nonzero_flux_at_zero :
    let f : ℝ → ℝ := fun _ => 1
    let F : ℝ × ℝ → ℝ := fun _ => 1
    let U : ℕ → ℤ → ℝ := fun _ _ => 0
    Continuous f ∧ Continuous F ∧ (∀ u : ℝ, F (u, u) = f u) ∧
    LocallyLipschitz F ∧ Summable (U 0) ∧
    (∀ j : ℤ, U 1 j = threePointUpdate F (1 / 1) (U 0) j) ∧
    ¬ Summable (fun j : ℤ => F (U 0 j, U 0 (j + 1))) := by
  refine ⟨continuous_const, continuous_const, fun _ => rfl,
    (LipschitzWith.const (1 : ℝ)).locallyLipschitz, summable_zero,
    fun _ => by simp [threePointUpdate], ?_⟩
  intro hsum
  have h0 : Filter.Tendsto (fun _ : ℤ => (1 : ℝ)) Filter.cofinite (nhds 0) :=
    hsum.tendsto_cofinite_zero
  have h1 : Filter.Tendsto (fun _ : ℤ => (1 : ℝ)) Filter.cofinite (nhds 1) :=
    tendsto_const_nhds
  have hne : (1 : ℝ) ≠ 0 := one_ne_zero
  exact hne (tendsto_nhds_unique h1 h0)

end MathlibExtTest.Analysis.ConservativeThreePointComplete
