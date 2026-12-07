/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.GDifferenceBasesComplete

namespace MathlibExtTest.Combinatorics.GDifferenceBasesComplete

open Filter Topology MetaMathlibExt

/-- Positive test for `singer_product_diffBasis` with `g = 2`, `q = 1` (`m = 3`), `v = 1`,
Singer set `a = ![1, 2]`, and `B = {0, 1, 3, 4}` (every `x ∈ [1, 1]` has `≥ 2` representations). -/
example :
    ∀ s ∈ Finset.Icc (1 : ℤ) ((1 ^ 2 + 1 + 1) * 1),
      2 ≤ subRepCount
        ((Finset.univ ×ˢ ({0, 1, 3, 4} : Finset ℤ)).image
          fun ib : Fin (1 + 1) × ℤ => (![(1 : ℤ), 2] ib.1) + (1 ^ 2 + 1 + 1) * ib.2) s := by
  refine singer_product_diffBasis 2 1 1 ![(1 : ℤ), 2] ?_ ?_ {0, 1, 3, 4} ?_
  · intro i
    fin_cases i <;> decide
  · intro r hr
    have hr' : r = 1 ∨ r = 2 := by
      simp only [Finset.mem_Icc] at hr
      omega
    rcases hr' with rfl | rfl
    · refine ⟨(1, 0), ⟨by decide, by decide⟩, ?_⟩
      rintro ⟨i, j⟩ ⟨hne, hmod⟩
      fin_cases i <;> fin_cases j <;> simp_all [Int.ModEq]
    · refine ⟨(0, 1), ⟨by decide, by decide⟩, ?_⟩
      rintro ⟨i, j⟩ ⟨hne, hmod⟩
      fin_cases i <;> fin_cases j <;> simp_all [Int.ModEq]
  · intro x hx
    have hx1 : x = 1 := by simp only [Finset.mem_Icc] at hx; omega
    subst hx1
    decide

/-- Positive test for `boundedDiffSetNumber_le_one_add_mul_sqrt` with `g = 2`, `ε = 1 / 2`. -/
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (boundedDiffSetNumber 2 n : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt ((2 : ℕ) * n) := by
  have h := boundedDiffSetNumber_le_one_add_mul_sqrt 2 (by norm_num) (1 / 2) (by norm_num)
  rw [Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  norm_num at h1 ⊢
  exact h1

/-- Positive test for `tendsto_boundedDiffSetNumber_div_sqrt` with `g = 2`: the ratio eventually
lies strictly between `1 / 2` and `3 / 2`. -/
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (1 / 2 : ℝ) < (boundedDiffSetNumber 2 n : ℝ) / Real.sqrt ((2 : ℕ) * n) ∧
    (boundedDiffSetNumber 2 n : ℝ) / Real.sqrt ((2 : ℕ) * n) < (3 / 2 : ℝ) := by
  have h := tendsto_boundedDiffSetNumber_div_sqrt 2 (by norm_num)
  have hlo := h.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hhi := h.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))
  exact Filter.eventually_atTop.mp (hlo.and hhi)

/-- Negative boundary test for `singer_product_diffBasis`: when `a = ![1, 1]` violates the Singer
difference-set condition `hsinger` (while `ha` and `hB` both hold), the product set `F` fails to
represent `s = 1 ∈ [1, 3]`. -/
example :
    (∀ i : Fin 2, ![(1 : ℤ), 1] i ∈ Finset.Icc (1 : ℤ) (1 ^ 2 + 1 + 1)) ∧
    (∀ x ∈ Finset.Icc (1 : ℤ) 1, 1 ≤ subRepCount ({0, 1} : Finset ℤ) x) ∧
    ¬ (1 ≤ subRepCount
        ((Finset.univ ×ˢ ({0, 1} : Finset ℤ)).image
          fun ib : Fin (1 + 1) × ℤ => (![(1 : ℤ), 1] ib.1) + (1 ^ 2 + 1 + 1) * ib.2) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro x hx
    have hx1 : x = 1 := by simp only [Finset.mem_Icc] at hx; omega
    subst hx1
    decide
  · decide

/-- Negative boundary test for `boundedDiffSetNumber_le_one_add_mul_sqrt` and
`tendsto_boundedDiffSetNumber_div_sqrt`: when `g = 0` (violating `0 < g`),
`boundedDiffSetNumber 0 n` is at least `1` for every `n ≥ 1` (witnessed by `{1}`), so the upper
bound `≤ (1 + 1) * √(0 * n) = 0` and convergence to `1` both fail. -/
example :
    ¬ (∀ᶠ n : ℕ in atTop,
        (boundedDiffSetNumber 0 n : ℝ) ≤ (1 + 1) * Real.sqrt ((0 : ℕ) * n)) ∧
    ¬ Tendsto (fun n : ℕ => (boundedDiffSetNumber 0 n : ℝ) / Real.sqrt ((0 : ℕ) * n))
        atTop (𝓝 1) := by
  have hge1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ boundedDiffSetNumber 0 n := by
    intro n hn
    have hbdd : BddAbove {k | ∃ A : Finset ℤ, A ⊆ Finset.Icc (1 : ℤ) n ∧ A.card = k ∧
        ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ 0} := by
      refine ⟨n, ?_⟩
      rintro k ⟨A, hA, rfl, -⟩
      simpa using Finset.card_le_card hA
    refine le_csSup hbdd ⟨{1}, ?_, rfl, fun x hx => ?_⟩
    · intro a ha
      rw [Finset.mem_singleton.mp ha, Finset.mem_Icc]
      exact ⟨le_rfl, by exact_mod_cast hn⟩
    · have : subRepCount ({1} : Finset ℤ) x = 0 := by
        simp [subRepCount, Finset.filter_singleton, Ne.symm hx]
      omega
  constructor
  · intro h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
    have h1 := hN (max N 1) (le_max_left _ _)
    have h2 : (1 : ℝ) ≤ (boundedDiffSetNumber 0 (max N 1) : ℝ) := by
      exact_mod_cast hge1 (max N 1) (le_max_right _ _)
    simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero] at h1
    linarith
  · intro h
    have h0 : Tendsto (fun n : ℕ => (boundedDiffSetNumber 0 n : ℝ) / Real.sqrt ((0 : ℕ) * n))
        atTop (𝓝 0) := by
      have : (fun n : ℕ => (boundedDiffSetNumber 0 n : ℝ) / Real.sqrt ((0 : ℕ) * n)) =
          fun _ => (0 : ℝ) := by
        ext n
        simp
      rw [this]
      exact tendsto_const_nhds
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h0 h
    norm_num at h01

end MathlibExtTest.Combinatorics.GDifferenceBasesComplete
