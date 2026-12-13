/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.GMMDSZeroPatternsComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Cslib.CodingTheory Cslib.CodingTheory.GMMDS Matrix

namespace CSLibExtTest.Coding.GMMDSZeroPatternsComplete

/-- Positive nonzero test: a `[4, 2, 3]_ℚ` MDS generator matrix `![![1, 0, 1, 1], ![0, 1, 1, 2]]`
respecting `Z 0 = {1}` and `Z 1 = {0}` forces `IsAdmissible Z`. -/
example :
    let Z : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {1} else {0}
    IsAdmissible Z := by
  intro Z
  let G : Matrix (Fin 2) (Fin 4) ℚ := !![1, 0, 1, 1; 0, 1, 1, 2]
  have hZ : ∀ i, ∀ j ∈ Z i, G i j = 0 := by
    intro i j hj
    fin_cases i <;> fin_cases j <;> simp [Z, G] at hj ⊢
  have hinj : Function.Injective G.vecMulLinear := by
    intro u v huv
    have h0 := congr_fun huv 0
    have h1 := congr_fun huv 1
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, G] at h0 h1
    ext i; fin_cases i
    · exact h0
    · exact h1
  have hdim : Module.finrank ℚ (LinearCode.ofGenerator G) = 2 := by
    rw [LinearCode.ofGenerator, LinearMap.finrank_range_of_inj hinj]
    simp
  have hwt_ge : ∀ m : Fin 2 → ℚ, m ≠ 0 → 3 ≤ hammingNorm (m ᵥ* G) := by
    intro m hm
    have hc : m ᵥ* G = ![m 0, m 1, m 0 + m 1, m 0 + 2 * m 1] := by
      ext j
      fin_cases j <;>
        (simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, G]; try ring)
    rw [hc]
    by_cases h0 : m 0 = 0
    · have h1 : m 1 ≠ 0 := fun h1 ↦ hm (by ext i; fin_cases i <;> assumption)
      have hsub : ({1, 2, 3} : Finset (Fin 4)) ⊆
          Finset.univ.filter fun j : Fin 4 ↦
            (![m 0, m 1, m 0 + m 1, m 0 + 2 * m 1] : Fin 4 → ℚ) j ≠ 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl | rfl
        · simpa using h1
        · simpa [h0] using h1
        · simp [h0]; exact h1
      exact (show ({1, 2, 3} : Finset (Fin 4)).card = 3 by decide) ▸ Finset.card_le_card hsub
    · by_cases h1 : m 1 = 0
      · have hsub : ({0, 2, 3} : Finset (Fin 4)) ⊆
            Finset.univ.filter fun j : Fin 4 ↦
              (![m 0, m 1, m 0 + m 1, m 0 + 2 * m 1] : Fin 4 → ℚ) j ≠ 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hj with rfl | rfl | rfl
          · simpa using h0
          · simpa [h1] using h0
          · simpa [h1] using h0
        exact (show ({0, 2, 3} : Finset (Fin 4)).card = 3 by decide) ▸ Finset.card_le_card hsub
      · by_cases h2 : m 0 + m 1 = 0
        · have h3 : m 0 + 2 * m 1 ≠ 0 := fun h3 ↦ h1 (by linarith)
          have hsub : ({0, 1, 3} : Finset (Fin 4)) ⊆
              Finset.univ.filter fun j : Fin 4 ↦
                (![m 0, m 1, m 0 + m 1, m 0 + 2 * m 1] : Fin 4 → ℚ) j ≠ 0 := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hj with rfl | rfl | rfl
            · simpa using h0
            · simpa using h1
            · simpa using h3
          exact (show ({0, 1, 3} : Finset (Fin 4)).card = 3 by decide) ▸ Finset.card_le_card hsub
        · have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆
              Finset.univ.filter fun j : Fin 4 ↦
                (![m 0, m 1, m 0 + m 1, m 0 + 2 * m 1] : Fin 4 → ℚ) j ≠ 0 := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hj with rfl | rfl | rfl
            · simpa using h0
            · simpa using h1
            · simpa using h2
          exact (show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide) ▸ Finset.card_le_card hsub
  have hdist : (LinearCode.ofGenerator G).minDist = ((4 - 2 + 1 : ℕ) : ℕ∞) := by
    apply le_antisymm
    · have hc1 : (![1, 0] : Fin 2 → ℚ) ᵥ* G ∈ LinearCode.ofGenerator G :=
        LinearCode.encode_mem_ofGenerator G ![1, 0]
      have hne : (![1, 0] : Fin 2 → ℚ) ᵥ* G ≠ 0 := fun h ↦ by
        have := congr_fun h 0
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, G] at this
      have hle : (LinearCode.ofGenerator G).minDist ≤
          (hammingDist ((![1, 0] : Fin 2 → ℚ) ᵥ* G) 0 : ℕ∞) :=
        iInf_le_of_le ((![1, 0] : Fin 2 → ℚ) ᵥ* G)
          (iInf_le_of_le hc1 (iInf_le_of_le 0
            (iInf_le_of_le (Submodule.zero_mem _) (iInf_le _ hne))))
      have hval : hammingDist ((![1, 0] : Fin 2 → ℚ) ᵥ* G) 0 = 3 := by
        have hvec : (![1, 0] : Fin 2 → ℚ) ᵥ* G = ![1, 0, 1, 1] := by
          ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, G]
        rw [hvec, hammingDist_zero_right]
        decide
      simpa [hval] using hle
    · rw [LinearCode.le_minDist_iff]
      intro c₁ hc₁ c₂ hc₂ hne
      obtain ⟨m₁, rfl⟩ := LinearCode.mem_ofGenerator.mp hc₁
      obtain ⟨m₂, rfl⟩ := LinearCode.mem_ofGenerator.mp hc₂
      have hmne : m₁ - m₂ ≠ 0 := fun h ↦ hne (by
        have heq : m₁ = m₂ := sub_eq_zero.mp h
        rw [heq])
      rw [hammingDist_eq_hammingNorm_sub]
      have hsub : LinearCode.encode G m₁ - LinearCode.encode G m₂ = (m₁ - m₂) ᵥ* G := by
        simp [LinearCode.encode, Matrix.sub_vecMul]
      rw [hsub]
      exact_mod_cast hwt_ge (m₁ - m₂) hmne
  exact admissible_of_mds_generator (by decide) (by decide) Z G hZ hdim hdist

/-- Genuine negative boundary test: dropping ONLY the MDS minimum-distance hypothesis `hdist`
(keeping `0 < k ≤ n`, `hZ`, and full row rank `finrank = 2` for `G = !![1, 0, 0, 0; 0, 1, 0, 0]`
with `Z 0 = {1, 2}`, `Z 1 = {0, 2}`) allows a non-admissible zero pattern
(`|{2}| + |{0, 1}| = 3 > 2`). -/
example :
    ∃ (Z : Fin 2 → Finset (Fin 4)) (G : Matrix (Fin 2) (Fin 4) ℚ),
      (∀ i, ∀ j ∈ Z i, G i j = 0) ∧
      Module.finrank ℚ (LinearCode.ofGenerator G) = 2 ∧
      ¬ IsAdmissible Z := by
  let Z : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {1, 2} else {0, 2}
  let G : Matrix (Fin 2) (Fin 4) ℚ := !![1, 0, 0, 0; 0, 1, 0, 0]
  refine ⟨Z, G, ?_, ?_, ?_⟩
  · intro i j hj
    fin_cases i <;> fin_cases j <;> simp [Z, G] at hj ⊢
  · have hinj : Function.Injective G.vecMulLinear := by
      intro u v huv
      have h0 := congr_fun huv 0
      have h1 := congr_fun huv 1
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, G] at h0 h1
      ext i; fin_cases i
      · exact h0
      · exact h1
    rw [LinearCode.ofGenerator, LinearMap.finrank_range_of_inj hinj]
    simp
  · intro hadm
    have h := hadm Finset.univ Finset.univ_nonempty
    have h2 : (2 : Fin 4) ∈ Finset.univ.filter (fun j : Fin 4 ↦ ∀ i ∈ Finset.univ, j ∈ Z i) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z]
      intro i
      fin_cases i <;> decide
    have hcard1 : 1 ≤ (Finset.univ.filter fun j : Fin 4 ↦ ∀ i ∈ Finset.univ, j ∈ Z i).card :=
      Finset.one_le_card.mpr ⟨2, h2⟩
    have hcard2 : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
    omega

end CSLibExtTest.Coding.GMMDSZeroPatternsComplete
