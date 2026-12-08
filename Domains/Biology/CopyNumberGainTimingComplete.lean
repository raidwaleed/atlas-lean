/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.CopyNumberGainTiming

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear-programming bounds on the timing of copy-number gains -/

@[expose] public section

namespace WantedExt.Biology.CopyNumberGainTimingWanted

open Domains.Biology.CancerGenomics.CopyNumberGainTiming Matrix

private lemma weightedTime_eq_sum_mulVec {ι : Type*} [Fintype ι] {K : ℕ}
    (G : HistoryMatrix ι K) (v : Fin (K + 1) → ℝ) :
    G.weightedTime v = ∑ j : ι, (G.toMatrix *ᵥ v) j := by
  simp only [HistoryMatrix.weightedTime, HistoryMatrix.stageCopies, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  rw [Finset.sum_comm]

set_option linter.unusedFintypeInType false in
/-- **Copy-number gain timing for singular and mixed-length histories.** For a square history
matrix `G : HistoryMatrix (Fin (K + 1)) K` with `G.toMatrix.det = 0`, the allele-state
distribution `G.stateFreq` is not injective on the time simplex `timeSimplex K`. For a finite
family of history matrices `H h : HistoryMatrix ι (K h)`, where history `h` has `K h` gains,
and an allele-state distribution `q` with some nonempty feasible set `(H h).feasible q`, every
choice of a stage `endpoint h` for each history has an attained maximum over the family: some
history `h` and timing `t` feasible for it give the greatest value of `u (endpoint h')` over all
histories `h'` and timings `u` feasible for `H h'`.

Compare, in `Domains.Biology.CancerGenomics.CopyNumberGainTiming`, `timing_unique` (an invertible
square history matrix identifies the timing), `isGreatest_stageBound` (one history) and
`exists_eq_familyStageBound` with `le_familyStageBound` (histories with the same number of gains, at
one common stage).

Source: Z. Wang et al., "Evolving copy number gains promote tumor expansion and bolster
mutational diversification", Nature Communications 15 (2024) 2025, Methods, "Estimating the
upper bounds of SCNA timing", Eqs. (8)–(9) and the linear program after them,
https://doi.org/10.1038/s41467-024-46414-5 (PMCID PMC10918155). The source does not prove the
attainment of the maxima or the non-injectivity for a general singular square history matrix. -/
public theorem copyNumberGainTiming_bounds {α ι : Type*} [Fintype α] [Fintype ι] :
    (∀ (K : ℕ) (G : HistoryMatrix (Fin (K + 1)) K),
      G.toMatrix.det = 0 → ¬Set.InjOn G.stateFreq (timeSimplex K)) ∧
    (∀ (K : α → ℕ) (H : (h : α) → HistoryMatrix ι (K h)) (q : ι → ℝ),
      (∃ h, ((H h).feasible q).Nonempty) → ∀ endpoint : (h : α) → Fin (K h + 1),
        ∃ (h : α) (t : Fin (K h + 1) → ℝ), t ∈ (H h).feasible q ∧
          IsGreatest {x : ℝ | ∃ (h' : α) (u : Fin (K h' + 1) → ℝ),
            u ∈ (H h').feasible q ∧ x = u (endpoint h')} (t (endpoint h))) := by
  constructor
  · intro K G hdet hinj
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hwv : G.weightedTime v = 0 := by
      rw [weightedTime_eq_sum_mulVec, hv_ker]
      simp
    have hKpos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
    let t₀ : Fin (K + 1) → ℝ := fun _ => (K + 1 : ℝ)⁻¹
    have ht₀ : t₀ ∈ timeSimplex K := by
      refine ⟨fun _ => inv_nonneg.mpr (le_of_lt hKpos), ?_⟩
      simp [t₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (ne_of_gt hKpos)]
    have hMpos : 0 < ∑ k : Fin (K + 1), |v k| := by
      have hex : ∃ k : Fin (K + 1), v k ≠ 0 := by
        by_contra h
        push Not at h
        exact hv_ne (funext h)
      obtain ⟨k₀, hk₀⟩ := hex
      exact Finset.sum_pos' (fun k _ => abs_nonneg (v k))
        ⟨k₀, Finset.mem_univ k₀, abs_pos.mpr hk₀⟩
    let M : ℝ := ∑ k : Fin (K + 1), |v k|
    let ε : ℝ := (2 * (K + 1 : ℝ) * M)⁻¹
    have hε : 0 < ε := by positivity
    let w : Fin (K + 1) → ℝ := t₀ + ε • v
    have hw_pos : ∀ k : Fin (K + 1), 0 < w k := by
      intro k
      have hvk : |v k| ≤ M :=
        Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ k)
      have hbound : ε * |v k| ≤ (2 * (K + 1 : ℝ))⁻¹ := by
        have h1 : ε * |v k| ≤ ε * M := mul_le_mul_of_nonneg_left hvk (le_of_lt hε)
        have h2 : ε * M = (2 * (K + 1 : ℝ))⁻¹ := by
          dsimp [ε]
          field_simp [ne_of_gt hKpos, ne_of_gt hMpos]
          exact div_self (ne_of_gt hMpos)
        linarith
      have hneg : -|v k| ≤ v k := neg_abs_le (v k)
      have h3 : -(2 * (K + 1 : ℝ))⁻¹ ≤ ε * v k := by
        have : ε * (-|v k|) ≤ ε * v k := mul_le_mul_of_nonneg_left hneg (le_of_lt hε)
        linarith
      have hhalf : (2 * (K + 1 : ℝ))⁻¹ < (K + 1 : ℝ)⁻¹ := by
        have h1 : (K + 1 : ℝ) < 2 * (K + 1 : ℝ) := by linarith
        exact inv_strictAnti₀ hKpos h1
      change t₀ k + ε * v k > 0
      dsimp [t₀]
      linarith
    let S : ℝ := ∑ k : Fin (K + 1), w k
    have hSpos : 0 < S :=
      Finset.sum_pos (fun k _ => hw_pos k) Finset.univ_nonempty
    let t₁ : Fin (K + 1) → ℝ := S⁻¹ • w
    have ht₁ : t₁ ∈ timeSimplex K := by
      refine ⟨fun k => mul_nonneg (inv_nonneg.mpr (le_of_lt hSpos)) (le_of_lt (hw_pos k)), ?_⟩
      change ∑ k : Fin (K + 1), S⁻¹ * w k = 1
      rw [← Finset.mul_sum, inv_mul_cancel₀ (ne_of_gt hSpos)]
    have hsf : G.stateFreq t₁ = G.stateFreq t₀ := by
      funext j
      simp only [HistoryMatrix.stateFreq]
      have hmul : G.toMatrix *ᵥ t₁ = S⁻¹ • (G.toMatrix *ᵥ t₀) := by
        dsimp [t₁, w]
        rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hv_ker,
          smul_zero, add_zero]
      have hwt : G.weightedTime t₁ = S⁻¹ * G.weightedTime t₀ := by
        rw [weightedTime_eq_sum_mulVec, hmul, weightedTime_eq_sum_mulVec]
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [hmul, hwt, Pi.smul_apply, smul_eq_mul,
        mul_div_mul_left _ _ (ne_of_gt (inv_pos.mpr hSpos))]
    have ht_eq : t₁ = t₀ := hinj ht₁ ht₀ hsf
    have hv_scaled : v = ((S - 1) / ε) • t₀ := by
      funext k
      have hk := congrFun ht_eq k
      change S⁻¹ * (t₀ k + ε * v k) = t₀ k at hk
      have h1 : t₀ k + ε * v k = S * t₀ k := by
        have := congrArg (fun x => S * x) hk
        simpa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hSpos)] using this
      change v k = (S - 1) / ε * t₀ k
      field_simp [ne_of_gt hε]
      linarith
    have hwt₀ : 1 ≤ G.weightedTime t₀ := G.one_le_weightedTime ht₀
    have hwv2 : G.weightedTime v = ((S - 1) / ε) * G.weightedTime t₀ := by
      rw [hv_scaled, weightedTime_eq_sum_mulVec, Matrix.mulVec_smul,
        weightedTime_eq_sum_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hc0 : (S - 1) / ε = 0 := by
      rw [hwv] at hwv2
      exact (mul_eq_zero.mp hwv2.symm).resolve_right (by linarith)
    rw [hc0, zero_smul] at hv_scaled
    exact hv_ne hv_scaled
  · classical
    intro K H q ⟨hinit, hhinit⟩ endpoint
    let S : Finset α := Finset.univ.filter fun h => ((H h).feasible q).Nonempty
    have hSne : S.Nonempty := ⟨hinit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhinit⟩⟩
    obtain ⟨h₀, hh₀S, hh₀max⟩ :=
      Finset.exists_max_image S (fun h => (H h).stageBound q (endpoint h)) hSne
    have hh₀ne : ((H h₀).feasible q).Nonempty := (Finset.mem_filter.mp hh₀S).2
    obtain ⟨t₀, ht₀, ht₀eq⟩ := (H h₀).exists_eq_stageBound hh₀ne (endpoint h₀)
    refine ⟨h₀, t₀, ht₀, ⟨h₀, t₀, ht₀, rfl⟩, ?_⟩
    rintro x ⟨h', u, hu, rfl⟩
    have hh'S : h' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu⟩⟩
    calc u (endpoint h')
        ≤ (H h').stageBound q (endpoint h') := (H h').le_stageBound hu (endpoint h')
      _ ≤ (H h₀).stageBound q (endpoint h₀) := hh₀max h' hh'S
      _ = t₀ (endpoint h₀) := ht₀eq.symm

end WantedExt.Biology.CopyNumberGainTimingWanted
