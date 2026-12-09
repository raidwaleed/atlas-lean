/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SISPatchGlobalStabilityComplete
import Mathlib.LinearAlgebra.Eigenspace.Matrix

open WantedExt.Biology.SISPatchGlobalStabilityWanted
open Filter Topology Matrix

namespace DomainsTest.Biology.Epidemiology.SISPatchGlobalStabilityComplete

/-- Two-patch symmetric adjacency matrix `![![0, 1], ![1, 0]]`. -/
private def adj2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private lemma adj2_symm : adj2.transpose = adj2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj2]

private lemma adj2_nonneg : ∀ i j, 0 ≤ adj2 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [adj2]

private lemma adj2_irr : adj2.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos adj2_nonneg]
  intro i j
  fin_cases i <;> fin_cases j
  · refine ⟨2, by norm_num, ?_⟩
    simp [adj2, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨1, by norm_num, ?_⟩
    simp [adj2]
  · refine ⟨1, by norm_num, ?_⟩
    simp [adj2]
  · refine ⟨2, by norm_num, ?_⟩
    simp [adj2, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

private lemma migrationMatrix_adj2 :
    migrationMatrix adj2 0 0 = -1 ∧ migrationMatrix adj2 0 1 = 1 ∧
    migrationMatrix adj2 1 0 = 1 ∧ migrationMatrix adj2 1 1 = -1 := by
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [migrationMatrix, he0, adj2]
  · simp [migrationMatrix, adj2]
  · simp [migrationMatrix, adj2]
  · simp [migrationMatrix, he1, adj2]

private lemma R0_twoPatch_gt_one :
    1 < MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (Matrix.diagonal (fun _ : Fin 2 => (2 : ℝ)))
      (Matrix.diagonal (fun _ : Fin 2 => (1 : ℝ)) - (1 : ℝ) • migrationMatrix adj2) := by
  set F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ => (2 : ℝ))
  set V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (fun _ => (1 : ℝ)) - (1 : ℝ) • migrationMatrix adj2
  have hF : ∀ i j, 0 ≤ F i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [F]
  have hV : V.IsNonsingularMMatrix := by
    refine ⟨fun i j hij => ?_, fun μ hμ => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [V, migrationMatrix, adj2]
    · rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
      obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
      have heig : (-V).map (algebraMap ℝ ℂ) *ᵥ x = μ • x := by
        simpa [Module.End.mem_eigenspace_iff] using hx.1
      have ⟨hm00, hm01, hm10, hm11⟩ := migrationMatrix_adj2
      have h0 := congr_fun heig 0
      have h1 := congr_fun heig 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul, V, Matrix.neg_apply, Matrix.sub_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, one_mul, hm00, hm01, hm10, hm11] at h0 h1
      have h0' : (-2 : ℂ) * x 0 + x 1 = μ * x 0 := by
        push_cast at h0; linear_combination h0
      have h1' : x 0 + (-2 : ℂ) * x 1 = μ * x 1 := by
        push_cast at h1; linear_combination h1
      by_cases hsum : x 0 + x 1 = 0
      · have hx1 : x 1 = -x 0 := by linear_combination hsum
        have hx0ne : x 0 ≠ 0 := fun h => hx.2 <| by
          ext i; fin_cases i
          · exact h
          · simp [hx1, h]
        have hmu : (μ + 3) * x 0 = 0 := by linear_combination -h0' + hx1
        have : μ = -3 := by
          have := (mul_eq_zero.mp hmu).resolve_right hx0ne
          linear_combination this
        simp [this]
      · have hmu : (μ + 1) * (x 0 + x 1) = 0 := by linear_combination -h0' - h1'
        have : μ = -1 := by
          have := (mul_eq_zero.mp hmu).resolve_right hsum
          linear_combination this
        simp [this]
  rw [← MathlibExt.Biology.Epidemiology.NextGenerationMatrix.exists_re_pos_iff_one_lt_R0 hF hV]
  refine ⟨1, ?_, by norm_num⟩
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := fun _ : Fin 2 => (1 : ℂ)) ⟨?_, fun h => one_ne_zero (congr_fun h 0)⟩
  rw [Module.End.mem_eigenspace_iff]
  have ⟨hm00, hm01, hm10, hm11⟩ := migrationMatrix_adj2
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, F, V, hm00, hm01, hm10, hm11] <;>
    norm_num

/-- Positive nonzero test: two-patch SIS model with `β = 2`, `γ = 1`, `ν = 1`, `R₀ > 1`
has unique globally stable endemic equilibrium `(1/4, 1/4)`. -/
example :
    ∃ e : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      e = (fun _ => (1 / 4 : ℝ), fun _ => (1 / 4 : ℝ)) ∧
      Feasible e ∧ (∀ j, 0 < e.2 j) ∧
      field (fun _ => 2) (fun _ => 1) 1 adj2 e = 0 ∧
      ∀ z : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ),
        IsSolution (fun _ => 2) (fun _ => 1) 1 adj2 z →
          (z 0).2 ≠ 0 → Tendsto z atTop (𝓝 e) := by
  obtain ⟨e, hfeas, hpos, hzero, huniq, _, _, hattr⟩ :=
    exists_endemic_globallyStable (fun _ : Fin 2 => (2 : ℝ)) (fun _ => 1) 1 adj2
      (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num)
      adj2_symm adj2_irr R0_twoPatch_gt_one
  let e₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ => 1 / 4, fun _ => 1 / 4)
  have he₀_feas : Feasible e₀ := by
    refine ⟨fun _ => ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [e₀]; norm_num
  have he₀_ne : e₀.2 ≠ 0 := fun h => by
    have := congr_fun h 0; simp [e₀] at this
  have he₀_zero : field (fun _ => 2) (fun _ => 1) 1 adj2 e₀ = 0 := by
    ext i <;> fin_cases i <;> simp [field, e₀, adj2, Fin.sum_univ_two] <;> norm_num
  have heq : e = e₀ := (huniq e₀ he₀_feas he₀_ne he₀_zero).symm
  exact ⟨e, heq, hfeas, hpos, hzero, hattr⟩

/-- Genuine negative boundary test: dropping ONLY `1 < R₀` (here `β = 1/2`, `γ = 1`, `ν = 1`,
so `R₀ = 1/2 < 1`, while `hβ`, `hγ`, `hν`, `hsymm`, `hirr` all hold) makes a strictly positive
feasible endemic equilibrium impossible. -/
example :
    ¬ ∃ e : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      Feasible e ∧ (∀ j, 0 < e.2 j) ∧
      field (fun _ => 1 / 2) (fun _ => 1) 1 adj2 e = 0 := by
  rintro ⟨e, hfeas, hpos, hzero⟩
  have h0 := congr_fun (congr_arg Prod.snd hzero) 0
  have h1 := congr_fun (congr_arg Prod.snd hzero) 1
  simp only [field] at h0 h1
  have hsum :
      ((1 / 2 : ℝ) * e.1 0 * e.2 0 / (e.1 0 + e.2 0) - 1 * e.2 0) +
      ((1 / 2 : ℝ) * e.1 1 * e.2 1 / (e.1 1 + e.2 1) - 1 * e.2 1) = 0 := by
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [he0, Finset.sum_singleton] at h0
    rw [he1, Finset.sum_singleton] at h1
    have ha01 : adj2 0 1 = 1 := by simp [adj2]
    have ha10 : adj2 1 0 = 1 := by simp [adj2]
    rw [ha01, ha10] at h0 h1
    change _ = (0 : ℝ) at h0 h1
    linarith
  have hle0 : (1 / 2 : ℝ) * e.1 0 * e.2 0 / (e.1 0 + e.2 0) ≤ (1 / 2 : ℝ) * e.2 0 := by
    have hd : 0 < e.1 0 + e.2 0 := by linarith [(hfeas.1 0).1, hpos 0]
    rw [div_le_iff₀ hd]
    nlinarith [(hfeas.1 0).1, hpos 0]
  have hle1 : (1 / 2 : ℝ) * e.1 1 * e.2 1 / (e.1 1 + e.2 1) ≤ (1 / 2 : ℝ) * e.2 1 := by
    have hd : 0 < e.1 1 + e.2 1 := by linarith [(hfeas.1 1).1, hpos 1]
    rw [div_le_iff₀ hd]
    nlinarith [(hfeas.1 1).1, hpos 1]
  linarith [hpos 0, hpos 1]

end DomainsTest.Biology.Epidemiology.SISPatchGlobalStabilityComplete
