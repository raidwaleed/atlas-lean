/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.CrooksFluctuationTheoremComplete
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biophysics.CrooksFluctuationTheoremComplete`

Positive nonzero tests for `fluctuation_theorem` and `work_relation` on a 2-state (`Bool`)
system with nontrivial energies and nonzero path probabilities, plus a genuine negative
boundary test showing `fluctuation_theorem` fails when `heat_reverse` is violated while all
other `MicroReversible` hypotheses hold.
-/

open Finset
open WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted

namespace DomainsTest.Biology.Biophysics.CrooksFluctuationTheoremComplete

section PositiveTests

private noncomputable def E₀ : Bool → ℝ
  | false => 0
  | true => 1

private noncomputable def E₁ : Bool → ℝ
  | false => 0
  | true => 2

private noncomputable def Z₀ : ℝ := ∑ s : Bool, Real.exp (-(1 : ℝ) * E₀ s)
private noncomputable def Z₁ : ℝ := ∑ s : Bool, Real.exp (-(1 : ℝ) * E₁ s)

private noncomputable def ρF (s : Bool) : ℝ := Real.exp (-(1 : ℝ) * E₀ s) / Z₀
private noncomputable def ρR (s : Bool) : ℝ := Real.exp (-(1 : ℝ) * E₁ s) / Z₁

private def idMat : Fin 1 → Bool → Bool → ℝ :=
  fun _ s s' => if s = s' then 1 else 0

private lemma Z₀_pos : 0 < Z₀ := by
  unfold Z₀
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma Z₁_pos : 0 < Z₁ := by
  unfold Z₁
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma microRev_example :
    MicroReversible (σ := Bool) (n := 1) id 1 ρF ρR idMat idMat (fun _ => 0) (fun _ => 0) where
  bar_bar _ := rfl
  ρF_pos _ := div_pos (Real.exp_pos _) Z₀_pos
  ρR_pos _ := div_pos (Real.exp_pos _) Z₁_pos
  sum_ρF := by
    simp only [ρF, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ Z₀_pos.ne'
  sum_ρR := by
    simp only [ρR, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ Z₁_pos.ne'
  M_nonneg _ s s' := by simp only [idMat]; split_ifs <;> norm_num
  MR_nonneg _ s s' := by simp only [idMat]; split_ifs <;> norm_num
  sum_M _ s := by simp [idMat]
  sum_MR _ s := by simp [idMat]
  heat_reverse _ := by simp
  micro_rev x := by
    simp only [condPathProb, idMat, reversePath, id_eq, mul_zero, Real.exp_zero, one_mul,
      Fin.prod_univ_one]
    have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
    have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, h0, h1]
    by_cases h : x 0 = x 1
    · simp [h]
    · simp [h, Ne.symm h]

/-- Positive nonzero test for `fluctuation_theorem` on a 2-state system with identity transitions
and distinct canonical initial densities: the LHS at `ω = ω_F(const false)` is strictly positive
and equals `e^ω * RHS`. -/
example :
    let ω₀ := entropyProduction (σ := Bool) (n := 1) id ρF ρR 1 (fun _ => 0) (fun _ => false)
    0 < ∑ x ∈ univ.filter (fun x =>
          entropyProduction (σ := Bool) (n := 1) id ρF ρR 1 (fun _ => 0) x = ω₀),
          pathProb ρF idMat x ∧
      ∑ x ∈ univ.filter (fun x =>
          entropyProduction (σ := Bool) (n := 1) id ρF ρR 1 (fun _ => 0) x = ω₀),
          pathProb ρF idMat x =
        Real.exp ω₀ *
          ∑ y ∈ univ.filter (fun y =>
            entropyProduction (σ := Bool) (n := 1) id ρR ρF 1 (fun _ => 0) y = -ω₀),
            pathProb ρR idMat y := by
  intro ω₀
  refine ⟨?_, fluctuation_theorem id 1 ρF ρR idMat idMat _ _ microRev_example ω₀⟩
  have hmem : (fun _ : Fin 2 => false) ∈
      univ.filter (fun x =>
        entropyProduction (σ := Bool) (n := 1) id ρF ρR 1 (fun _ => 0) x = ω₀) := by
    simp [ω₀]
  have hpos : 0 < pathProb ρF idMat (fun _ : Fin 2 => false) := by
    simp only [pathProb, condPathProb, idMat, Fin.prod_univ_one, ↓reduceIte, mul_one]
    exact microRev_example.ρF_pos false
  have hnonneg : ∀ x : Path Bool 1, 0 ≤ pathProb ρF idMat x := fun x => by
    apply mul_nonneg (microRev_example.ρF_pos _).le
    exact Finset.prod_nonneg (fun i _ => microRev_example.M_nonneg i _ _)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun x _ => hnonneg x) hmem)

/-- Positive nonzero test for `work_relation` on the same 2-state system, verifying both parts of
the theorem and that the free-energy exponential `e^{-β ΔF}` is strictly positive. -/
example :
    0 < Real.exp (-(1 : ℝ) * (-(1 : ℝ)⁻¹ * Real.log Z₁ + (1 : ℝ)⁻¹ * Real.log Z₀)) ∧
      (∀ x : Path Bool 1,
        entropyProduction (σ := Bool) (n := 1) id ρF ρR 1 (fun _ => 0) x =
          (1 : ℝ) * ((E₁ (x (Fin.last 1)) - E₀ (x 0) - 0) -
            (-(1 : ℝ)⁻¹ * Real.log Z₁ + (1 : ℝ)⁻¹ * Real.log Z₀))) ∧
      ∑ x : Path Bool 1,
          pathProb ρF idMat x * Real.exp (-(1 : ℝ) * (E₁ (x (Fin.last 1)) - E₀ (x 0) - 0)) =
        Real.exp (-(1 : ℝ) * (-(1 : ℝ)⁻¹ * Real.log Z₁ + (1 : ℝ)⁻¹ * Real.log Z₀)) := by
  have hw := work_relation id 1 one_pos ρF ρR idMat idMat (fun _ => 0) (fun _ => 0)
    microRev_example E₀ E₁ (fun _ => rfl) (fun _ => rfl)
  exact ⟨Real.exp_pos _, hw.1, hw.2⟩

end PositiveTests

section NegativeBoundaryTest

/-- Genuine negative boundary test: take `σ = Unit`, `n = 0`, `bar = id`, `β = 1`, `ρF = ρR = 1`,
`QF = 0`, and `QR = 1`. Every `MicroReversible` field holds (`micro_rev` holds since
`condPathProb M x = 1 = e^0 * 1`) EXCEPT `heat_reverse` (`QR (rev x) = 1 ≠ 0 = -QF x`), and
`fluctuation_theorem` at `ω = 0` fails (`LHS = 1 ≠ e^0 * 0 = 0 = RHS`). -/
example :
    let bar : Unit → Unit := id
    let ρ : Unit → ℝ := fun _ => 1
    let M : Fin 0 → Unit → Unit → ℝ := fun i => Fin.elim0 i
    let QF : Path Unit 0 → ℝ := fun _ => 0
    let QR : Path Unit 0 → ℝ := fun _ => 1
    (∀ s, bar (bar s) = s) ∧
    (∀ s, 0 < ρ s) ∧
    (∑ s : Unit, ρ s = 1) ∧
    (∀ x, condPathProb M x = Real.exp (-(1 : ℝ) * QF x) * condPathProb M (reversePath bar x)) ∧
    ¬ (∀ x, QR (reversePath bar x) = -QF x) ∧
    ∑ x ∈ univ.filter (fun x => entropyProduction bar ρ ρ 1 QF x = 0), pathProb ρ M x ≠
      Real.exp 0 *
        ∑ y ∈ univ.filter (fun y => entropyProduction bar ρ ρ 1 QR y = -0), pathProb ρ M y := by
  intro bar ρ M QF QR
  refine ⟨fun _ => rfl, fun _ => one_pos, by simp [ρ], ?_, ?_, ?_⟩
  · intro x
    simp [condPathProb, QF]
  · intro h
    have h0 := h (fun _ => ())
    simp [QF, QR] at h0
  · have hL : ∑ x ∈ univ.filter (fun x => entropyProduction bar ρ ρ 1 QF x = 0),
        pathProb ρ M x = 1 := by
      simp [entropyProduction, pathProb, condPathProb, ρ, QF]
    have hR : ∑ y ∈ univ.filter (fun y => entropyProduction bar ρ ρ 1 QR y = -0),
        pathProb ρ M y = 0 := by
      have hemp : univ.filter (fun y : Path Unit 0 =>
          entropyProduction bar ρ ρ 1 QR y = -0) = ∅ := by
        ext y
        simp [entropyProduction, ρ, QR]
      rw [hemp, Finset.sum_empty]
    rw [hL, hR]
    norm_num

end NegativeBoundaryTest

end DomainsTest.Biology.Biophysics.CrooksFluctuationTheoremComplete
