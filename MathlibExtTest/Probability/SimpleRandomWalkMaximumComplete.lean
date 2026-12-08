/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SimpleRandomWalkMaximumComplete
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.Probability.SimpleRandomWalkMaximumComplete` -/

open MeasureTheory ProbabilityTheory ProbabilityTheory.SimpleRandomWalkMaximum

namespace MathlibExtTest.Probability.SimpleRandomWalkMaximumComplete

private noncomputable def fairCoin : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

private instance : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  simp [fairCoin]
  exact ENNReal.inv_two_add_inv_two

/-- Positive nonzero test: for an i.i.d. fair `±1` random walk on `ℕ → Bool` equipped with the
infinite product measure, the probability of returning to `0` at time `n = 2` is `2 / 4 = 1 / 2`,
matching the two admissible return paths `![0, 1, 0]` and `![0, -1, 0]`. -/
example :
    let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => fairCoin)
    let X : ℕ → (ℕ → Bool) → ℤ := fun i ω => if ω i then 1 else -1
    let A : Set (Fin 3 → ℤ) := {p | p 2 = 0}
    μ {ω | positionPath X 2 ω ∈ A} = 1 / 2 := by
  intro μ X A
  have hMeas : ∀ i, Measurable (X i) := fun i =>
    (measurable_of_finite fun b : Bool => if b then (1 : ℤ) else -1).comp (measurable_pi_apply i)
  have hIndep : iIndepFun X μ := by
    have hcoord : iIndepFun (fun (i : ℕ) (ω : ℕ → Bool) => ω i) μ :=
      (iIndepFun_iff_map_fun_eq_infinitePi_map₀ measurable_id.aemeasurable).mpr (by
        simp [μ, Measure.infinitePi_map_eval])
    exact hcoord.comp (fun _ b => if b then (1 : ℤ) else -1) (fun _ => measurable_of_finite _)
  have hSteps : ∀ i, ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1 := fun i =>
    Filter.Eventually.of_forall fun ω => by cases ω i <;> simp [X]
  have hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2 := by
    intro i
    have hmap : μ.map (fun ω : ℕ → Bool => ω i) = fairCoin :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ => fairCoin) i
    have h1 : {ω : ℕ → Bool | X i ω = 1} = (fun ω : ℕ → Bool => ω i) ⁻¹' {true} := by
      ext ω; cases h : ω i <;> simp [X, h]
    have h2 : {ω : ℕ → Bool | X i ω = -1} = (fun ω : ℕ → Bool => ω i) ⁻¹' {false} := by
      ext ω; cases h : ω i <;> simp [X, h]
    constructor
    · rw [h1, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton true), hmap]
      simp [fairCoin]
    · rw [h2, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton false), hmap]
      simp [fairCoin]
  rw [finite_path_counting μ X hMeas hIndep hSteps hFair 2 A]
  have hset : admissiblePaths 2 ∩ A = {![0, 1, 0], ![0, -1, 0]} := by
    ext p
    simp only [Set.mem_inter_iff, admissiblePaths, Set.mem_ofPred_eq, A, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hp0, hsteps⟩, hp2⟩
      have h0 : p 1 - p 0 = 1 ∨ p 1 - p 0 = -1 := hsteps 0
      have h1 : p 2 - p 1 = 1 ∨ p 2 - p 1 = -1 := hsteps 1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · omega
      · left; ext k; fin_cases k <;> simp <;> omega
      · right; ext k; fin_cases k <;> simp <;> omega
      · omega
    · rintro (rfl | rfl)
      · refine ⟨⟨rfl, fun i => ?_⟩, rfl⟩
        fin_cases i <;> simp
      · refine ⟨⟨rfl, fun i => ?_⟩, rfl⟩
        fin_cases i <;> simp
  have hne : (![0, 1, 0] : Fin 3 → ℤ) ≠ ![0, -1, 0] := by
    intro h
    have := congrFun h 1
    norm_num at this
  have hcard : (admissiblePaths 2 ∩ A).ncard = 2 := by
    rw [hset, Set.ncard_pair hne]
  rw [hcard]
  norm_num [ENNReal.div_eq_inv_mul]
  rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
    (Or.inl (by norm_num)), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    mul_one]

/-- Negative boundary test: dropping ONLY `hIndep` by taking perfectly correlated fair `±1` steps
`X i ω = if ω then 1 else -1` on `Bool` (all other hypotheses `IsProbabilityMeasure`, `hMeas`,
`hSteps`, `hFair` hold) gives `μ {ω | positionPath X 2 ω ∈ {![0, 1, 2]}} = 1 / 2 ≠ 1 / 4`. -/
example :
    let X : ℕ → Bool → ℤ := fun _ ω => if ω then 1 else -1
    let A : Set (Fin 3 → ℤ) := {![0, 1, 2]}
    (∀ i, Measurable (X i)) ∧
    (∀ i, ∀ᵐ ω ∂fairCoin, X i ω = 1 ∨ X i ω = -1) ∧
    (∀ i, fairCoin {ω | X i ω = 1} = 1 / 2 ∧ fairCoin {ω | X i ω = -1} = 1 / 2) ∧
    fairCoin {ω | positionPath X 2 ω ∈ A} ≠
      ((admissiblePaths 2 ∩ A).ncard : ENNReal) / (2 : ENNReal) ^ 2 := by
  intro X A
  have hMeas : ∀ i, Measurable (X i) := fun _ => measurable_of_finite _
  have hSteps : ∀ i, ∀ᵐ ω ∂fairCoin, X i ω = 1 ∨ X i ω = -1 := fun _ =>
    Filter.Eventually.of_forall fun ω => by cases ω <;> simp [X]
  have hFair : ∀ i, fairCoin {ω | X i ω = 1} = 1 / 2 ∧ fairCoin {ω | X i ω = -1} = 1 / 2 := by
    intro i
    have h1 : {ω : Bool | X i ω = 1} = {true} := by ext ω; cases ω <;> simp [X]
    have h2 : {ω : Bool | X i ω = -1} = {false} := by ext ω; cases ω <;> simp [X]
    exact ⟨by rw [h1]; simp [fairCoin], by rw [h2]; simp [fairCoin]⟩
  refine ⟨hMeas, hSteps, hFair, ?_⟩
  have hlhs : fairCoin {ω | positionPath X 2 ω ∈ A} = 1 / 2 := by
    have hset : {ω : Bool | positionPath X 2 ω ∈ A} = {true} := by
      ext ω
      cases ω
      · simp only [Set.mem_ofPred_eq, A, Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
        intro h
        have := congrFun h 1
        simp [positionPath, walkPosition, X] at this
      · simp only [Set.mem_ofPred_eq, A, Set.mem_singleton_iff, iff_true]
        ext k
        fin_cases k <;> simp [positionPath, walkPosition, X]
    rw [hset]
    simp [fairCoin]
  have hcard : (admissiblePaths 2 ∩ A).ncard = 1 := by
    have hmem : (![0, 1, 2] : Fin 3 → ℤ) ∈ admissiblePaths 2 := by
      refine ⟨rfl, fun i => ?_⟩
      fin_cases i <;> simp
    have hset : admissiblePaths 2 ∩ A = {![0, 1, 2]} := by
      ext p
      simp [A, hmem]
    rw [hset, Set.ncard_singleton]
  rw [hlhs, hcard]
  intro hEq
  have h2 := congrArg ENNReal.toReal hEq
  norm_num at h2

end MathlibExtTest.Probability.SimpleRandomWalkMaximumComplete
