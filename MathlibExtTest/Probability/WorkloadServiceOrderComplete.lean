/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WorkloadServiceOrderComplete

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Tests for `MathlibExt.Probability.WorkloadServiceOrderComplete` -/

open Filter MeasureTheory ProbabilityTheory
open WantedExt.Probability.WorkloadServiceOrder

namespace MathlibExtTest.Probability.WorkloadServiceOrderComplete

private lemma busy_integral_max_sub {c s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ u in s..t, (if 0 < (if u < 0 then (0 : ℝ) else max 0 (c - u)) then (1 : ℝ) else 0)) =
      max 0 (c - s) - max 0 (c - t) := by
  have h1 : ∀ u ∈ Set.uIcc s t,
      (if 0 < (if u < 0 then (0 : ℝ) else max 0 (c - u)) then (1 : ℝ) else 0) =
        (if u < c then (1 : ℝ) else 0) := by
    intro u hu
    rw [Set.uIcc_of_le hst] at hu
    have hu_nn : ¬ u < 0 := not_lt.mpr (le_trans hs hu.1)
    rw [ite_eq_right hu_nn]
    by_cases huc : u < c
    · rw [ite_eq_left huc, ite_eq_left (lt_max_of_lt_right (sub_pos.mpr huc))]
    · rw [ite_eq_right huc,
        ite_eq_right (not_lt.mpr (max_le le_rfl (sub_nonpos.mpr (not_lt.mp huc))))]
  rw [intervalIntegral.integral_congr h1]
  by_cases hsc : s ≤ c
  · by_cases htc : t ≤ c
    · have hcongr : (∫ u in s..t, (if u < c then (1 : ℝ) else 0)) = ∫ _u in s..t, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ u ∂volume, u ≠ c := by rw [ae_iff]; simp
        filter_upwards [hne] with u huc hu
        rw [Set.uIoc_of_le hst] at hu
        exact ite_eq_left (lt_of_le_of_ne (le_trans hu.2 htc) huc)
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        max_eq_right (sub_nonneg.mpr hsc), max_eq_right (sub_nonneg.mpr htc)]
      ring
    · push Not at htc
      have hint1 : IntervalIntegrable (fun u : ℝ => if u < c then (1 : ℝ) else 0) volume s c := by
        refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
          (Measurable.ite (measurableSet_lt measurable_id measurable_const)
            measurable_const measurable_const).aestronglyMeasurable ?_
        filter_upwards with u; split_ifs <;> norm_num
      have hint2 : IntervalIntegrable (fun u : ℝ => if u < c then (1 : ℝ) else 0) volume c t := by
        refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
          (Measurable.ite (measurableSet_lt measurable_id measurable_const)
            measurable_const measurable_const).aestronglyMeasurable ?_
        filter_upwards with u; split_ifs <;> norm_num
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hleft : (∫ u in s..c, (if u < c then (1 : ℝ) else 0)) = c - s := by
        have hcongr : (∫ u in s..c, (if u < c then (1 : ℝ) else 0)) = ∫ _u in s..c, (1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ u ∂volume, u ≠ c := by rw [ae_iff]; simp
          filter_upwards [hne] with u huc hu
          rw [Set.uIoc_of_le hsc] at hu
          exact ite_eq_left (lt_of_le_of_ne hu.2 huc)
        rw [hcongr]; simp
      have hright : (∫ u in c..t, (if u < c then (1 : ℝ) else 0)) = 0 := by
        have hcongr : ∀ u ∈ Set.uIcc c t, (if u < c then (1 : ℝ) else 0) = 0 := by
          intro u hu
          rw [Set.uIcc_of_le htc.le] at hu
          exact ite_eq_right (not_lt.mpr hu.1)
        rw [intervalIntegral.integral_congr hcongr]; simp
      rw [hleft, hright, add_zero, max_eq_right (sub_nonneg.mpr hsc),
        max_eq_left (sub_nonpos.mpr htc.le), sub_zero]
  · push Not at hsc
    have hcongr : ∀ u ∈ Set.uIcc s t, (if u < c then (1 : ℝ) else 0) = 0 := by
      intro u hu
      rw [Set.uIcc_of_le hst] at hu
      exact ite_eq_right (not_lt.mpr (le_trans hsc.le hu.1))
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero,
      max_eq_left (sub_nonpos.mpr hsc.le),
      max_eq_left (sub_nonpos.mpr (le_trans hsc.le hst)), sub_zero]

/-- Positive nonzero test: two distinct work-conserving disciplines (FIFO vs. LIFO) for two
simultaneous customers at `t = 0` with service requirements `b = ![1, 2]` (total workload `3`)
have different individual remaining requirements at `t = 1` (`0 ≠ 1`), yet
`workloadIndependentOfServiceOrder` yields identical total workload `2` at `t = 1`, exact
arrival-free drainage `max 0 (3 - 2) = 1` at `t = 2`, and identical busy periods. -/
theorem test_workload_service_order_positive :
    let r₀ : Fin 2 → ℝ → ℝ := fun i t =>
      if t < 0 then 0
      else if i = 0 then max 0 (1 - t)
      else if t ≤ 1 then 2 else max 0 (3 - t)
    let r₁ : Fin 2 → ℝ → ℝ := fun i t =>
      if t < 0 then 0
      else if i = 0 then (if t ≤ 2 then 1 else max 0 (3 - t))
      else max 0 (2 - t)
    let R : Fin 2 → Unit → Fin 2 → ℝ → ℝ := fun k _ => if k = 0 then r₀ else r₁
    r₀ 0 1 ≠ r₁ 0 1 ∧
    (∀ t : ℝ, 0 ≤ t → workload (R 0 ()) t = workload (R 1 ()) t) ∧
    workload (R 0 ()) 2 = max 0 (workload (R 0 ()) 0 - 2) ∧
    connectedComponentIn (busyTimes (R 0 ())) 1 =
      connectedComponentIn (busyTimes (R 1 ())) 1 := by
  let a : Unit → Fin 2 → ℝ := fun _ _ => 0
  let b : Unit → Fin 2 → ℝ := fun _ i => if i = 0 then 1 else 2
  let r₀ : Fin 2 → ℝ → ℝ := fun i t =>
    if t < 0 then 0
    else if i = 0 then max 0 (1 - t)
    else if t ≤ 1 then 2 else max 0 (3 - t)
  let r₁ : Fin 2 → ℝ → ℝ := fun i t =>
    if t < 0 then 0
    else if i = 0 then (if t ≤ 2 then 1 else max 0 (3 - t))
    else max 0 (2 - t)
  let R : Fin 2 → Unit → Fin 2 → ℝ → ℝ := fun k _ => if k = 0 then r₀ else r₁
  have hW₀ : ∀ t : ℝ, workload r₀ t = if t < 0 then 0 else max 0 (3 - t) := by
    intro t
    simp only [workload, tsum_fintype, Fin.sum_univ_two, r₀]
    split_ifs <;> simp_all [max_def]
    split_ifs <;> linarith
  have hW₁ : ∀ t : ℝ, workload r₁ t = if t < 0 then 0 else max 0 (3 - t) := by
    intro t
    simp only [workload, tsum_fintype, Fin.sum_univ_two, r₁]
    split_ifs <;> simp_all [max_def]
    split_ifs <;> linarith
  have hmeas : Measurable (fun t : ℝ => if t < 0 then (0 : ℝ) else max 0 (3 - t)) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (measurable_const.max (measurable_const.sub measurable_id))
  have hwork : ∀ k ω, IsWorkConserving (a ω) (b ω) (R k ω) := by
    intro k _
    fin_cases k
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro i t
        change 0 ≤ r₀ i t ∧ r₀ i t ≤ b () i ∧ (t < a () i → r₀ i t = 0)
        by_cases hi : i = 0
        · subst hi
          dsimp only [r₀, a, b]
          simp only [↓reduceIte]
          split_ifs with ht
          · exact ⟨le_rfl, by norm_num, fun _ => rfl⟩
          · have ht0 : 0 ≤ t := not_lt.mp ht
            exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith), fun h => by linarith⟩
        · dsimp only [r₀, a, b]
          simp only [hi, ↓reduceIte]
          split_ifs with ht h1
          · exact ⟨le_rfl, by norm_num, fun _ => rfl⟩
          · exact ⟨by norm_num, le_rfl, fun h => by linarith⟩
          · exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith), fun h => by linarith⟩
      · intro i s t hs hst
        change r₀ i t ≤ r₀ i s
        have hs0 : 0 ≤ s := hs
        have ht0 : 0 ≤ t := le_trans hs0 hst
        by_cases hi : i = 0
        · subst hi
          dsimp only [r₀]
          rw [ite_eq_right (not_lt.mpr ht0), ite_eq_right (not_lt.mpr hs0)]
          simp only [↓reduceIte]
          exact max_le_max_left 0 (by linarith)
        · dsimp only [r₀]
          rw [ite_eq_right (not_lt.mpr ht0), ite_eq_right (not_lt.mpr hs0)]
          simp only [hi, ↓reduceIte]
          split_ifs with h1 h2
          · exact le_rfl
          · linarith
          · exact max_le (by norm_num) (by linarith)
          · exact max_le_max_left 0 (by linarith)
      · change Measurable (workload r₀)
        have : workload r₀ = fun t => if t < 0 then 0 else max 0 (3 - t) := funext hW₀
        rw [this]; exact hmeas
      · intro s t hs hst
        change workload r₀ t = workload r₀ s + arrivalWork (a ()) (b ()) s t -
          ∫ u in s..t, (if 0 < workload r₀ u then (1 : ℝ) else 0)
        have harr0 : arrivalWork (a ()) (b ()) s t = 0 := by
          unfold arrivalWork
          have : ∀ i : Fin 2, (if s < a () i ∧ a () i ≤ t then b () i else 0) = 0 := fun i =>
            ite_eq_right (fun h => by linarith [h.1])
          simp [this]
        have hfn : (fun u => if 0 < workload r₀ u then (1 : ℝ) else 0) =
            fun u => if 0 < (if u < 0 then (0 : ℝ) else max 0 (3 - u)) then (1 : ℝ) else 0 := by
          funext u; rw [hW₀]
        rw [harr0, add_zero, hfn, busy_integral_max_sub hs hst, hW₀, hW₀,
          ite_eq_right (not_lt.mpr hs), ite_eq_right (not_lt.mpr (le_trans hs hst))]
        ring
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro i t
        change 0 ≤ r₁ i t ∧ r₁ i t ≤ b () i ∧ (t < a () i → r₁ i t = 0)
        by_cases hi : i = 0
        · subst hi
          dsimp only [r₁, a, b]
          simp only [↓reduceIte]
          split_ifs with ht h2
          · exact ⟨le_rfl, by norm_num, fun _ => rfl⟩
          · exact ⟨by norm_num, le_rfl, fun h => by linarith⟩
          · exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith), fun h => by linarith⟩
        · dsimp only [r₁, a, b]
          simp only [hi, ↓reduceIte]
          split_ifs with ht
          · exact ⟨le_rfl, by norm_num, fun _ => rfl⟩
          · have ht0 : 0 ≤ t := not_lt.mp ht
            exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith), fun h => by linarith⟩
      · intro i s t hs hst
        change r₁ i t ≤ r₁ i s
        have hs0 : 0 ≤ s := hs
        have ht0 : 0 ≤ t := le_trans hs0 hst
        by_cases hi : i = 0
        · subst hi
          dsimp only [r₁]
          rw [ite_eq_right (not_lt.mpr ht0), ite_eq_right (not_lt.mpr hs0)]
          simp only [↓reduceIte]
          split_ifs with h1 h2
          · exact le_rfl
          · linarith
          · exact max_le (by norm_num) (by linarith)
          · exact max_le_max_left 0 (by linarith)
        · dsimp only [r₁]
          rw [ite_eq_right (not_lt.mpr ht0), ite_eq_right (not_lt.mpr hs0)]
          simp only [hi, ↓reduceIte]
          exact max_le_max_left 0 (by linarith)
      · change Measurable (workload r₁)
        have : workload r₁ = fun t => if t < 0 then 0 else max 0 (3 - t) := funext hW₁
        rw [this]; exact hmeas
      · intro s t hs hst
        change workload r₁ t = workload r₁ s + arrivalWork (a ()) (b ()) s t -
          ∫ u in s..t, (if 0 < workload r₁ u then (1 : ℝ) else 0)
        have harr0 : arrivalWork (a ()) (b ()) s t = 0 := by
          unfold arrivalWork
          have : ∀ i : Fin 2, (if s < a () i ∧ a () i ≤ t then b () i else 0) = 0 := fun i =>
            ite_eq_right (fun h => by linarith [h.1])
          simp [this]
        have hfn : (fun u => if 0 < workload r₁ u then (1 : ℝ) else 0) =
            fun u => if 0 < (if u < 0 then (0 : ℝ) else max 0 (3 - u)) then (1 : ℝ) else 0 := by
          funext u; rw [hW₁]
        rw [harr0, add_zero, hfn, busy_integral_max_sub hs hst, hW₁, hW₁,
          ite_eq_right (not_lt.mpr hs), ite_eq_right (not_lt.mpr (le_trans hs hst))]
        ring
  have hmain := workloadIndependentOfServiceOrder (Measure.dirac ()) a b R
    (fun _ _ _ => Set.toFinite _) (fun _ i => by fin_cases i <;> norm_num [b]) hwork
    (fun _ => by simp only [R, ↓reduceIte, one_ne_zero]; rw [hW₀, hW₁])
  rcases hmain.1 () with ⟨heq, _, hmax, hbusy⟩
  refine ⟨?_, heq, ?_, hbusy 1⟩
  · norm_num [r₀, r₁]
  · have h := hmax 0 0 2 le_rfl (by norm_num) (fun i hi => by linarith [hi.1])
    rw [sub_zero] at h
    exact h

/-- Genuine negative boundary test: dropping ONLY `hinitial` (two work-conserving trajectories
for the same customer `a = 0, b = 2` starting at different time-zero workloads `2` vs. `1`)
satisfies `harrivals`, `hservice`, and `hwork`, yet refutes pathwise workload equality. -/
theorem test_workload_service_order_negative_no_initial :
    let a : Unit → Fin 1 → ℝ := fun _ _ => 0
    let b : Unit → Fin 1 → ℝ := fun _ _ => 2
    let R : Fin 2 → Unit → Fin 1 → ℝ → ℝ := fun k _ _ t =>
      if t < 0 then 0 else max 0 ((if k = 0 then (2 : ℝ) else 1) - t)
    (∀ k ω, IsWorkConserving (a ω) (b ω) (R k ω)) ∧
    ¬ (∀ t : ℝ, 0 ≤ t → workload (R 0 ()) t = workload (R 1 ()) t) := by
  let a : Unit → Fin 1 → ℝ := fun _ _ => 0
  let b : Unit → Fin 1 → ℝ := fun _ _ => 2
  let R : Fin 2 → Unit → Fin 1 → ℝ → ℝ := fun k _ _ t =>
    if t < 0 then 0 else max 0 ((if k = 0 then (2 : ℝ) else 1) - t)
  constructor
  · intro k _
    have hW : ∀ t : ℝ, workload (R k ()) t =
        if t < 0 then 0 else max 0 ((if k = 0 then (2 : ℝ) else 1) - t) := by
      intro t; simp [workload, tsum_fintype, R]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t
      dsimp only [R, a, b]
      split_ifs with ht hk
      · exact ⟨le_rfl, by norm_num, fun _ => rfl⟩
      · have ht0 : 0 ≤ t := not_lt.mp ht
        exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith), fun h => by linarith⟩
      · have ht0 : 0 ≤ t := not_lt.mp ht
        exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith), fun h => by linarith⟩
    · intro i s t hs hst
      have hs0 : 0 ≤ s := hs
      have ht0 : 0 ≤ t := le_trans hs0 hst
      dsimp only [R]
      rw [ite_eq_right (not_lt.mpr ht0), ite_eq_right (not_lt.mpr hs0)]
      exact max_le_max_left 0 (by linarith)
    · rw [show workload (R k ()) = _ from funext hW]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (measurable_const.max (measurable_const.sub measurable_id))
    · intro s t hs hst
      have harr0 : arrivalWork (a ()) (b ()) s t = 0 := by
        unfold arrivalWork
        have : ∀ i : Fin 1, (if s < a () i ∧ a () i ≤ t then b () i else 0) = 0 := fun i =>
          ite_eq_right (fun h => by linarith [h.1])
        simp [this]
      have hfn : (fun u => if 0 < workload (R k ()) u then (1 : ℝ) else 0) =
          fun u => if 0 < (if u < 0 then (0 : ℝ)
            else max 0 ((if k = 0 then (2 : ℝ) else 1) - u)) then (1 : ℝ) else 0 := by
        funext u; rw [hW]
      rw [harr0, add_zero, hfn, busy_integral_max_sub hs hst, hW, hW,
        ite_eq_right (not_lt.mpr hs), ite_eq_right (not_lt.mpr (le_trans hs hst))]
      ring
  · intro h
    have h0 := h 0 le_rfl
    simp [workload, tsum_fintype] at h0

end MathlibExtTest.Probability.WorkloadServiceOrderComplete
