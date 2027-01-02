/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PathSpaceLargeDeviations

/-!
# Tests for path-space large deviations of growth–mutation–selection chains

Two genotypes with growth factors `2` and `3` mutate into each other at rate `m = 10⁻⁶`, starting
from equal frequencies, with population sizes `2, 4, 6, …`. All hypotheses of the theorem hold for
this chain. The tests compute the mean map, check that the mean step has cost zero while staying at
equal frequencies has positive cost, and read off the limits of the scaled log probabilities of the
two corresponding thin tubes. At the growth histogram the zeroth and first-order terms of the cost
both vanish, so the cost is `O(m²)` there.
-/

namespace DomainsTest.Biology.PathSpaceLargeDeviations

open Filter Topology MeasureTheory
open MathlibExt.InformationTheory.MethodOfTypes
open WantedExt.Biology.PathSpaceLargeDeviationsWanted

private noncomputable def F : Fin 2 → ℝ := ![2, 3]

private noncomputable def q : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]

private noncomputable def H : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private noncomputable def m : ℝ := (10 : ℝ) ^ (-6 : ℤ)

private lemma m_pos : 0 < m := by unfold m; positivity

private lemma F_gt (j : Fin 2) : 1 < F j := by fin_cases j <;> norm_num [F]

private lemma F_strictMono : StrictMono F := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [F]

private lemma q_nonneg (j k : Fin 2) : 0 ≤ q j k := by
  fin_cases j <;> fin_cases k <;> simp [q]

private lemma q_row (j : Fin 2) : ∑ k, q j k = 1 := by fin_cases j <;> simp [q]

private lemma q_diag (j : Fin 2) : q j j = 0 := by fin_cases j <;> simp [q]

private lemma mem_histograms {G : Fin 2 → ℝ} (h0 : ∀ j, 0 ≤ G j) (h1 : ∑ j, G j = 1) :
    G ∈ histograms 2 := by
  refine ⟨⟨Finsupp.equivFunOnFinite.symm G, fun j => h0 j, ?_⟩, rfl⟩
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact h1

private lemma H_interior : interiorHistogram H := by
  have h : ∀ j, 0 < H j := fun j => by fin_cases j <;> norm_num [H]
  exact ⟨mem_histograms (fun j => (h j).le) (by norm_num [H]), h⟩

/-- The main theorem at this chain, for which all of its hypotheses hold. -/
local notation "ldp" => daily_growth_mutation_selection_path_ldp 2 le_rfl F q F_gt F_strictMono
  q_nonneg q_row q_diag

/-- The mean map at equal frequencies: growth gives `2 / 5`, and mutation adds `m / 5`. -/
private lemma meanMap_zero : meanMap F q m H 0 = 2 / 5 + m / 5 := by
  simp only [meanMap, afterMutation, growthTotal, Fin.sum_univ_two, F, q, H]
  norm_num
  ring

private lemma meanMap_ne : H ≠ meanMap F q m H := by
  intro h
  have h1 := congrFun h 0
  rw [meanMap_zero] at h1
  norm_num [H, m] at h1

/-- Staying at equal frequencies is a rare event with a positive cost. -/
private lemma cost_stay_pos : 0 < oneStepCost F q m H H := by
  obtain ⟨h1, h2⟩ := ldp.1 m m_pos le_rfl H H H_interior H_interior
  exact lt_of_le_of_ne h1 fun h => meanMap_ne (h2.1 h.symm)

private def sizes (n : ℕ) : ℕ := 2 * (n + 1)

private lemma sizes_pos (n : ℕ) : 0 < sizes n := by unfold sizes; omega

private lemma tendsto_sizes : Tendsto sizes atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ 2 * (n + 1) by omega) tendsto_id

/-- Equal frequencies are realized by a sample at every even population size. -/
private lemma exists_sample (n : ℕ) : ∃ x : Fin (sizes n) → Fin 2, empirical (seqType x) = H := by
  obtain ⟨x, hx⟩ := exists_seqType_eq (α := Fin 2) (n := sizes n)
    ⟨Multiset.replicate (n + 1) 0 + Multiset.replicate (n + 1) 1, by
      simp only [Multiset.card_add, Multiset.card_replicate, sizes]
      omega⟩
  refine ⟨x, ?_⟩
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hx]
  ext j
  fin_cases j <;> simp [empirical, sizes, H, Multiset.count_replicate] <;> field_simp

/-- The one-step path that stays at equal frequencies. -/
private noncomputable def stay : Fin (1 + 1) → Fin 2 → ℝ := fun _ => H

private lemma action_stay : pathAction (oneStepCost F q m) stay = oneStepCost F q m H H := by
  simp [pathAction, stay]

-- The thin tube around `stay` has probability `exp (-N * C)` at exponential scale, with `C > 0`.
example : ∃ C : ℝ, 0 < C ∧ Tendsto (fun n => scaledLog (sizes n)
    (pathProb F q m H 1 (sizes n) (tube stay (1 / sizes n)))) atTop (𝓝 ((-C : ℝ) : EReal)) := by
  refine ⟨oneStepCost F q m H H, cost_stay_pos, ?_⟩
  have h := (ldp.2.2.2.2 m 1 stay sizes m_pos le_rfl (fun _ => H_interior) sizes_pos tendsto_sizes
    exists_sample).2.1
  rwa [action_stay] at h

-- The scaled log probability of the thin tube around the mean trajectory tends to zero.
example : Tendsto (fun n => scaledLog (sizes n) (pathProb F q m H 3 (sizes n)
    (tube (meanPath F q m H) (1 / sizes n)))) atTop (𝓝 0) := by
  have h1 := ldp.2.2.2.2 m 3 (fun _ => H) sizes m_pos le_rfl (fun _ => H_interior) sizes_pos
    tendsto_sizes exists_sample
  have h2 := (ldp.2.2.2.2 m 3 (meanPath F q m H) sizes m_pos le_rfl h1.2.2.1 sizes_pos
    tendsto_sizes exists_sample).2.1
  rw [h1.2.2.2.1, neg_zero, EReal.coe_zero] at h2
  exact h2

-- With both endpoints prescribed a one-step path has no competitor, so `stay` is most likely.
example : mostLikely F q m sizes stay := by
  refine (ldp.2.2.2.2 m 1 stay sizes m_pos le_rfl (fun _ => H_interior) sizes_pos tendsto_sizes
    exists_sample).2.2.2.2.2.2 fun p hp => ?_
  have h : p = stay := by
    ext t : 1
    fin_cases t
    · exact hp.2.1
    · exact hp.2.2
  rw [h]
  exact le_refl (pathAction (oneStepCost F q m) stay)

-- The conditional mean of the first genotype tends to the computed value of the mean map.
example : Tendsto (fun N : ℕ => conditionalMean F q m N H 0) atTop (𝓝 (2 / 5 + m / 5)) := by
  rw [← meanMap_zero]
  exact tendsto_pi_nhds.1 (ldp.2.2.2.1 m m_pos le_rfl H H_interior) 0

private lemma growth_eq : growth F H = ![2 / 5, 3 / 5] := by
  ext j
  fin_cases j <;> norm_num [growth, growthTotal, Fin.sum_univ_two, F, H]

private lemma growth_interior : interiorHistogram (growth F H) := by
  have h : ∀ j, 0 < growth F H j := fun j => by
    rw [growth_eq]
    fin_cases j <;> norm_num
  refine ⟨mem_histograms (fun j => (h j).le) ?_, h⟩
  rw [growth_eq]
  norm_num [Fin.sum_univ_two]

-- At the growth histogram the cost without mutation and the first-order term both vanish.
example : (fun m' => oneStepCost F q m' H (growth F H)) =O[𝓝[>] 0] fun m' : ℝ => m' ^ 2 := by
  have h := ldp.2.2.1 H (growth F H) H_interior growth_interior
  have h1 : selectionCost (growth F H) (growth F H) = 0 := by
    have : SigmaFinite (histogramMeasure (growth F H)) := by
      unfold histogramMeasure
      have : IsFiniteMeasure (∑ j, ENNReal.ofReal (growth F H j) • Measure.dirac j) :=
        ⟨by simp⟩
      infer_instance
    rw [selectionCost, InformationTheory.klDiv_self, ENNReal.toReal_zero]
  have h2 : firstOrderCorrection F H (growth F H) q = 0 := by
    rw [growth_eq]
    simp only [firstOrderCorrection, Fin.sum_univ_two, F, H, q]
    norm_num
  simpa [h1, h2] using h

-- The first-order term does not vanish in general: at equal frequencies it is nonzero.
example : firstOrderCorrection F H H q ≠ 0 := by
  have h : firstOrderCorrection F H H q =
      1 - Real.exp (1 / 3) / Real.exp (1 / 2) +
        3 / 2 * (1 - Real.exp (1 / 2) / Real.exp (1 / 3)) := by
    simp only [firstOrderCorrection, Fin.sum_univ_two, F, H, q]
    norm_num
  rw [h, ← Real.exp_sub, ← Real.exp_sub]
  have h1 : (1 : ℝ) / 6 + 1 ≤ Real.exp (1 / 2 - 1 / 3) :=
    le_trans (by norm_num) (Real.add_one_le_exp (1 / 2 - 1 / 3 : ℝ))
  have h2 : Real.exp (1 / 3 - 1 / 2 : ℝ) ≥ 1 / 3 - 1 / 2 + 1 := Real.add_one_le_exp _
  intro h3
  linarith

-- Smoothness holds up to and including `m = 0`.
example : ∃ δ : ℝ, 0 < δ ∧ ContinuousWithinAt (fun z : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) =>
    oneStepCost F q z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.1 < δ ∧ interiorHistogram z.2.1 ∧ interiorHistogram z.2.2 ∧
      (∀ j, 1 / 4 < z.2.1 j) ∧ ∀ j, 1 / 4 < z.2.2 j} (0, H, H) := by
  obtain ⟨δ, hδ, h⟩ := ldp.2.1 (1 / 4) (by norm_num)
  have hH : ∀ j, 1 / 4 < H j := fun j => by fin_cases j <;> norm_num [H]
  exact ⟨δ, hδ, h.continuousOn _ ⟨le_rfl, hδ, H_interior, H_interior, hH, hH⟩⟩

end DomainsTest.Biology.PathSpaceLargeDeviations
