/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.MeanAbsorbedDoseComplete
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.VectorMeasure.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for `Domains.Physics.MeanAbsorbedDoseComplete` -/

open scoped BigOperators
open MeasureTheory
open WantedExt.Physics

namespace DomainsTest.Physics.MeanAbsorbedDoseComplete

open Classical in
private noncomputable def diracSigned (a : Fin 2) : SignedMeasure (Fin 2) where
  measureOf' s := if a ∈ s then 1 else 0
  empty' := by simp
  not_measurable' _ hs := absurd (MeasurableSet.of_discrete) hs
  m_iUnion' f _ hdisj := by
    by_cases ha : a ∈ ⋃ i, f i
    · simp only [ha, ↓reduceIte]
      rcases Set.mem_iUnion.mp ha with ⟨i₀, hi₀⟩
      have huniq : ∀ j, j ≠ i₀ → a ∉ f j := fun j hj hja =>
        Set.disjoint_left.mp (hdisj hj) hja hi₀
      have hfun : (fun i => if a ∈ f i then (1 : ℝ) else 0) =
          fun i => if i = i₀ then 1 else 0 := by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [hi₀]
        · simp [hi, huniq i hi]
      rw [hfun]
      exact hasSum_ite_eq i₀ (1 : ℝ)
    · simp only [ha, ↓reduceIte]
      have hnone : ∀ i, a ∉ f i := fun i hi => ha (Set.mem_iUnion.mpr ⟨i, hi⟩)
      simp only [hnone, ↓reduceIte]
      exact hasSum_zero

open Classical in
private lemma diracSigned_apply (a : Fin 2) (s : Set (Fin 2)) :
    diracSigned a s = if a ∈ s then 1 else 0 := rfl

/-- Positive nonzero test: a two-compartment tissue `Fin 2` with compartment masses `1 kg` and
`3 kg` and imparted energies `2 J` and `10 J` has total mass `4 kg`, total imparted energy `12 J`,
and satisfies both mass-weighted average identities of `mean_absorbed_dose`. -/
example :
    let mass : Measure (Fin 2) := Measure.dirac 0 + (3 : ENNReal) • Measure.dirac 1
    let energy : SignedMeasure (Fin 2) :=
      (2 : ℝ) • diracSigned 0 + (10 : ℝ) • diracSigned 1
    let part : Fin 2 → Set (Fin 2) := fun i => {i}
    (∑ i : Fin 2, mass.real (part i)) = 4 ∧
    (∑ i : Fin 2, energy (part i)) = 12 ∧
    meanAbsorbedDose 12 4 =
      (1 * meanAbsorbedDose 2 1 + 3 * meanAbsorbedDose 10 3) / 4 ∧
    meanAbsorbedDose 12 4 =
      (1 / 4) * meanAbsorbedDose 2 1 + (3 / 4) * meanAbsorbedDose 10 3 := by
  intro mass energy part
  have : IsFiniteMeasure mass := ⟨by
    simp only [mass, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply', MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofNat_lt_top⟩⟩
  have hT : MeasurableSet (Set.univ : Set (Fin 2)) := MeasurableSet.univ
  have hm0 : mass.real ({0} : Set (Fin 2)) = 1 := by
    simp [mass, Measure.real, Measure.dirac_apply']
  have hm1 : mass.real ({1} : Set (Fin 2)) = 3 := by
    simp [mass, Measure.real, Measure.dirac_apply']
  have hmT_val : mass.real (Set.univ : Set (Fin 2)) = 4 := by
    simp [mass, Measure.real]
    norm_num
  have hmT : 0 < mass.real (Set.univ : Set (Fin 2)) := by
    rw [hmT_val]; norm_num
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin 2)), MeasurableSet (part i) :=
    fun i _ => measurableSet_singleton i
  have hdisj : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint part := by
    intro i _ j _ hij
    exact Set.disjoint_singleton.mpr hij
  have hcov : (⋃ i ∈ (Finset.univ : Finset (Fin 2)), part i) = Set.univ := by
    ext x
    simp [part]
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < mass.real (part i) := by
    intro i _
    fin_cases i
    · change 0 < mass.real ({0} : Set (Fin 2)); rw [hm0]; norm_num
    · change 0 < mass.real ({1} : Set (Fin 2)); rw [hm1]; norm_num
  have hres := mean_absorbed_dose mass energy Set.univ hT hmT (Fin 2) Finset.univ part
    hmeas hdisj hcov hpos
  have he0 : energy ({0} : Set (Fin 2)) = 2 := by
    simp [energy, diracSigned_apply]
  have he1 : energy ({1} : Set (Fin 2)) = 10 := by
    simp [energy, diracSigned_apply]
  have heT_val : energy (Set.univ : Set (Fin 2)) = 12 := by
    simp [energy, diracSigned_apply]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hres.1, hmT_val]
  · rw [hres.2.1, heT_val]
  · have h := hres.2.2.1
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
    simpa only [part, hm0, hm1, hmT_val, he0, he1, heT_val, show (1 : ℝ) + 3 = 4 by norm_num]
      using h
  · have h := hres.2.2.2
    rw [Fin.sum_univ_two] at h
    simpa only [part, hm0, hm1, hmT_val, he0, he1, heT_val] using h

/-- Negative boundary test: dropping ONLY `hdisjoint` (with `part 0 = Set.univ`, `part 1 = {1}`
covering `T = Set.univ`, both measurable and of positive mass) causes both mass additivity and
imparted-energy additivity to fail (`3 ≠ 2`). -/
example :
    let mass : Measure (Fin 2) := Measure.dirac 0 + Measure.dirac 1
    let energy : SignedMeasure (Fin 2) := diracSigned 0 + diracSigned 1
    let part : Fin 2 → Set (Fin 2) := fun i => if i = 0 then Set.univ else {1}
    MeasurableSet (Set.univ : Set (Fin 2)) ∧
    0 < mass.real (Set.univ : Set (Fin 2)) ∧
    (∀ i ∈ (Finset.univ : Finset (Fin 2)), MeasurableSet (part i)) ∧
    (⋃ i ∈ (Finset.univ : Finset (Fin 2)), part i) = Set.univ ∧
    (∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < mass.real (part i)) ∧
    (∑ i : Fin 2, mass.real (part i)) ≠ mass.real (Set.univ : Set (Fin 2)) ∧
    (∑ i : Fin 2, energy (part i)) ≠ energy (Set.univ : Set (Fin 2)) := by
  intro mass energy part
  have hmT_val : mass.real (Set.univ : Set (Fin 2)) = 2 := by
    simp [mass, Measure.real]
    norm_num
  have hm1_val : mass.real ({1} : Set (Fin 2)) = 1 := by
    simp [mass, Measure.real, Measure.dirac_apply']
  have heT_val : energy (Set.univ : Set (Fin 2)) = 2 := by
    simp [energy, diracSigned_apply]
    norm_num
  have he1_val : energy ({1} : Set (Fin 2)) = 1 := by
    simp [energy, diracSigned_apply]
  refine ⟨MeasurableSet.univ, by rw [hmT_val]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    fin_cases i <;> simp [part]
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, Set.mem_univ, iff_true]
    exact ⟨0, by simp [part]⟩
  · intro i _
    fin_cases i
    · change 0 < mass.real (if (0 : Fin 2) = 0 then Set.univ else {1})
      simp [hmT_val]
    · change 0 < mass.real (if (1 : Fin 2) = 0 then Set.univ else {1})
      simp [hm1_val]
  · rw [Fin.sum_univ_two]
    simp only [part, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hmT_val, hm1_val]
    norm_num
  · rw [Fin.sum_univ_two]
    simp only [part, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, heT_val, he1_val]
    norm_num

end DomainsTest.Physics.MeanAbsorbedDoseComplete
