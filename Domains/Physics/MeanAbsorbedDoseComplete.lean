/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.VectorMeasure.Basic

/-! # Mean absorbed dose in a tissue

Proves finite-partition additivity of regional mass and mean imparted energy, together with
both normalized mass-weighted average identities for the tissue-mean absorbed dose
`meanAbsorbedDose`.
-/

open scoped BigOperators
open MeasureTheory

namespace WantedExt.Physics

/-- Mean energy imparted by ionizing radiation over a stated exposure divided by mass.
Energy is expressed in joules, mass in kilograms, and mean absorbed dose in grays:
one gray is one joule per kilogram. The physical definition applies to positive mass. -/
public noncomputable def meanAbsorbedDose (ε m : ℝ) : ℝ := ε / m

private lemma signedMeasure_biUnion_finset {X ι : Type*} [MeasurableSpace X]
    (energy : SignedMeasure X) (s : Finset ι) (part : ι → Set X)
    (hmeasurable : ∀ i ∈ s, MeasurableSet (part i))
    (hdisjoint : (s : Set ι).PairwiseDisjoint part) :
    energy (⋃ i ∈ s, part i) = ∑ i ∈ s, energy (part i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [energy.empty]
  | @insert a t ha ih =>
    have hmeas_a : MeasurableSet (part a) := hmeasurable a (Finset.mem_insert_self a t)
    have hmeas_t : ∀ i ∈ t, MeasurableSet (part i) :=
      fun i hi => hmeasurable i (Finset.mem_insert_of_mem hi)
    have hdisj_t : (t : Set ι).PairwiseDisjoint part :=
      hdisjoint.subset (by intro i hi; exact Finset.mem_insert_of_mem hi)
    have hdisj_at : Disjoint (part a) (⋃ i ∈ t, part i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      exact hdisjoint (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) hne
    have hmeas_union_t : MeasurableSet (⋃ i ∈ t, part i) :=
      Finset.measurableSet_biUnion t hmeas_t
    rw [Finset.set_biUnion_insert, energy.of_union hdisj_at hmeas_a hmeas_union_t,
      Finset.sum_insert ha, ih hmeas_t hdisj_t]

set_option linter.unusedVariables false in
/-- Let `T` be a measurable tissue or material region with positive mass. Model mass by the
finite measure `mass` and mean energy imparted by ionizing radiation over the stated exposure
by the signed measure `energy`. Thus the whole-region quantities are `mass.real T` kilograms
and `energy T` joules, and its mean absorbed dose is `meanAbsorbedDose (energy T) (mass.real T)`.

For every finite disjoint partition `part` covering `T`, with measurable parts of positive
mass, the part masses and mean imparted energies add to those of `T`. Consequently the
whole-region dose is the mass-weighted average of the part doses, in both normalized forms.
Measurability and finiteness make these set-function quantities well-defined as real numbers.
Positive whole-region mass excludes an empty partition. This is a regional mean; it does not
assert equality with the dose at any specified point.

Source: D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.),
*Nuclear Medicine Physics: A Handbook for Teachers and Students*, IAEA (2014),
§3.2.3, equation (3.1), and §1.1.10, Table 1.2.
https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf -/
public theorem mean_absorbed_dose {X : Type*} [MeasurableSpace X]
    (mass : Measure X) [IsFiniteMeasure mass] (energy : SignedMeasure X)
    (T : Set X) (hT : MeasurableSet T) (hmT : 0 < mass.real T) :
    ∀ (ι : Type*) (s : Finset ι) (part : ι → Set X)
      (hmeasurable : ∀ i ∈ s, MeasurableSet (part i))
      (hdisjoint : (s : Set ι).PairwiseDisjoint part)
      (hcover : (⋃ i ∈ s, part i) = T)
      (hpositive : ∀ i ∈ s, 0 < mass.real (part i)),
      (∑ i ∈ s, mass.real (part i)) = mass.real T ∧
      (∑ i ∈ s, energy (part i)) = energy T ∧
      meanAbsorbedDose (energy T) (mass.real T) =
        (∑ i ∈ s, mass.real (part i) *
          meanAbsorbedDose (energy (part i)) (mass.real (part i))) /
          (∑ i ∈ s, mass.real (part i)) ∧
      meanAbsorbedDose (energy T) (mass.real T) =
        ∑ i ∈ s, (mass.real (part i) / mass.real T) *
          meanAbsorbedDose (energy (part i)) (mass.real (part i)) := by
  intro ι s part hmeasurable hdisjoint hcover hpositive
  have _ := hT
  have _ := hmT
  have hmass : (∑ i ∈ s, mass.real (part i)) = mass.real T := by
    rw [← hcover, measureReal_biUnion_finset hdisjoint (fun i hi => hmeasurable i hi)]
  have henergy : (∑ i ∈ s, energy (part i)) = energy T := by
    rw [← hcover, signedMeasure_biUnion_finset energy s part hmeasurable hdisjoint]
  have hterm : ∀ i ∈ s,
      mass.real (part i) * meanAbsorbedDose (energy (part i)) (mass.real (part i)) =
        energy (part i) := by
    intro i hi
    unfold meanAbsorbedDose
    exact mul_div_cancel₀ _ (ne_of_gt (hpositive i hi))
  have havg1 :
      meanAbsorbedDose (energy T) (mass.real T) =
        (∑ i ∈ s, mass.real (part i) *
          meanAbsorbedDose (energy (part i)) (mass.real (part i))) /
          (∑ i ∈ s, mass.real (part i)) := by
    rw [Finset.sum_congr rfl hterm, henergy, hmass]
    rfl
  have havg2 :
      meanAbsorbedDose (energy T) (mass.real T) =
        ∑ i ∈ s, (mass.real (part i) / mass.real T) *
          meanAbsorbedDose (energy (part i)) (mass.real (part i)) := by
    have hterm2 : ∀ i ∈ s,
        (mass.real (part i) / mass.real T) *
            meanAbsorbedDose (energy (part i)) (mass.real (part i)) =
          energy (part i) / mass.real T := by
      intro i hi
      unfold meanAbsorbedDose
      have hne : mass.real (part i) ≠ 0 := ne_of_gt (hpositive i hi)
      rw [div_mul_div_comm, mul_comm (mass.real T) (mass.real (part i)),
        mul_div_mul_left _ _ hne]
    rw [Finset.sum_congr rfl hterm2, ← Finset.sum_div, henergy]
    rfl
  exact ⟨hmass, henergy, havg1, havg2⟩

end WantedExt.Physics
