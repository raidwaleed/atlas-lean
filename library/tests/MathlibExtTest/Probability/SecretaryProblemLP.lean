/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SecretaryProblemLP
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.Probability.SecretaryLP.classical_secretary_lp_characterization`
-/

namespace MathlibExtTest.Probability.SecretaryProblemLP

open MathlibExt.Probability.SecretaryWithAdvice
open MathlibExt.Probability.SecretaryLP
open MeasureTheory Filter Topology
open scoped ENNReal

private lemma measurableSet_arrival_singleton {n : ℕ} (x : Arrival n Unit) :
    MeasurableSet ({x} : Set (Arrival n Unit)) := by
  have hperm : MeasurableSet ({x.1} : Set (Equiv.Perm (Fin n))) := by
    have h1 : ({x.1} : Set (Equiv.Perm (Fin n))) =
        (fun τ : Equiv.Perm (Fin n) => fun i => τ i) ⁻¹' {fun i => x.1 i} := by
      ext τ; simp [Equiv.ext_iff, funext_iff]
    rw [h1]
    refine ⟨{fun i => x.1 i}, ?_, rfl⟩
    have h2 : ({fun i => x.1 i} : Set (Fin n → Fin n)) =
        ⋂ i : Fin n, (fun g : Fin n → Fin n => g i) ⁻¹' {x.1 i} := by
      ext g; simp [funext_iff]
    rw [h2]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i (MeasurableSet.singleton (x.1 i))
  have heq : ({x} : Set (Arrival n Unit)) = {x.1} ×ˢ Set.univ := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ, and_true, Prod.ext_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  rw [heq]
  exact hperm.prod MeasurableSet.univ

/-- Positive nonzero test for `n = 3` under the uniform arrival measure and Dirac seed measure:
verifies the LP characterization, threshold LP attainment, threshold policy attainment, and the
`1 / e` asymptotic limit. -/
theorem secretary_lp_positive_test_n3 :
    let μ : Measure (Arrival 3 Unit) :=
      (1 / (Fintype.card (Equiv.Perm (Fin 3)) : ℝ≥0∞)) • Measure.count
    let ν : Measure Unit := Measure.dirac ()
    ∃ (_ : IsProbabilityMeasure μ),
      (secretaryWithAdvice (n := 3) (by omega) μ ν).val = ENNReal.ofReal (secretaryLPValue 3) ∧
      (∃ t : ℕ, 1 ≤ t ∧ t ≤ 4 ∧
        Admissible (thresholdPolicy (n := 3) (R := Unit) t) ∧
        winProbability μ ν (thresholdPolicy (n := 3) (R := Unit) t) =
          (secretaryWithAdvice (n := 3) (by omega) μ ν).val) ∧
      Tendsto (fun k : ℕ => secretaryLPValue (k + 1)) atTop (nhds (1 / Real.exp 1)) := by
  intro μ ν
  have hcard : Fintype.card (Arrival 3 Unit) = Fintype.card (Equiv.Perm (Fin 3)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_unit, one_pow, mul_one]
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ≥0∞) ≠ 0 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    norm_num
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      hcard, ENat.toENNReal_coe, one_div]
    exact ENNReal.inv_mul_cancel hcard_ne (ENNReal.natCast_ne_top _)
  have hμ_unif : ∀ σ : Equiv.Perm (Fin 3),
      μ {x | x.1 = σ} = 1 / (Fintype.card (Equiv.Perm (Fin 3)) : ℝ≥0∞) := by
    intro σ
    have heq : ({x : Arrival 3 Unit | x.1 = σ}) = {(σ, fun _ => ())} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.ext_iff, and_true]
    rw [heq]
    simp only [μ, smul_apply, smul_eq_mul,
      Measure.count_singleton' (measurableSet_arrival_singleton _), mul_one]
  have hchar := classical_secretary_lp_characterization 3 (by omega) μ ν hμ_unif
  exact ⟨hμ_prob, hchar.1, hchar.2.2.1, hchar.2.2.2⟩

/-- Negative boundary test when the uniform arrival-order hypothesis `hμ` is dropped:
for `n = 2` with a deterministic arrival order `μ = Measure.dirac (1, fun _ => ())`, always
hiring the second candidate is admissible and wins with probability `1`, whereas
`secretaryLPValue 2 ≤ 1 / 2`, so
`(secretaryWithAdvice hn μ ν).val ≠ ENNReal.ofReal (secretaryLPValue 2)`. -/
theorem secretary_lp_fails_without_uniform_arrival :
    let μ : Measure (Arrival 2 Unit) := Measure.dirac (1, fun _ => ())
    let ν : Measure Unit := Measure.dirac ()
    (secretaryWithAdvice (n := 2) (by omega) μ ν).val ≠ ENNReal.ofReal (secretaryLPValue 2) := by
  intro μ ν
  let τ : Arrival 2 Unit × Unit → Option (Fin 2) := fun _ => some ⟨1, by omega⟩
  have hτ : Admissible τ := by
    intro i
    by_cases hi : i = ⟨1, by omega⟩
    · subst hi
      have : {z : Arrival 2 Unit × Unit | τ z = some ⟨1, by omega⟩} = Set.univ := by
        ext z; simp [τ]
      rw [this]
      exact @MeasurableSet.univ _ (MeasurableSpace.comap _ inferInstance)
    · have : {z : Arrival 2 Unit × Unit | τ z = some i} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, τ, Option.some.injEq]
        exact Ne.symm hi
      rw [this]
      exact @MeasurableSet.empty _ (MeasurableSpace.comap _ inferInstance)
  have hwin : winProbability μ ν τ = 1 := by
    unfold winProbability
    have hprod : μ.prod ν = Measure.dirac ((1, fun _ => ()), ()) := Measure.dirac_prod_dirac
    rw [hprod]
    let S : Set (Arrival 2 Unit × Unit) :=
      {z | ∃ i : Fin 2, τ z = some i ∧ ∀ j : Fin 2, z.1.1 j ≤ z.1.1 i}
    have hmem : ((1, fun _ => ()), ()) ∈ S :=
      ⟨⟨1, by omega⟩, rfl, fun j => by
        change j.val ≤ 1
        omega⟩
    have hsing : MeasurableSet ({((1, fun _ => ()), ())} : Set (Arrival 2 Unit × Unit)) := by
      have heq : ({((1, fun _ => ()), ())} : Set (Arrival 2 Unit × Unit)) =
          {(1, fun _ => ())} ×ˢ {()} := by
        ext z; simp [Prod.ext_iff]
      rw [heq]
      exact (measurableSet_arrival_singleton _).prod (MeasurableSet.singleton ())
    apply le_antisymm
    · exact (measure_mono (Set.subset_univ _)).trans (by simp)
    · calc (1 : ℝ≥0∞)
          = Measure.dirac ((1, fun _ => ()), ()) {((1, fun _ => ()), ())} := by
              rw [Measure.dirac_apply' _ hsing]; simp
        _ ≤ Measure.dirac ((1, fun _ => ()), ()) S :=
              measure_mono (Set.singleton_subset_iff.mpr hmem)
  have hsw_ge : 1 ≤ (secretaryWithAdvice (n := 2) (by omega) μ ν).val := by
    rw [← hwin]
    exact (secretaryWithAdvice (n := 2) (by omega) μ ν).property.1 ⟨⟨τ, hτ⟩, rfl⟩
  have hlp_le : secretaryLPValue 2 ≤ 1 / 2 := by
    unfold secretaryLPValue
    refine csSup_le ?_ ?_
    · refine ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun i => ?_⟩, ?_⟩
      · unfold secretaryLPBound; simp; positivity
      · unfold secretaryLPObjective; simp
    · rintro _ ⟨x, hx, rfl⟩
      have h0 := hx.2 ⟨0, by omega⟩
      have h1 := hx.2 ⟨1, by omega⟩
      unfold secretaryLPBound at h0 h1
      have hf1 : Finset.univ.filter (fun j : Fin 2 => j.val < 1) = {⟨0, by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hf1, Finset.sum_singleton] at h1
      unfold secretaryLPObjective
      rw [Fin.sum_univ_two]
      norm_num at h1 ⊢
      linarith
  have hlt : ENNReal.ofReal (secretaryLPValue 2) < 1 := by
    calc ENNReal.ofReal (secretaryLPValue 2)
        ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hlp_le
      _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)
      _ = 1 := ENNReal.ofReal_one
  exact ne_of_gt (lt_of_lt_of_le hlt hsw_ge)

end MathlibExtTest.Probability.SecretaryProblemLP
