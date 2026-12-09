/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.StatisticalTreatment
public import PhyslibExt.Numerical.ValidationConfidenceInterval
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Distributions.StudentT
import MathlibExt.Probability.Statistics.NormalTheory
import MathlibExt.Probability.Statistics.Slutsky
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Confidence-interval validation metric specification

This module proves `PhyslibExt.ValidationConfidenceInterval.validationInterval_metric_spec`,
establishing the full algebraic, finite-sample normal, and asymptotic i.i.d. coverage properties
of the Oberkampf–Barone confidence-interval validation metric.

## Proof structure

* **Section A (Algebraic identities)**: `validationInterval_algebra` identifies the validation
  interval as the reflection of the chemistry `tInterval` with identical coverage event.
* **Section B (Finite-sample normal law)**: Using the exact Student-`t` pivot law
  `map_tStatistic_pi_gaussianReal` and atomlessness of `studentTMeasure`, we establish exact
  `1 - α` coverage for both the closed and open validation intervals and show that the boundary
  event has probability zero.
* **Section C (Student-`t` CDF and quantile convergence)**: Using the ratio representation
  `Z / √(V / k) ~ studentTMeasure k` (`map_div_sqrt_chiSquare_eq_studentT`) together with
  Chebyshev's inequality on `V ~ chiSquareMeasure k`, we show that `cdf (studentTMeasure k) x`
  converges to `cdf (gaussianReal 0 1) x` for every `x : ℝ`, and deduce via strict monotonicity
  and continuity of the standard normal CDF that
  `cdfQuantile (studentTMeasure k) u → cdfQuantile (gaussianReal 0 1) u` for all `u ∈ (0, 1)`.
* **Section D (Consistency and Slutsky's theorem)**: The strong law of large numbers applied to
  `Xᵢ` and `(Xᵢ - μ)²` yields almost-sure (hence in-probability) convergence of the Bessel-corrected
  sample standard deviation to `√(Var[X₀]) > 0`. Combining the i.i.d. central limit theorem with
  Slutsky's ratio theorem yields convergence in distribution of the studentized pivot to `N(0, 1)`.
* **Section E (Asymptotic coverage)**: Combining the studentized pivot's weak convergence (via
  Portmanteau on compact intervals `[-a, a]`) with quantile convergence
  `t_{n-1, 1 - α/2} → z_{1 - α/2}` proves that the coverage probability tends to `1 - α`.
-/

@[expose] public section

namespace PhyslibExt.ValidationConfidenceInterval

open Filter MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteProbability
  (sampleMean sampleMean_eq_sum_div sampleVarUnbiased sampleVarUnbiased_eq_sum_div)
open Chemistry.StatisticalTreatment (sampleStdDev tInterval mem_tInterval_iff)
open scoped Topology ENNReal

/-! ## A. Algebraic identities -/

private lemma validationInterval_algebra (model μ : ℝ) (n : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    let s := sampleStdDev x
    let e := model - sampleMean x
    let w := t * s / Real.sqrt (n : ℝ)
    validationErrorEstimate model x = e ∧
    validationInterval model x t = Set.Icc (e - w) (e + w) ∧
    validationInterval model x t =
      (fun y : ℝ => model - y) '' tInterval (sampleMean x) s n t ∧
    (model - μ ∈ validationInterval model x t ↔
      μ ∈ tInterval (sampleMean x) s n t) := by
  intro s e w
  have hmem : ∀ y : ℝ, model - y ∈ validationInterval model x t ↔
      y ∈ tInterval (sampleMean x) s n t := by
    intro y
    rw [mem_validationInterval_iff, mem_tInterval_iff, validationErrorEstimate,
      Chemistry.StatisticalTreatment.tHalfWidth]
    have hs : s = Real.sqrt (sampleVarUnbiased x) := rfl
    rw [hs, show model - sampleMean x - (model - y) = -(sampleMean x - y) by ring, abs_neg]
  refine ⟨rfl, rfl, ?_, hmem μ⟩
  ext z
  constructor
  · intro hz
    have hrefl : model - (model - z) = z := by ring
    refine ⟨model - z, (hmem (model - z)).mp ?_, hrefl⟩
    rwa [hrefl]
  · rintro ⟨y, hy, rfl⟩
    exact (hmem y).mpr hy

/-! ## B. Finite-sample normal coverage and zero-measure boundary -/

private lemma hasLaw_fin_pi_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ν : Measure ℝ}
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLaw0 : HasLaw (X 0) ν P) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) => X i ω) (Measure.pi fun _ : Fin n => ν) P := by
  have hmeas : ∀ i : Fin n, AEMeasurable (X i) P := fun i => (hIdent i).aemeasurable_fst
  have hind : iIndepFun (fun (i : Fin n) => X i) P :=
    hIndep.precomp Fin.val_injective
  have hmap : P.map (fun ω (i : Fin n) => X i ω) =
      Measure.pi fun i : Fin n => P.map (X i) :=
    (iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hind
  have hpi : (Measure.pi fun i : Fin n => P.map (X i)) = Measure.pi fun _ : Fin n => ν := by
    congr 1
    funext i
    exact (hIdent i).map_eq.trans hLaw0.map_eq
  refine ⟨AEMeasurable.of_eval hmeas, hmap.trans hpi⟩

private lemma normal_boundary_measure_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (model μ : ℝ) {v : NNReal} (hv : v ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    {X : ℕ → Ω → ℝ} (hLaw : HasLaw (fun ω (i : Fin n) => X i ω)
      (Measure.pi fun _ : Fin n => gaussianReal μ v) P) (t : ℝ) :
    P {ω |
      let x := fun i : Fin n => X i ω
      let e := validationErrorEstimate model x
      let w := t * sampleStdDev x / Real.sqrt (n : ℝ)
      model - μ = e - w ∨ model - μ = e + w} = 0 := by
  let T : Ω → ℝ := fun ω =>
    Real.sqrt (n : ℝ) * ((∑ i : Fin n, X i ω) / n - μ) /
      Real.sqrt ((∑ i : Fin n, (X i ω - (∑ j : Fin n, X j ω) / n) ^ 2) / ((n : ℝ) - 1))
  have hTmeas : Measurable (fun x : Fin n → ℝ =>
      Real.sqrt (n : ℝ) * ((∑ i, x i) / n - μ) /
        Real.sqrt ((∑ i, (x i - (∑ j, x j) / n) ^ 2) / ((n : ℝ) - 1))) := by
    fun_prop
  have hT : HasLaw T (studentTMeasure (n - 1)) P :=
    (⟨hTmeas, map_tStatistic_pi_gaussianReal hn μ hv⟩ : MeasurePreserving _ _ _).fun_comp_hasLaw
      hLaw
  have hsingle : ∀ c : ℝ, P (T ⁻¹' {c}) = 0 := fun c => by
    rw [← Measure.map_apply_of_aemeasurable hT.aemeasurable (measurableSet_singleton c),
      hT.map_eq, studentTMeasure_singleton]
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsub : {ω |
      let x := fun i : Fin n => X i ω
      let e := validationErrorEstimate model x
      let w := t * sampleStdDev x / Real.sqrt (n : ℝ)
      model - μ = e - w ∨ model - μ = e + w} ⊆
      T ⁻¹' {0} ∪ T ⁻¹' {t} ∪ T ⁻¹' {-t} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, validationErrorEstimate, sampleStdDev,
      sampleMean_eq_sum_div, sampleVarUnbiased_eq_sum_div, Fintype.card_fin] at hω
    set s := Real.sqrt ((∑ i : Fin n, (X i ω - (∑ j : Fin n, X j ω) / n) ^ 2) / ((n : ℝ) - 1))
    by_cases hs : s = 0
    · left; left
      change T ω = 0
      simp only [T, s] at hs ⊢
      rw [hs, div_zero]
    · have hspos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
      rcases hω with h1 | h2
      · right
        change T ω = -t
        simp only [T]
        rw [div_eq_iff hspos.ne']
        have h1' : (∑ i : Fin n, X i ω) / n - μ = -(t * s / Real.sqrt (n : ℝ)) := by
          dsimp only [s] at h1 ⊢; linarith
        rw [h1']
        field_simp [hsn.ne']
      · left; right
        change T ω = t
        simp only [T]
        rw [div_eq_iff hspos.ne']
        have h2' : (∑ i : Fin n, X i ω) / n - μ = t * s / Real.sqrt (n : ℝ) := by
          dsimp only [s] at h2 ⊢; linarith
        rw [h2']
        field_simp [hsn.ne']
  refine measure_mono_null hsub (le_antisymm ?_ zero_le)
  calc P (T ⁻¹' {0} ∪ T ⁻¹' {t} ∪ T ⁻¹' {-t})
      ≤ P (T ⁻¹' {0} ∪ T ⁻¹' {t}) + P (T ⁻¹' {-t}) := measure_union_le _ _
    _ ≤ P (T ⁻¹' {0}) + P (T ⁻¹' {t}) + P (T ⁻¹' {-t}) := by gcongr; exact measure_union_le _ _
    _ = 0 := by rw [hsingle 0, hsingle t, hsingle (-t)]; simp

private lemma normal_open_coverage_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (model μ : ℝ) {v : NNReal} (hv : v ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    {X : ℕ → Ω → ℝ} (hLaw : HasLaw (fun ω (i : Fin n) => X i ω)
      (Measure.pi fun _ : Fin n => gaussianReal μ v) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let t := cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2)
    P.real {ω |
      let x := fun i : Fin n => X i ω
      let e := validationErrorEstimate model x
      let w := t * sampleStdDev x / Real.sqrt (n : ℝ)
      model - μ ∈ Set.Ioo (e - w) (e + w)} = 1 - α := by
  intro t
  have hclosed := validationInterval_coverage_normal hn model μ hv hα hLaw
  have hbdry := normal_boundary_measure_zero model μ hv hn hLaw t
  rw [← hclosed]
  refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
  have hae : ∀ᵐ ω ∂P,
      let x := fun i : Fin n => X i ω
      let e := validationErrorEstimate model x
      let w := t * sampleStdDev x / Real.sqrt (n : ℝ)
      ¬(model - μ = e - w ∨ model - μ = e + w) :=
    compl_mem_ae_iff.mpr (by simpa using hbdry)
  filter_upwards [hae] with ω hω
  simp only [validationInterval, sampleStdDev, Set.mem_Ioo, Set.mem_Icc]
  push Not at hω
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h1.le, h2.le⟩
  · intro ⟨h1, h2⟩
    exact ⟨lt_of_le_of_ne h1 (Ne.symm hω.1), lt_of_le_of_ne h2 hω.2⟩

/-! ## C. Convergence of Student-t CDF and quantiles to standard normal -/

private lemma chiSquare_div_tendsto_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ => (chiSquareMeasure k).real {v : ℝ | ε ≤ |v / (k : ℝ) - 1|})
      atTop (𝓝 0) := by
  have hbound : ∀ k : ℕ, 1 ≤ k →
      (chiSquareMeasure k).real {v : ℝ | ε ≤ |v / (k : ℝ) - 1|} ≤ 2 / ((k : ℝ) * ε ^ 2) := by
    intro k hk1
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkhalf : (0 : ℝ) < (k : ℝ) / 2 := by positivity
    have hr : (0 : ℝ) < 1 / 2 := by norm_num
    have : IsProbabilityMeasure (chiSquareMeasure k) :=
      isProbabilityMeasure_chiSquareMeasure (by omega)
    have hmem : MemLp (id : ℝ → ℝ) 2 (chiSquareMeasure k) := by
      rw [chiSquareMeasure]; exact memLp_id_gammaMeasure hkhalf hr
    have hmean : (∫ v, v ∂chiSquareMeasure k) = (k : ℝ) := by
      rw [chiSquareMeasure, integral_id_gammaMeasure hkhalf hr]; ring
    have hvar : variance (id : ℝ → ℝ) (chiSquareMeasure k) = 2 * (k : ℝ) := by
      rw [chiSquareMeasure, variance_id_gammaMeasure hkhalf hr]; ring
    have hset : {v : ℝ | ε ≤ |v / (k : ℝ) - 1|} = {v : ℝ | (k : ℝ) * ε ≤ |v - (k : ℝ)|} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      rw [show v / (k : ℝ) - 1 = (v - (k : ℝ)) / (k : ℝ) by field_simp [hkpos.ne'],
        abs_div, abs_of_pos hkpos, le_div_iff₀ hkpos, mul_comm]
    rw [hset]
    have hcheb := meas_ge_le_variance_div_sq hmem (show (0 : ℝ) < (k : ℝ) * ε by positivity)
    rw [hvar] at hcheb
    dsimp only [id] at hcheb
    rw [hmean] at hcheb
    have hreal : (chiSquareMeasure k).real {v : ℝ | (k : ℝ) * ε ≤ |v - (k : ℝ)|} ≤
        2 * (k : ℝ) / ((k : ℝ) * ε) ^ 2 := by
      rw [measureReal_def]
      calc ((chiSquareMeasure k) {v : ℝ | (k : ℝ) * ε ≤ |v - (k : ℝ)|}).toReal
          ≤ (ENNReal.ofReal (2 * (k : ℝ) / ((k : ℝ) * ε) ^ 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
        _ = 2 * (k : ℝ) / ((k : ℝ) * ε) ^ 2 := ENNReal.toReal_ofReal (by positivity)
    calc (chiSquareMeasure k).real {v : ℝ | (k : ℝ) * ε ≤ |v - (k : ℝ)|}
        ≤ 2 * (k : ℝ) / ((k : ℝ) * ε) ^ 2 := hreal
      _ = 2 / ((k : ℝ) * ε ^ 2) := by field_simp [hkpos.ne', hε.ne']
  have hlim : Tendsto (fun k : ℕ => 2 / ((k : ℝ) * ε ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) * ε ^ 2) atTop atTop :=
      Tendsto.atTop_mul_const (sq_pos_of_pos hε) tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop h1
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact hbound k hk

private lemma tendsto_cdf_studentTMeasure (x : ℝ) :
    Tendsto (fun k : ℕ => cdf (studentTMeasure k) x) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hcont : ContinuousAt (cdf (gaussianReal 0 1)) x :=
    (continuous_cdf_gaussianReal 0 one_ne_zero).continuousAt
  obtain ⟨η, hη, hη_cdf⟩ := Metric.continuousAt_iff.mp hcont (δ / 2) (half_pos hδ)
  -- Choose ε ∈ (0, 1) so that x * √(1 ± ε) are within η of x
  have hcont_lo : ContinuousAt (fun ε : ℝ => x * Real.sqrt (1 - ε)) 0 := by fun_prop
  have hcont_hi : ContinuousAt (fun ε : ℝ => x * Real.sqrt (1 + ε)) 0 := by fun_prop
  obtain ⟨r₁, hr₁, hlo⟩ := Metric.continuousAt_iff.mp hcont_lo η hη
  obtain ⟨r₂, hr₂, hhi⟩ := Metric.continuousAt_iff.mp hcont_hi η hη
  set ε := min (1 / 2) (min (r₁ / 2) (r₂ / 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hr₁) (half_pos hr₂))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_r1 : ε < r₁ := lt_of_le_of_lt (min_le_right _ _)
    (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))
  have hε_r2 : ε < r₂ := lt_of_le_of_lt (min_le_right _ _)
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂))
  have hdist_lo : dist (x * Real.sqrt (1 - ε)) x < η := by
    have := hlo (x := ε) (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_r1)
    simpa using this
  have hdist_hi : dist (x * Real.sqrt (1 + ε)) x < η := by
    have := hhi (x := ε) (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_r2)
    simpa using this
  set xlo := min (x * Real.sqrt (1 - ε)) (x * Real.sqrt (1 + ε))
  set xhi := max (x * Real.sqrt (1 - ε)) (x * Real.sqrt (1 + ε))
  have hcdf_lo : |cdf (gaussianReal 0 1) xlo - cdf (gaussianReal 0 1) x| < δ / 2 := by
    have hdist : dist xlo x < η := by
      dsimp only [xlo]
      rcases min_cases (x * Real.sqrt (1 - ε)) (x * Real.sqrt (1 + ε)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rwa [h]
    simpa [Real.dist_eq] using hη_cdf hdist
  have hcdf_hi : |cdf (gaussianReal 0 1) xhi - cdf (gaussianReal 0 1) x| < δ / 2 := by
    have hdist : dist xhi x < η := by
      dsimp only [xhi]
      rcases max_cases (x * Real.sqrt (1 - ε)) (x * Real.sqrt (1 + ε)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rwa [h]
    simpa [Real.dist_eq] using hη_cdf hdist
  obtain ⟨K, hK⟩ :=
    Metric.tendsto_atTop.mp (chiSquare_div_tendsto_zero hε_pos) (δ / 2) (half_pos hδ)
  refine ⟨max K 1, fun k hk => ?_⟩
  have hk1 : 0 < k := by omega
  have hkK : K ≤ k := le_of_max_le_left hk
  have htail : (chiSquareMeasure k).real {v : ℝ | ε ≤ |v / (k : ℝ) - 1|} < δ / 2 := by
    have := hK k hkK
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
  have : IsProbabilityMeasure (chiSquareMeasure k) := isProbabilityMeasure_chiSquareMeasure hk1
  have : IsProbabilityMeasure (studentTMeasure k) := isProbabilityMeasure_studentTMeasure hk1
  set Pk : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (chiSquareMeasure k)
  have hZ : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) Pk :=
    ⟨measurable_fst.aemeasurable, by simp [Pk, Measure.map_fst_prod]⟩
  have hV : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (chiSquareMeasure k) Pk :=
    ⟨measurable_snd.aemeasurable, by simp [Pk, Measure.map_snd_prod]⟩
  have hZV : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd Pk :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
        rw [hZ.map_eq, hV.map_eq]
        exact Measure.map_id)
  have hTmap : Pk.map (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / k)) = studentTMeasure k :=
    map_div_sqrt_chiSquare_eq_studentT hk1 hZ hV hZV
  have hTmeas : Measurable (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / k)) := by fun_prop
  have hcdf_eq : cdf (studentTMeasure k) x =
      Pk.real {p : ℝ × ℝ | p.1 / Real.sqrt (p.2 / k) ≤ x} := by
    rw [cdf_eq_real, ← hTmap, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hTmeas.aemeasurable measurableSet_Iic]
    rfl
  set B : Set (ℝ × ℝ) := {p : ℝ × ℝ | ε ≤ |p.2 / (k : ℝ) - 1|}
  have hB_eq : Pk.real B = (chiSquareMeasure k).real {v : ℝ | ε ≤ |v / (k : ℝ) - 1|} :=
    hV.measureReal_eq (p := fun v : ℝ => ε ≤ |v / (k : ℝ) - 1|)
      (measurableSet_le measurable_const (by fun_prop))
  have hZ_eq : ∀ c : ℝ, Pk.real {p : ℝ × ℝ | p.1 ≤ c} = cdf (gaussianReal 0 1) c := fun c => by
    rw [cdf_eq_real]
    exact hZ.measureReal_eq measurableSet_Iic
  have hgood_bounds : ∀ p : ℝ × ℝ, p ∉ B →
      0 < Real.sqrt (p.2 / k) ∧ xlo ≤ x * Real.sqrt (p.2 / k) ∧
        x * Real.sqrt (p.2 / k) ≤ xhi := by
    intro p hp
    simp only [B, Set.mem_ofPred_eq, not_le, abs_lt] at hp
    have hlo1 : 1 - ε < p.2 / k := by linarith
    have hhi1 : p.2 / k < 1 + ε := by linarith
    have h1m : 0 < 1 - ε := by linarith
    have hspos : 0 < Real.sqrt (p.2 / k) := Real.sqrt_pos.mpr (lt_trans h1m hlo1)
    have hslo : Real.sqrt (1 - ε) ≤ Real.sqrt (p.2 / k) := Real.sqrt_le_sqrt hlo1.le
    have hshi : Real.sqrt (p.2 / k) ≤ Real.sqrt (1 + ε) := Real.sqrt_le_sqrt hhi1.le
    refine ⟨hspos, ?_, ?_⟩
    · by_cases hx : 0 ≤ x
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hslo hx)
      · exact le_trans (min_le_right _ _)
          (mul_le_mul_of_nonpos_left hshi (le_of_not_ge hx))
    · by_cases hx : 0 ≤ x
      · exact le_trans (mul_le_mul_of_nonneg_left hshi hx) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hslo (le_of_not_ge hx)) (le_max_left _ _)
  -- Upper bound
  have hupper : cdf (studentTMeasure k) x ≤ cdf (gaussianReal 0 1) xhi +
      (chiSquareMeasure k).real {v : ℝ | ε ≤ |v / (k : ℝ) - 1|} := by
    rw [hcdf_eq, ← hZ_eq xhi, ← hB_eq]
    have hsub : {p : ℝ × ℝ | p.1 / Real.sqrt (p.2 / k) ≤ x} ⊆
        {p : ℝ × ℝ | p.1 ≤ xhi} ∪ B := by
      intro p hp
      by_cases hpB : p ∈ B
      · exact Or.inr hpB
      · left
        obtain ⟨hspos, _, hle⟩ := hgood_bounds p hpB
        exact le_trans ((div_le_iff₀ hspos).mp hp) hle
    exact le_trans (measureReal_mono hsub) (measureReal_union_le _ _)
  -- Lower bound
  have hlower : cdf (gaussianReal 0 1) xlo -
      (chiSquareMeasure k).real {v : ℝ | ε ≤ |v / (k : ℝ) - 1|} ≤ cdf (studentTMeasure k) x := by
    rw [hcdf_eq, ← hZ_eq xlo, ← hB_eq]
    have hsub : {p : ℝ × ℝ | p.1 ≤ xlo} ⊆
        {p : ℝ × ℝ | p.1 / Real.sqrt (p.2 / k) ≤ x} ∪ B := by
      intro p hp
      by_cases hpB : p ∈ B
      · exact Or.inr hpB
      · left
        obtain ⟨hspos, hge, _⟩ := hgood_bounds p hpB
        exact (div_le_iff₀ hspos).mpr (le_trans hp hge)
    have hle := le_trans (measureReal_mono hsub (measure_ne_top Pk _)) (measureReal_union_le _ _)
    linarith
  rw [Real.dist_eq, abs_lt]
  have hlo' := abs_lt.mp hcdf_lo
  have hhi' := abs_lt.mp hcdf_hi
  constructor <;> linarith

private lemma tendsto_cdfQuantile_studentTMeasure {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => cdfQuantile (studentTMeasure k) u) atTop
      (𝓝 (cdfQuantile (gaussianReal 0 1) u)) := by
  set z := cdfQuantile (gaussianReal 0 1) u
  have hz : cdf (gaussianReal 0 1) z = u :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero) hu
  have hstrict := strictMono_cdf_gaussianReal 0 one_ne_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : cdf (gaussianReal 0 1) (z - ε / 2) < u := by
    rw [← hz]; exact hstrict (by linarith)
  have hgt : u < cdf (gaussianReal 0 1) (z + ε / 2) := by
    rw [← hz]; exact hstrict (by linarith)
  have hev_lo : ∀ᶠ k in atTop, cdf (studentTMeasure k) (z - ε / 2) < u :=
    (tendsto_cdf_studentTMeasure (z - ε / 2)).eventually (gt_mem_nhds hlt)
  have hev_hi : ∀ᶠ k in atTop, u < cdf (studentTMeasure k) (z + ε / 2) :=
    (tendsto_cdf_studentTMeasure (z + ε / 2)).eventually (lt_mem_nhds hgt)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((hev_lo.and hev_hi).and (eventually_ge_atTop 1))
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨⟨h1, h2⟩, hk1⟩ := hK k hk
  have : IsProbabilityMeasure (studentTMeasure k) :=
    isProbabilityMeasure_studentTMeasure (by omega)
  have hle_hi : cdfQuantile (studentTMeasure k) u ≤ z + ε / 2 :=
    (cdfQuantile_le_iff (studentTMeasure k) hu).mpr h2.le
  have hgt_lo : z - ε / 2 < cdfQuantile (studentTMeasure k) u := by
    by_contra h
    have hle := (cdfQuantile_le_iff (studentTMeasure k) hu).mp (not_lt.mp h)
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## D. Consistency of sample standard deviation and Slutsky's theorem -/

private lemma sampleVarUnbiased_eq_centered {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (μ : ℝ) :
    sampleVarUnbiased x =
      ((n : ℝ) / ((n : ℝ) - 1)) *
        (((∑ i : Fin n, (x i - μ) ^ 2) / (n : ℝ)) - (sampleMean x - μ) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fintype.card_fin]
  set xbar := (∑ i : Fin n, x i) / (n : ℝ)
  have hsum : ∑ i : Fin n, (x i - xbar) ^ 2 =
      (∑ i : Fin n, (x i - μ) ^ 2) - (n : ℝ) * (xbar - μ) ^ 2 := by
    have h1 : ∀ i : Fin n, (x i - xbar) ^ 2 =
        (x i - μ) ^ 2 - 2 * (xbar - μ) * (x i - μ) + (xbar - μ) ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_dev : ∑ i : Fin n, (x i - μ) = (n : ℝ) * (xbar - μ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [xbar]
      field_simp [hn0]
    rw [hsum_dev]
    ring
  rw [hsum]
  field_simp [hn0, hn1]

private lemma ae_tendsto_sampleStdDev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => sampleStdDev (fun i : Fin n => X i ω)) atTop
      (𝓝 (Real.sqrt (variance (X 0) P))) := by
  set μ := ∫ z, X 0 z ∂P
  have hInt1 : Integrable (X 0) P := hSq.integrable one_le_two
  have hSqSub : MemLp (fun ω => X 0 ω - μ) 2 P := hSq.sub (memLp_const μ)
  have hInt2 : Integrable (fun ω => (X 0 ω - μ) ^ 2) P := hSqSub.integrable_sq
  have hSLLN1 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i ω) / (n : ℝ))
      atTop (𝓝 μ) :=
    strong_law_ae_real X hInt1 (fun _ _ hij => hIndep.indepFun hij) hIdent
  have hφ : Measurable (fun y : ℝ => (y - μ) ^ 2) := by fun_prop
  have hSLLN2 : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range n, (X i ω - μ) ^ 2) / (n : ℝ))
      atTop (𝓝 (∫ ω, (X 0 ω - μ) ^ 2 ∂P)) :=
    strong_law_ae_real (fun i ω => (X i ω - μ) ^ 2) hInt2
      (fun _ _ hij => (hIndep.indepFun hij).comp hφ hφ)
      (fun i => (hIdent i).comp hφ)
  have hvar_eq : (∫ ω, (X 0 ω - μ) ^ 2 ∂P) = variance (X 0) P :=
    (variance_eq_integral hSq.aemeasurable).symm
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hinv' : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using hinv.inv₀ one_ne_zero
    refine hinv'.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp [hn0, hn1]
  filter_upwards [hSLLN1, hSLLN2] with ω h1 h2
  rw [hvar_eq] at h2
  have hvar_tendsto : Tendsto (fun n : ℕ => sampleVarUnbiased (fun i : Fin n => X i ω))
      atTop (𝓝 (variance (X 0) P)) := by
    have hprod : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - 1)) *
        (((∑ i ∈ Finset.range n, (X i ω - μ) ^ 2) / (n : ℝ)) -
          ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - μ) ^ 2))
        atTop (𝓝 (1 * (variance (X 0) P - (μ - μ) ^ 2))) :=
      hratio.mul (h2.sub ((h1.sub tendsto_const_nhds).pow 2))
    simp only [sub_self, sq, mul_zero, sub_zero, one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [sampleVarUnbiased_eq_centered hn (fun i : Fin n => X i ω) μ,
      sampleMean_eq_sum_div, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun i => (X i ω - μ) ^ 2),
      Fin.sum_univ_eq_sum_range (fun i => X i ω)]
    simp_rw [sq]
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hvar_tendsto

private lemma hasLaw_sqrt_mul_gaussian {c : ℝ} (hc : 0 ≤ c) :
    HasLaw (fun x : ℝ => Real.sqrt c * x) (gaussianReal 0 c.toNNReal) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · ext
    simp [Real.sq_sqrt hc, Real.coe_toNNReal _ hc]

private lemma tendstoInDistribution_studentPivot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) (hVar : 0 < variance (X 0) P) :
    let μ := ∫ z, X 0 z ∂P
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        ((Real.sqrt (n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * μ)) /
          sampleStdDev (fun i : Fin n => X i ω))
      atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) := by
  intro μ
  set σ := Real.sqrt (variance (X 0) P)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hVar
  have hCLT : TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * μ))
      atTop (fun x : ℝ => σ * x) (fun _ => P) (gaussianReal 0 1) :=
    tendstoInDistribution_inv_sqrt_mul_sum_sub
      (hasLaw_sqrt_mul_gaussian (variance_nonneg (X 0) P)) hSq hIndep hIdent
  have hS_meas : ∀ n : ℕ, AEMeasurable (fun ω => sampleStdDev (fun i : Fin n => X i ω)) P := by
    intro n
    have hXi : ∀ i : Fin n, AEMeasurable (X i) P := fun i => (hIdent i).aemeasurable_fst
    unfold sampleStdDev
    simp_rw [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fintype.card_fin]
    fun_prop
  have hS_prob : TendstoInMeasure P
      (fun n ω => sampleStdDev (fun i : Fin n => X i ω)) atTop (fun _ => σ) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hS_meas n).aestronglyMeasurable)
      (ae_tendsto_sampleStdDev X hIndep hIdent hSq)
  have hSlutsky := hCLT.div_of_tendstoInMeasure_const hσ_pos.ne' hS_prob hS_meas
  refine hSlutsky.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun x => ?_)
  dsimp only [id]
  field_simp [hσ_pos.ne']

/-! ## E. Asymptotic coverage and main specification theorem -/

private lemma tendsto_pivot_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ}
    (hT : TendstoInDistribution T atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1))
    {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => P.real {ω | T n ω ∈ Set.Icc (-a) a}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-a) a))) := by
  have hns : NullSingletonClass (gaussianReal 0 (1 : NNReal)) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hnull : ((gaussianReal 0 1).map (id : ℝ → ℝ)) (frontier (Set.Icc (-a) a)) = 0 := by
    rw [Measure.map_id, frontier_Icc (by linarith : -a ≤ a)]
    exact measure_union_null (measure_singleton (-a)) (measure_singleton a)
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hT.tendsto hnull
  have hreal : Tendsto (fun n : ℕ => ((P.map (T n)) (Set.Icc (-a) a)).toReal) atTop
      (𝓝 (((gaussianReal 0 1).map (id : ℝ → ℝ) (Set.Icc (-a) a)).toReal)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hport
  simp only [Measure.map_id] at hreal
  refine hreal.congr' ?_
  filter_upwards with n
  rw [Measure.map_apply_of_aemeasurable (hT.1 n) measurableSet_Icc, measureReal_def]
  rfl

private lemma gaussianReal_Icc_eq {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real (Set.Icc (-a) a) =
      cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) (-a) := by
  have : NullSingletonClass (gaussianReal 0 (1 : NNReal)) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hIoc := (cdf (gaussianReal 0 1)).measure_Ioc (-a) a
  rw [measure_cdf] at hIoc
  rw [← measureReal_congr (Ioc_ae_eq_Icc' (measure_singleton (-a))),
    measureReal_def, hIoc, ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf _ (by linarith)))]

private lemma validationInterval_coverage_tendsto_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (model : ℝ) (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) (hVar : 0 < variance (X 0) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let μ := ∫ z, X 0 z ∂P
    Tendsto (fun n : ℕ => P.real {ω | model - μ ∈
      validationInterval model (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))}) atTop (𝓝 (1 - α)) := by
  intro μ
  set u := 1 - α / 2
  have hu : u ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
    dsimp only [u]; exact ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  set z := cdfQuantile (gaussianReal 0 1) u
  have hz_pos : 0 < z := cdfQuantile_gaussianReal_pos hu
  have hcdf_z : cdf (gaussianReal 0 1) z = u :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero) hu01
  have hIcc_z : (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α := by
    rw [gaussianReal_Icc_eq hz_pos.le, cdf_gaussianReal_neg, hcdf_z]
    dsimp only [u]; ring
  set T : ℕ → Ω → ℝ := fun n ω =>
    ((Real.sqrt (n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * μ)) /
      sampleStdDev (fun i : Fin n => X i ω)
  have hT := tendstoInDistribution_studentPivot X hIndep hIdent hSq hVar
  set σ := Real.sqrt (variance (X 0) P)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hVar
  have hS_meas : ∀ n : ℕ, AEMeasurable (fun ω => sampleStdDev (fun i : Fin n => X i ω)) P := by
    intro n
    have hXi : ∀ i : Fin n, AEMeasurable (X i) P := fun i => (hIdent i).aemeasurable_fst
    unfold sampleStdDev
    simp_rw [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fintype.card_fin]
    fun_prop
  have hS_prob : TendstoInMeasure P
      (fun n ω => sampleStdDev (fun i : Fin n => X i ω)) atTop (fun _ => σ) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hS_meas n).aestronglyMeasurable)
      (ae_tendsto_sampleStdDev X hIndep hIdent hSq)
  have hS_zero : Tendsto (fun n : ℕ =>
      P.real {ω | sampleStdDev (fun i : Fin n => X i ω) = 0}) atTop (𝓝 0) := by
    have hdist := (tendstoInMeasure_iff_dist.mp hS_prob) (σ / 2) (half_pos hσ_pos)
    have hreal : Tendsto (fun n : ℕ =>
        P.real {ω | σ / 2 ≤ dist (sampleStdDev (fun i : Fin n => X i ω)) σ}) atTop (𝓝 0) := by
      have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdist
      simpa [measureReal_def, Function.comp_def] using hto
    refine squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono fun ω hω => ?_) hreal
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    rw [hω, zero_sub, abs_neg, abs_of_pos hσ_pos]
    linarith
  have ht_lim : Tendsto (fun n : ℕ => cdfQuantile (studentTMeasure (n - 1)) u) atTop (𝓝 z) :=
    (tendsto_cdfQuantile_studentTMeasure hu01).comp (tendsto_sub_atTop_nat 1)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hcont_f : Continuous (fun a : ℝ => cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) (-a)) :=
    (continuous_cdf_gaussianReal 0 one_ne_zero).sub
      ((continuous_cdf_gaussianReal 0 one_ne_zero).comp continuous_neg)
  obtain ⟨η, hη, hη_f⟩ := Metric.continuousAt_iff.mp (hcont_f.continuousAt (x := z))
    (δ / 3) (by positivity)
  set ε := min (z / 2) (η / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hz_pos) (half_pos hη)
  have hzlo_nonneg : 0 ≤ z - ε := by linarith [min_le_left (z / 2) (η / 2)]
  have hzhi_nonneg : 0 ≤ z + ε := by linarith
  have hf_lo : |(gaussianReal 0 1).real (Set.Icc (-(z - ε)) (z - ε)) - (1 - α)| < δ / 3 := by
    rw [gaussianReal_Icc_eq hzlo_nonneg, ← hIcc_z, gaussianReal_Icc_eq hz_pos.le]
    have hdist : dist (z - ε) z < η := by
      rw [Real.dist_eq, show z - ε - z = -ε by ring, abs_neg, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
    have h := hη_f hdist
    rwa [Real.dist_eq] at h
  have hf_hi : |(gaussianReal 0 1).real (Set.Icc (-(z + ε)) (z + ε)) - (1 - α)| < δ / 3 := by
    rw [gaussianReal_Icc_eq hzhi_nonneg, ← hIcc_z, gaussianReal_Icc_eq hz_pos.le]
    have hdist : dist (z + ε) z < η := by
      rw [Real.dist_eq, show z + ε - z = ε by ring, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
    have h := hη_f hdist
    rwa [Real.dist_eq] at h
  have hev_t : ∀ᶠ n in atTop, |cdfQuantile (studentTMeasure (n - 1)) u - z| ≤ ε := by
    filter_upwards
      [Metric.tendsto_atTop.mp ht_lim ε hε_pos |> Filter.eventually_atTop.mpr] with n hn
    exact (Real.dist_eq _ _ ▸ hn).le
  have hev_lo : ∀ᶠ n in atTop,
      |P.real {ω | T n ω ∈ Set.Icc (-(z - ε)) (z - ε)} -
        (gaussianReal 0 1).real (Set.Icc (-(z - ε)) (z - ε))| < δ / 3 := by
    filter_upwards [Metric.tendsto_atTop.mp (tendsto_pivot_Icc hT hzlo_nonneg) (δ / 3)
      (by positivity) |> Filter.eventually_atTop.mpr] with n hn
    simpa [Real.dist_eq] using hn
  have hev_hi : ∀ᶠ n in atTop,
      |P.real {ω | T n ω ∈ Set.Icc (-(z + ε)) (z + ε)} -
        (gaussianReal 0 1).real (Set.Icc (-(z + ε)) (z + ε))| < δ / 3 := by
    filter_upwards [Metric.tendsto_atTop.mp (tendsto_pivot_Icc hT hzhi_nonneg) (δ / 3)
      (by positivity) |> Filter.eventually_atTop.mpr] with n hn
    simpa [Real.dist_eq] using hn
  have hev_s0 : ∀ᶠ n in atTop,
      P.real {ω | sampleStdDev (fun i : Fin n => X i ω) = 0} < δ / 3 := by
    filter_upwards [Metric.tendsto_atTop.mp hS_zero (δ / 3) (by positivity)
      |> Filter.eventually_atTop.mpr] with n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((((hev_t.and hev_lo).and (hev_hi.and hev_s0)).and (eventually_ge_atTop 2)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨⟨ht_close, hlo_n⟩, ⟨hhi_n, hs0_n⟩⟩, hn2⟩ := hN n hn
  set tn := cdfQuantile (studentTMeasure (n - 1)) u
  have htn_lo : z - ε ≤ tn := by linarith [(abs_le.mp ht_close).1]
  have htn_hi : tn ≤ z + ε := by linarith [(abs_le.mp ht_close).2]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hequiv : ∀ ω, sampleStdDev (fun i : Fin n => X i ω) ≠ 0 →
      (model - μ ∈ validationInterval model (fun i : Fin n => X i ω) tn ↔
        T n ω ∈ Set.Icc (-tn) tn) := by
    intro ω hsne
    have hspos : 0 < sampleStdDev (fun i : Fin n => X i ω) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsne)
    rw [mem_validationInterval_iff, validationErrorEstimate, sampleMean_eq_sum_div,
      Fintype.card_fin, Set.mem_Icc, ← abs_le]
    have hnum : (Real.sqrt (n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * μ) =
        Real.sqrt (n : ℝ) * ((∑ i : Fin n, X i ω) / (n : ℝ) - μ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hss : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnpos.le
      rw [← hss]
      field_simp [hsn.ne']
      rw [Real.sqrt_sq hsn.le]
    change |model - (∑ i : Fin n, X i ω) / (n : ℝ) - (model - μ)| ≤
        tn * sampleStdDev (fun i : Fin n => X i ω) / Real.sqrt (n : ℝ) ↔
      |((Real.sqrt (n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * μ)) /
        sampleStdDev (fun i : Fin n => X i ω)| ≤ tn
    rw [hnum, abs_div, abs_mul, abs_of_pos hsn, abs_of_pos hspos, div_le_iff₀ hspos,
      le_div_iff₀ hsn,
      show model - (∑ i : Fin n, X i ω) / (n : ℝ) - (model - μ) =
        -((∑ i : Fin n, X i ω) / (n : ℝ) - μ) by ring, abs_neg, mul_comm _ (Real.sqrt (n : ℝ))]
  -- Upper bound on coverage
  have hcov_le : P.real {ω | model - μ ∈ validationInterval model (fun i : Fin n => X i ω) tn} ≤
      P.real {ω | T n ω ∈ Set.Icc (-(z + ε)) (z + ε)} +
        P.real {ω | sampleStdDev (fun i : Fin n => X i ω) = 0} := by
    have hsub : {ω | model - μ ∈ validationInterval model (fun i : Fin n => X i ω) tn} ⊆
        {ω | T n ω ∈ Set.Icc (-(z + ε)) (z + ε)} ∪
          {ω | sampleStdDev (fun i : Fin n => X i ω) = 0} := by
      intro ω hω
      by_cases hs : sampleStdDev (fun i : Fin n => X i ω) = 0
      · exact Or.inr hs
      · left
        have hTmem := (hequiv ω hs).mp hω
        exact ⟨by linarith [hTmem.1], by linarith [hTmem.2]⟩
    exact le_trans (measureReal_mono hsub) (measureReal_union_le _ _)
  -- Lower bound on coverage
  have hcov_ge : P.real {ω | T n ω ∈ Set.Icc (-(z - ε)) (z - ε)} -
      P.real {ω | sampleStdDev (fun i : Fin n => X i ω) = 0} ≤
      P.real {ω | model - μ ∈ validationInterval model (fun i : Fin n => X i ω) tn} := by
    have hsub : {ω | T n ω ∈ Set.Icc (-(z - ε)) (z - ε)} ⊆
        {ω | model - μ ∈ validationInterval model (fun i : Fin n => X i ω) tn} ∪
          {ω | sampleStdDev (fun i : Fin n => X i ω) = 0} := by
      intro ω hω
      by_cases hs : sampleStdDev (fun i : Fin n => X i ω) = 0
      · exact Or.inr hs
      · left
        exact (hequiv ω hs).mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
    have hle := le_trans (measureReal_mono hsub (measure_ne_top P _)) (measureReal_union_le _ _)
    linarith
  rw [Real.dist_eq, abs_lt]
  have hlo_n' := abs_lt.mp hlo_n
  have hhi_n' := abs_lt.mp hhi_n
  have hf_lo' := abs_lt.mp hf_lo
  have hf_hi' := abs_lt.mp hf_hi
  constructor <;> linarith

set_option linter.unusedVariables false in
/-- **Coverage of the confidence-interval validation metric, as a statement.**
Confidence-interval validation metric at one operating condition. For a fixed deterministic
prediction `model` and the first `n ≥ 2` experimental measurements, the estimated error is
`model - sampleMean x` and the true error is `model - μ`, where `μ` is the population mean.
The interval is centered at the estimate with half-width `t * sampleStdDev x / √n`, using the
upper `α/2` Student t critical point with `n - 1` degrees of freedom, for `0 < α < 1`.
It is the reflection of the chemistry t-interval and has the same coverage event.

For i.i.d. measurements with finite, positive variance its coverage tends to `1 - α`.
For the nondegenerate normal model, coverage is exactly `1 - α` at every `n ≥ 2`;
both endpoint events have probability zero, so strict and closed intervals have equal coverage.
The source's 90 percent interval is the instance `α = 1 / 10`.

The prediction `model` is fixed; `μ` is the mean of the experimental distribution. The displayed
half-width expresses symmetry and the `s / √n` scale, without asserting
monotonicity of the intervals across realized samples.

Source: W. L. Oberkampf and M. F. Barone, *Measures of Agreement Between Computation and
Experiment: Validation Metrics*, SAND2005-4302 (2005), §4.1.1–4.1.2, equations (7), (9),
(14), and (15); *Journal of Computational Physics* 217(1) (2006), 5–36,
doi:10.1016/j.jcp.2006.03.037. <https://www.osti.gov/servlets/purl/876365> -/
theorem validationInterval_metric_spec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (model : ℝ) (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) (hVar : 0 < variance (X 0) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let μ := ∫ z, X 0 z ∂P
    (∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ),
      let t := cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2)
      let s := sampleStdDev x
      let e := model - sampleMean x
      let w := t * s / Real.sqrt (n : ℝ)
      validationErrorEstimate model x = e ∧
      validationInterval model x t = Set.Icc (e - w) (e + w) ∧
      validationInterval model x t =
        (fun y : ℝ => model - y) '' tInterval (sampleMean x) s n t ∧
      (model - μ ∈ validationInterval model x t ↔
        μ ∈ tInterval (sampleMean x) s n t)) ∧
    (∀ (v : NNReal) (hv : v ≠ 0) (hNormal : HasLaw (X 0) (gaussianReal μ v) P)
      (n : ℕ) (hn : 2 ≤ n),
      let t := cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2)
      P.real {ω | model - μ ∈
        validationInterval model (fun i : Fin n => X i ω) t} = 1 - α ∧
      P {ω |
        let x := fun i : Fin n => X i ω
        let e := validationErrorEstimate model x
        let w := t * sampleStdDev x / Real.sqrt (n : ℝ)
        model - μ = e - w ∨ model - μ = e + w} = 0 ∧
      P.real {ω |
        let x := fun i : Fin n => X i ω
        let e := validationErrorEstimate model x
        let w := t * sampleStdDev x / Real.sqrt (n : ℝ)
        model - μ ∈ Set.Ioo (e - w) (e + w)} = 1 - α) ∧
    Tendsto (fun n : ℕ => P.real {ω | model - μ ∈
      validationInterval model (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))}) atTop (𝓝 (1 - α)) := by
  intro μ
  refine ⟨?_, ?_, validationInterval_coverage_tendsto_aux model X hIndep hIdent hSq hVar hα⟩
  · intro n _ x
    exact validationInterval_algebra model μ n x _
  · intro v hv hNormal n hn
    have hLaw := hasLaw_fin_pi_of_iid hIndep hIdent hNormal n
    exact ⟨validationInterval_coverage_normal hn model μ hv hα hLaw,
      normal_boundary_measure_zero model μ hv hn hLaw _,
      normal_open_coverage_eq model μ hv hn hLaw hα⟩

end PhyslibExt.ValidationConfidenceInterval
