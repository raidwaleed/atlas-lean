/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.BrownianQuadraticVariation
import MathlibExt.Probability.Process.GirsanovBoundedDrift

/-!
# Tests for Girsanov's theorem for bounded progressive drift

* An adapted process whose increments `B t - B s` for `s ≤ t` are independent of `F s` with laws
  `N(0, t - s)`, and whose paths are all continuous and start at `0`, satisfies the Brownian
  hypotheses. All paths of the shifted process are then continuous and start at `0`.
* On the events known at time `t ≤ T` the density of the new measure is `Z t`.
* For a constant drift the theorem gives the exponential density of the Cameron–Martin formula.
* The theorem applies to an actual Brownian motion with its natural filtration and to a drift that
  depends on the path.
* The bound `|α| / 2` for genic selection is attained at frequency `1 / 2`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Process.GirsanovBoundedDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {B θ : ℝ≥0 → Ω → ℝ}

/-- An adapted process that starts at `0`, has continuous paths, and whose increments are
independent of the past with law `N(0, t - s)` is a Brownian motion. -/
theorem isBrownianReal_of_increments [IsProbabilityMeasure P] (hBF : Adapted F B)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (h0 : ∀ ω, B 0 ω = 0)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P)
    (hlaw : ∀ s t, s ≤ t → HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (t - s)) P) :
    IsBrownianReal B P := by
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun t ↦ ?_) ?_, .of_forall hc⟩
  · simpa [h0] using hlaw 0 t zero_le
  · refine .of_nat fun t ht _ ↦ ?_
    rw [iIndepFun_iff]
    intro A E
    induction A using Finset.induction_on_max with
    | empty => simp
    | insert k J hlt ih =>
      intro hE
      have hJ (j : ℕ) (hj : j ∈ J) := hE j (Finset.mem_insert_of_mem hj)
      have hpast : MeasurableSet[F (t k)] (⋂ j ∈ J, E j) := by
        refine J.measurableSet_biInter fun j hj ↦ ?_
        have hm : Measurable[F (t k)] fun ω ↦ B (t (j + 1)) ω - B (t j) ω :=
          ((hBF _).mono (F.mono (ht (hlt j hj))) le_rfl).sub
            ((hBF _).mono (F.mono (ht (hlt j hj).le)) le_rfl)
        exact hm.comap_le _ (hJ j hj)
      rw [Finset.set_biInter_insert, Finset.prod_insert fun hk ↦ (hlt k hk).false, ← ih hJ]
      exact (Indep_iff _ _ _).1 (hInd _ _ (ht k.le_succ)) _ _
        (hE k (Finset.mem_insert_self _ _)) hpast

/-- The theorem for a Brownian motion all of whose paths are continuous and start at `0`: the
shifted process has the same properties under the new measure, up to time `T`. -/
example [IsProbabilityMeasure P] (hBF : Adapted F B) (hc : ∀ ω, Continuous fun t ↦ B t ω)
    (h0 : ∀ ω, B 0 ω = 0)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P)
    (hlaw : ∀ s t, s ≤ t → HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (t - s)) P)
    (hθ : IsProgressive F θ) {C : ℝ} (hC : ∀ s ω, |θ s ω| ≤ C) {T : ℝ≥0} (hT : 0 < T) :
    let Q := P.withDensity fun ω ↦ ENNReal.ofReal
      (Real.exp (itoIntegral P F B θ T ω - (∫ s in (0 : ℝ)..T, θ s.toNNReal ω ^ 2) / 2))
    let W := fun (t : ℝ≥0) ω ↦ B t ω - ∫ s in (0 : ℝ)..t, θ s.toNNReal ω
    Adapted F W ∧ (∀ ω, Continuous fun t ↦ W t ω) ∧ (∀ ω, W 0 ω = 0) ∧
      ∀ s t, s ≤ t → t ≤ T →
        Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) Q ∧
          HasLaw (fun ω ↦ W t ω - W s ω) (gaussianReal 0 (t - s)) Q := by
  obtain ⟨⟨-, -, hW, -, h, h'⟩, -⟩ :=
    (isBrownianReal_of_increments hBF hc h0 hInd hlaw).girsanov_of_abs_le hBF hInd hθ hC hT
  exact ⟨hW, fun ω ↦ (h' ω).2 (hc ω), fun ω ↦ (h' ω).1.trans (h0 ω),
    fun s t hst htT ↦ ⟨(h s t hst htT).1, (h s t hst htT).2.1⟩⟩

/-- For `t ≤ T` the density of the new measure on the events known at time `t` is `Z t`. -/
example (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (hθ : IsProgressive F θ) {C : ℝ} (hC : ∀ s ω, |θ s ω| ≤ C) {t T : ℝ≥0}
    (hT : 0 < T) (htT : t ≤ T) {A : Set Ω} (hA : MeasurableSet[F t] A) :
    let Z := fun (t : ℝ≥0) ω ↦
      Real.exp (itoIntegral P F B θ t ω - (∫ s in (0 : ℝ)..t, θ s.toNNReal ω ^ 2) / 2)
    P.withDensity (fun ω ↦ ENNReal.ofReal (Z T ω)) A = ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂P := by
  intro Z
  have := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨⟨hZ, -⟩, -⟩ := hB.girsanov_of_abs_le hBF hInd hθ hC hT
  have h (s : ℝ≥0) : ∫⁻ ω in A, ENNReal.ofReal (Z s ω) ∂P = ENNReal.ofReal (∫ ω in A, Z s ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hZ.integrable s).integrableOn
      (.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
  rw [withDensity_apply _ (F.le t _ hA), h, h, hZ.setIntegral_eq htT hA]

/-- For a constant drift `μ` the density is `exp (μ B_T - μ² T / 2)`, and `B_T - μ T` has law
`N(0, T)` for it. -/
example (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (μ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    HasLaw (fun ω ↦ B T ω - μ * T) (gaussianReal 0 T)
      (P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (μ * B T ω - μ ^ 2 * T / 2))) := by
  have h0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hdens : (P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (μ * B T ω - μ ^ 2 * T / 2))) =
      P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (itoIntegral P F B (fun _ _ ↦ μ) T ω -
        (∫ _ in (0 : ℝ)..T, μ ^ 2) / 2)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [itoIntegral_deterministic_eq hB hBF hInd (g := fun _ ↦ μ) contDiff_const T,
      h0] with ω hI h0
    simp [hI, h0, mul_comm]
  obtain ⟨⟨-, -, -, -, h, -⟩, -⟩ :=
    hB.girsanov_of_abs_le hBF hInd (isProgressive_const F μ) (fun _ _ ↦ le_rfl) hT
  rw [hdens]
  refine (tsub_zero T ▸ (h 0 T zero_le le_rfl).2.1).congr ?_
  filter_upwards [withDensity_absolutelyContinuous P _ h0] with ω h0
  simp [h0, mul_comm]

/-- There is a Brownian motion `B` for a filtration to which the theorem applies with the drift
`cos (B s)`: for the density of the theorem, `B 1 - ∫₀¹ cos (B s) ds` has law `N(0, 1)`. -/
example : ∃ (P : Measure (ℝ≥0 → ℝ)) (F : Filtration ℝ≥0 inferInstance)
    (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ), IsBrownianReal B P ∧ Adapted F B ∧
      HasLaw (fun ω ↦ B 1 ω - ∫ s in (0 : ℝ)..1, Real.cos (B s.toNNReal ω)) (gaussianReal 0 1)
        (P.withDensity fun ω ↦ ENNReal.ofReal
          (Real.exp (itoIntegral P F B (fun s ω ↦ Real.cos (B s ω)) 1 ω -
            (∫ s in (0 : ℝ)..1, Real.cos (B s.toNNReal ω) ^ 2) / 2))) := by
  obtain ⟨P, h⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B, hm, hc, -, hB⟩ := h.exists_isBrownianReal_modification fun t ↦ measurable_pi_apply t
  have hBF := adapted_natural_of_measurable hm
  have hθ : IsProgressive (Filtration.natural B fun t ↦ (hm t).stronglyMeasurable)
      fun s ω ↦ Real.cos (B s ω) := fun T ↦ Real.measurable_cos.comp
    ((hBF.stronglyAdapted.isStronglyProgressive_of_continuous hc).isProgressive T)
  obtain ⟨⟨-, -, -, -, h, -⟩, -⟩ := hB.girsanov_of_abs_le hBF
    (hB.toIsPreBrownianReal.indep_natural hm) hθ (fun s ω ↦ Real.abs_cos_le_one _) one_pos
  refine ⟨P, _, B, hB, hBF, (tsub_zero (1 : ℝ≥0) ▸ (h 0 1 zero_le_one le_rfl).2.1).congr ?_⟩
  filter_upwards [(withDensity_absolutelyContinuous P _).ae_le
    hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
  simp [h0]

/-- The bound `|α| / 2` in the case of genic selection is attained at frequency `1 / 2`. -/
example (α : ℝ) : |α * (1 / 2) * (1 - 1 / 2) / √(1 / 2 * (1 - 1 / 2))| = |α| / 2 := by
  have h : √((1 : ℝ) / 2 * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 : ℝ) / 2 * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h, show α * (1 / 2) * (1 - 1 / 2) / (1 / 2) = α / 2 by ring, abs_div, abs_two]

/-- For a selection coefficient `α` and a progressively measurable frequency process `X`, the
theorem applies to the drift `α √(X (1 - X))`, with the bound `|α| / 2`. -/
example (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (α : ℝ) {X : ℝ≥0 → Ω → ℝ} (hX : IsProgressive F X)
    (hX' : ∀ s ω, X s ω ∈ Set.Icc (0 : ℝ) 1) {T : ℝ≥0} (hT : 0 < T) :
    IsProbabilityMeasure (P.withDensity fun ω ↦ ENNReal.ofReal
      (Real.exp (itoIntegral P F B (fun s ω ↦ α * X s ω * (1 - X s ω) /
          √(X s ω * (1 - X s ω))) T ω -
        (∫ s in (0 : ℝ)..T, (α * X s.toNNReal ω * (1 - X s.toNNReal ω) /
          √(X s.toNNReal ω * (1 - X s.toNNReal ω))) ^ 2) / 2))) := by
  obtain ⟨-, h, -⟩ :=
    hB.girsanov_of_abs_le hBF hInd (isProgressive_const F 0) (fun _ _ ↦ le_rfl) hT
  obtain ⟨hr, hr'⟩ := (h α).2 X hX hX'
  exact (hB.girsanov_of_abs_le hBF hInd hr hr' hT).1.2.1

end MathlibExtTest.Probability.Process.GirsanovBoundedDrift
