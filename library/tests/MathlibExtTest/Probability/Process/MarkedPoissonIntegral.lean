/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.MarkedPoissonIntegral

/-!
# Counting a mark on the interval between times one and two

The decision to count is made at time one. The test proves predictability and the integrability
bound for this integrand, without assuming either as a premise.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

attribute [local instance] Measure.Subtype.measureSpace

local notation "T₊" => Ioi (0 : ℝ)
local notation "W[" s "," t "]" => ((Subtype.val : T₊ → ℝ) ⁻¹' Ioc (s : ℝ) (t : ℝ))

namespace MathlibExtTest.MarkedPoissonIntegral

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]

/-- **Compensated counts on a selected time interval.** For a finite-intensity mark set $B$ and
an event $A$ known at time one, the compensated integral of $\mathbf 1_{A\times(1,2]\times B}$
is a martingale on the entire nonnegative time axis.

Source: [A. Eberle, *Stochastic Analysis* (§2.2, Theorem 2.10)][eberle2019stochastic]. -/
public theorem rectangle_martingale {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure S} [SigmaFinite ν] {N : ℝ≥0 → Ω → Measure S} (hN : IsPoissonPointProcess N ν P)
    {K : Ω → Measure (T₊ × S)}
    (hK : ∀ (a b : ℝ≥0), a ≤ b → ∀ B, MeasurableSet B → ν B < ∞ →
      ∀ ω, K ω (W[a,b] ×ˢ B) = N b ω B - N a ω B)
    (had : ∀ t B, MeasurableSet B → Measurable[ℱ t] (fun ω ↦ N t ω B))
    (hind : ∀ (a b : ℝ≥0), a ≤ b → ∀ B, MeasurableSet B → ν B < ∞ →
      Indep (.comap (fun ω ↦ N b ω B - N a ω B) inferInstance) (ℱ a) P)
    {A : Set Ω} (hA : MeasurableSet[ℱ 1] A) {B : Set S} (hB : MeasurableSet B) (hf : ν B < ∞) :
    let G := (A ×ˢ (W[1,2] ×ˢ B)).indicator (fun _ ↦ (1 : ℝ))
    Martingale (fun t (ω : NullMeasurableSpace Ω P) ↦
      compensatedMarkedPoissonIntegral K ν G t.val ω)
      (completedFiltrationBefore ℱ P ∞) P.completion := by
  intro G
  have hD : MeasurableSet[markedPredictable ℱ S] (A ×ˢ (W[1,2] ×ˢ B)) :=
    MeasurableSpace.measurableSet_generateFrom ⟨1, 2, A, B, by norm_num, hA, hB, by norm_num⟩
  apply (hN.martingale_compensatedMarkedIntegral hK had hind (measurable_const.indicator hD) ?_).2
  let C := W[1,2] ×ˢ B
  let μ := (volume : Measure T₊).prod ν
  have hC : MeasurableSet C := (measurable_subtype_coe measurableSet_Ioc).prod hB
  have hμ : μ C ≠ ∞ := by
    rw [show μ C = volume W[1,2] * ν B from Measure.prod_prod ..,
      volume_preimage_coe measurableSet_Ioi.nullMeasurableSet measurableSet_Ioc]
    exact ENNReal.mul_ne_top ((measure_mono inter_subset_left).trans_lt
      (by simp : volume (Ioc (1 : ℝ) 2) < ∞)).ne hf.ne
  apply (lt_of_le_of_lt (lintegral_mono (g := fun _ ↦ μ C) fun ω ↦ ?_) ?_).ne
  · simpa using hμ.lt_top
  · calc
      _ ≤ ∫⁻ z, C.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μ := by
        apply lintegral_mono' Measure.restrict_le_self
        intro z
        change ‖(A ×ˢ C).indicator (fun _ ↦ (1 : ℝ)) (ω, z)‖ₑ ≤ C.indicator (fun _ ↦ 1) z
        by_cases hω : ω ∈ A <;> by_cases hz : z ∈ C <;> simp [indicator, mem_prod, hω, hz]
      _ = μ C := by rw [lintegral_indicator_const hC, one_mul]

/-- **Endpoint counts.** On $A$, integrating $\mathbf 1_{A\times(1,2]\times B}$ gives zero at
time one and the real mass of $(1,2]\times B$ at time two.

Source: [A. Eberle, *Stochastic Analysis* (§2.2, (2.13))][eberle2019stochastic]. -/
public theorem rectangle_endpoints (K : Ω → Measure (T₊ × S)) {A : Set Ω} {B : Set S}
    (hB : MeasurableSet B) {ω : Ω} (hω : ω ∈ A) :
    let G := (A ×ˢ (W[1,2] ×ˢ B)).indicator (fun _ ↦ (1 : ℝ))
    markedPoissonIntegral K G 1 ω = 0 ∧
      markedPoissonIntegral K G 2 ω = (K ω).real (W[1,2] ×ˢ B) := by
  intro G
  have hstep (t : ℝ≥0) := markedPoissonIntegral_rectangle K A hB 1 2 t ω
  constructor
  · simpa [G, hω] using hstep 1
  · simpa [G, hω] using hstep 2

end MathlibExtTest.MarkedPoissonIntegral
