/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExtremeValue.IidMaximum
import Mathlib.Probability.Independence.InfinitePi

namespace MathlibExt.Probability.IidMaximumWanted.Test

open MeasureTheory ProbabilityTheory Filter Topology

/-- The uniform law on `[0, 1]`. -/
private noncomputable abbrev U01 : Measure ℝ := (volume : Measure ℝ)[|Set.Icc 0 1]

private instance : IsProbabilityMeasure U01 :=
  cond_isProbabilityMeasure_of_finite (by simp) (by simp)

private lemma U01_Iic {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : U01.real (Set.Iic s) = s := by
  have hset : Set.Icc (0 : ℝ) 1 ∩ Set.Iic s = Set.Icc 0 s := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩
      exact ⟨h0, h⟩
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, h.trans hs1⟩, h⟩
  rw [measureReal_def, cond_apply measurableSet_Icc, hset]
  simp [hs0]

/-- An i.i.d. uniform sequence: the coordinates of the infinite product of uniform laws. -/
private lemma unif_coord (i : ℕ) :
    pdf.IsUniform (fun ω : ℕ → ℝ => ω i) (Set.Icc (0 : ℝ) 1)
      (Measure.infinitePi fun _ => U01) :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

private lemma indep_coord :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) (Measure.infinitePi fun _ => U01) :=
  iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

/-- Positive test for `iid_maximum_cdf`: for two independent uniform coordinates on `[0, 1]`,
the maximum is at most `1/2` with probability `(1/2)^2 = 1/4`. -/
example : (Measure.pi fun _ : Fin 2 => U01).real
    {ω | ⨆ i, ω i ≤ (1 / 2 : ℝ)} = 1 / 4 := by
  have hident : ∀ i : Fin 2, IdentDistrib (fun ω : Fin 2 → ℝ => ω i)
      (fun ω : Fin 2 → ℝ => ω ⟨0, by norm_num⟩)
      (Measure.pi fun _ => U01) (Measure.pi fun _ => U01) := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply _).aemeasurable, by
      change (Measure.pi fun _ : Fin 2 => U01).map (Function.eval i) =
        (Measure.pi fun _ : Fin 2 => U01).map (Function.eval ⟨0, by norm_num⟩)
      rw [(measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ _).map_eq]⟩
  have h := (iid_maximum_cdf (Measure.pi fun _ : Fin 2 => U01) 2 (by norm_num)
    (fun i ω => ω i) (fun i => measurable_pi_apply i)
    (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id) hident).1 (1 / 2)
  rw [h]
  have h0 : (Measure.pi fun _ : Fin 2 => U01).real {ω | ω ⟨0, by norm_num⟩ ≤ (1 / 2 : ℝ)} =
      1 / 2 := by
    rw [measureReal_def, show {ω : Fin 2 → ℝ | ω ⟨0, by norm_num⟩ ≤ (1 / 2 : ℝ)} =
      (fun ω : Fin 2 → ℝ => ω ⟨0, by norm_num⟩) ⁻¹' Set.Iic (1 / 2) from rfl,
      ← Measure.map_apply (measurable_pi_apply _) measurableSet_Iic,
      (measurePreserving_eval _ _).map_eq, ← measureReal_def, U01_Iic (by norm_num) (by norm_num)]
  rw [h0]
  norm_num

/-- Positive test for `iid_maximum_tendsto_exp_neg_iff` (with `τ = 0`): for an i.i.d. uniform
sequence on `[0, 1]` and the constant cutoff `1`, `n (1 - F 1) = 0`, so the probability that the
maximum of the first `n` is at most `1` tends to `e^0 = 1`. -/
example : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => U01).real
    {ω | ⨆ i : Fin n, ω i ≤ (1 : ℝ)}) atTop (𝓝 1) := by
  have hident : ∀ i, IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω => ω 0)
      (Measure.infinitePi fun _ => U01) (Measure.infinitePi fun _ => U01) := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hF : (Measure.infinitePi fun _ => U01).real {ω | ω 0 ≤ (1 : ℝ)} = 1 := by
    rw [measureReal_def, show {ω : ℕ → ℝ | ω 0 ≤ (1 : ℝ)} =
      (fun ω : ℕ → ℝ => ω 0) ⁻¹' Set.Iic 1 from rfl,
      ← Measure.map_apply (measurable_pi_apply _) measurableSet_Iic,
      Measure.infinitePi_map_eval, ← measureReal_def, U01_Iic (by norm_num) le_rfl]
  have h := (iid_maximum_tendsto_exp_neg_iff (Measure.infinitePi fun _ => U01)
    (fun i ω => ω i) (fun i => measurable_pi_apply i) indep_coord hident (fun _ => 1) 0
    le_rfl).2 (by simp [hF])
  simpa using h

/-- Positive test for `uniform_maximum_endpoint_limit` with `x = -1`: for an i.i.d. uniform
sequence on `[0, 1]`, `P(n (M_n - 1) ≤ -1) → e⁻¹`. -/
example : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => U01).real
    {ω | (n : ℝ) * ((⨆ i : Fin n, ω i) - 1) ≤ -1}) atTop (𝓝 (Real.exp (-1))) :=
  uniform_maximum_endpoint_limit (Measure.infinitePi fun _ : ℕ => U01)
    (fun i ω => ω i) (fun i => measurable_pi_apply i)
    indep_coord unif_coord (-1) (by norm_num)

/-- Negative boundary test for `iid_maximum_cdf`: two copies of the same uniform variable on
`[0, 1]` are identically distributed but not independent, and the probability that their maximum
is at most `1/2` is `1/2`, not `(1/2)^2`. -/
example : U01.real {ω | ⨆ _i : Fin 2, ω ≤ (1 / 2 : ℝ)} ≠
    U01.real {ω | ω ≤ (1 / 2 : ℝ)} ^ 2 := by
  simp only [ciSup_const]
  rw [show {ω : ℝ | ω ≤ (1 / 2 : ℝ)} = Set.Iic (1 / 2) from rfl,
    U01_Iic (by norm_num) (by norm_num)]
  norm_num

end MathlibExt.Probability.IidMaximumWanted.Test
