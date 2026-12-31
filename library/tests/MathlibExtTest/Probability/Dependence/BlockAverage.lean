/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Dependence.BlockAverage

/-! # One observation and zero dependence range -/

open MathlibExt MeasureTheory ProbabilityTheory Finset
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n M : ℕ} {X : ℕ → Ω → Fin n → ℝ} {m : Fin n → ℝ} {Γ : ℕ → Matrix (Fin n) (Fin n) ℝ}
  (hX : ∀ i, Measurable (X i) ∧ ∀ r, MemLp (fun ω ↦ X i ω r) 2 μ ∧ (∫ ω, X i ω r ∂μ) = m r)
  (hΓ : ∀ i d r s, cov[fun ω ↦ X i ω r, fun ω ↦ X (i + d) ω s; μ] = Γ d r s)

include hX hΓ

-- The only lag strictly between -1 and 1 is zero, regardless of the starting index.
example (hd : ∀ t : ℕ, IndepFun (fun ω (i : {i : ℕ // i ≤ t}) ↦ X i.1 ω)
    (fun ω (j : {j : ℕ // t + M < j}) ↦ X j.1 ω) μ) (a : ℕ) (r s : Fin n) :
    cov[fun ω ↦ X a ω r, fun ω ↦ X a ω s; μ] = Γ 0 r s := by
  have h := ((covariance_average_finite_dependence hX hd hΓ).2.2.1 a 1 le_rfl).2.1 r s
  have hI : Ioo (-1 : ℤ) 1 = {0} := by ext; simp; omega
  simpa [hI] using h

-- With M = 0 the entrywise error vanishes for every positive window length.
example (hd : ∀ t : ℕ, IndepFun (fun ω (i : {i : ℕ // i ≤ t}) ↦ X i.1 ω)
    (fun ω (j : {j : ℕ // t < j}) ↦ X j.1 ω) μ) (a l : ℕ) (hl : 1 ≤ l) (r s : Fin n) :
    (l : ℝ) * cov[fun ω ↦ (∑ i ∈ range l, X (a + i) ω r) / l,
      fun ω ↦ (∑ i ∈ range l, X (a + i) ω s) / l; μ] = Γ 0 r s := by
  obtain ⟨_, heq, _, hb⟩ :=
    (covariance_average_finite_dependence (M := 0) hX hd hΓ).2.2.1 a l hl
  rw [heq r s]
  simpa [Matrix.sub_apply, sub_eq_zero] using hb r s
