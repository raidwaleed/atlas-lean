/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # From a bound on the positive real axis to a complex neighborhood -/

open Filter Metric Set
open scoped Topology

namespace MathlibExt

/-- Let `m ≥ 1` and let `F` be holomorphic on the complex disc of radius `R > 0` about zero.
Suppose `C, δ > 0` and every real `h` with `0 < h < δ` lies in the disc and satisfies
`‖F h‖ ≤ C * h^m`. Then `‖F z‖ ≤ C' * ‖z‖^m` throughout some complex disc `‖z‖ < ρ`,
including its center, for some `C', ρ > 0`.

The positive order `_hm` and the inclusion of the real interval in the disc are retained
from the statement. The local argument also works for order zero and only uses the estimate
on sufficiently small positive inputs. -/
public theorem analytic_bound_of_real_ray :
    (∀ (m : ℕ) (F : ℂ → ℂ) (R C δ : ℝ), 1 ≤ m → 0 < R → DifferentiableOn ℂ F (Metric.ball 0 R) →
      0 < C → 0 < δ → (∀ h ∈ Ioo 0 δ, (h : ℂ) ∈ Metric.ball 0 R ∧ ‖F h‖ ≤ C * h ^ m) →
      ∃ C' ρ : ℝ, 0 < C' ∧ 0 < ρ ∧ ∀ z : ℂ, ‖z‖ < ρ → ‖F z‖ ≤ C' * ‖z‖ ^ m) := by
  intro m F R C δ _hm hR hF hC hδ hray
  suffices ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ‖F z‖ ≤ B * ‖z‖ ^ m by
    obtain ⟨B, hB, hev⟩ := this
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hev
    exact ⟨B, min ρ R, hB, lt_min hρ hR, fun z hz =>
      hball (mem_ball_zero_iff.mpr (lt_min_iff.mp hz).1)⟩
  by_cases hzero : ∀ᶠ z in 𝓝 (0 : ℂ), F z = 0
  · refine ⟨C, hC, ?_⟩
    filter_upwards [hzero] with z hz
    rw [hz, norm_zero]
    positivity
  have ha := hF.analyticAt (ball_mem_nhds 0 hR)
  obtain ⟨n, G, hG, hne, heq⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hzero
  have hmn : m ≤ n := by
    by_contra! hnm
    -- After cancellation on the positive ray, the remaining factor would tend to zero.
    have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hcast : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_ofReal_iff.mpr ht
    have hub : Tendsto (fun h : ℝ => C * h ^ (m - n)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (Nat.sub_ne_zero_of_lt hnm)] using (ht.pow (m - n)).const_mul C
    apply (norm_pos_iff.mpr hne).not_ge
    refine le_of_tendsto_of_tendsto (hG.continuousAt.tendsto.comp hcast).norm hub ?_
    filter_upwards [Ioo_mem_nhdsGT hδ, hcast.eventually heq] with h hh he
    have hb := (hray h hh).2
    rw [he, sub_zero, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.1.le] at hb
    apply (mul_le_mul_iff_right₀ (pow_pos hh.1 n)).mp
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hnm.le]
    exact hb
  refine ⟨‖G 0‖ + C, by positivity, ?_⟩
  have hb := hG.continuousAt.tendsto.norm.eventually_lt_const (lt_add_of_pos_right _ hC)
  filter_upwards [heq, hb, ball_mem_nhds (0 : ℂ) one_pos] with z he hz hz₁
  rw [he, sub_zero, norm_smul, norm_pow, mul_comm]
  exact mul_le_mul hz.le (pow_le_pow_of_le_one (norm_nonneg z)
    (mem_ball_zero_iff.mp hz₁).le hmn) (by positivity) (by positivity)

end MathlibExt
