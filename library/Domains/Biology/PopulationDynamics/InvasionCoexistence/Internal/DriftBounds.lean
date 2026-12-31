/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Basic
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Moment bounds from a geometric drift
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {W : State n m → ℝ} {T : ℝ≥0} {κ L D : ℝ}

/- The moment of the drift function at time `t`. -/
noncomputable def moment (K : ℝ≥0 → Kernel (State n m) (State n m)) (W : State n m → ℝ)
    (t : ℝ≥0) (z : State n m) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (W y) ∂K t z

private theorem moment_add_le (hK : Solves d K) (hI : ∀ t, ∀ z ∈ inner n m, K t z (inner n m)ᶜ = 0)
    (hW : Measurable W) {t : ℝ≥0} {a b : ℝ≥0∞}
    (h : ∀ y ∈ inner n m, moment K W t y ≤ a * ENNReal.ofReal (W y) + b)
    (s : ℝ≥0) {z : State n m} (hz : z ∈ inner n m) :
    moment K W (s + t) z ≤ a * moment K W s z + b := by
  have := hK.markov s
  have hm : Measurable fun y => ENNReal.ofReal (W y) := hW.ennreal_ofReal
  unfold moment
  rw [hK.add, Kernel.lintegral_comp _ _ _ hm]
  have hae : ∀ᵐ y ∂K s z, y ∈ inner n m := by
    rw [ae_iff]; exact hI s z hz
  refine (lintegral_mono_ae (hae.mono fun y hy => h y hy)).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hm]
  simp

private theorem Drift.moment_step (hW : Drift K W T κ L D) {z : State n m} (hz : z ∈ inner n m) :
    moment K W T z ≤ ENNReal.ofReal κ * ENNReal.ofReal (W z) + ENNReal.ofReal L := by
  obtain ⟨hi, hb⟩ := hW.step z hz
  unfold moment
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hW.nonneg),
    ← ENNReal.ofReal_mul hW.rate_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg hW.rate_nonneg (hW.nonneg z)) hW.const_nonneg]
  exact ENNReal.ofReal_le_ofReal hb

private theorem Drift.moment_short (hW : Drift K W T κ L D) {t : ℝ≥0} (ht : t ≤ T) {z : State n m}
    (hz : z ∈ inner n m) :
    moment K W t z ≤ ENNReal.ofReal D * ENNReal.ofReal (W z) + ENNReal.ofReal D := by
  obtain ⟨hi, hb⟩ := hW.short t ht z hz
  have hD : 0 ≤ D := by
    have h₀ : 0 ≤ ∫ y, W y ∂K t z := integral_nonneg hW.nonneg
    exact nonneg_of_mul_nonneg_left (h₀.trans hb) (by linarith [hW.nonneg z])
  unfold moment
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hW.nonneg), ← ENNReal.ofReal_mul hD,
    ← ENNReal.ofReal_add (mul_nonneg hD (hW.nonneg z)) hD]
  exact ENNReal.ofReal_le_ofReal (hb.trans_eq (by ring))

/- Geometric decay along the multiples of the drift time. -/
theorem Drift.moment_nsmul (hK : Solves d K)
    (hI : ∀ t, ∀ z ∈ inner n m, K t z (inner n m)ᶜ = 0) (hW : Drift K W T κ L D)
    {z : State n m} (hz : z ∈ inner n m) (j : ℕ) :
    moment K W (j • T) z ≤ ENNReal.ofReal (κ ^ j * W z + L / (1 - κ)) := by
  have hκ := hW.rate_nonneg
  have h₁ : 0 < 1 - κ := sub_pos.mpr hW.rate_lt
  have hL : 0 ≤ L / (1 - κ) := div_nonneg hW.const_nonneg h₁.le
  induction j with
  | zero =>
    have hm : Measurable fun y => ENNReal.ofReal (W y) := hW.measurable.ennreal_ofReal
    unfold moment
    rw [zero_smul, hK.zero, Kernel.id_apply, lintegral_dirac' _ hm]
    exact ENNReal.ofReal_le_ofReal (by simpa using hL)
  | succ j ih =>
    rw [succ_nsmul]
    refine (moment_add_le hK hI hW.measurable (fun y hy => hW.moment_step hy) _ hz).trans ?_
    refine (add_le_add_left (mul_le_mul_right ih _) _).trans ?_
    rw [← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_add
      (mul_nonneg hκ (add_nonneg (mul_nonneg (pow_nonneg hκ _) (hW.nonneg z)) hL)) hW.const_nonneg]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
    ring

/- One bound for all times, linear in the starting value, whose slope decays geometrically. -/
private theorem Drift.moment_le (hK : Solves d K)
    (hI : ∀ t, ∀ z ∈ inner n m, K t z (inner n m)ᶜ = 0) (hW : Drift K W T κ L D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℕ) (r : ℝ≥0), r ≤ T → ∀ z ∈ inner n m,
      moment K W (j • T + r) z ≤ ENNReal.ofReal (B * (κ ^ j * W z + 1)) := by
  have hκ := hW.rate_nonneg
  have h₁ : 0 < 1 - κ := sub_pos.mpr hW.rate_lt
  have hL : 0 ≤ L / (1 - κ) := div_nonneg hW.const_nonneg h₁.le
  let D' := max D 0
  have hD' : 0 ≤ D' := le_max_right _ _
  refine ⟨D' * (L / (1 - κ) + 1), by positivity, fun j r hr z hz => ?_⟩
  have hw : 0 ≤ κ ^ j * W z := mul_nonneg (pow_nonneg hκ _) (hW.nonneg z)
  have hs (y : State n m) (hy : y ∈ inner n m) := (hW.moment_short hr hy).trans
    (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left D 0)) _)
      (ENNReal.ofReal_le_ofReal (le_max_left D 0)))
  refine (moment_add_le hK hI hW.measurable hs _ hz).trans ?_
  refine (add_le_add_left (mul_le_mul_right (hW.moment_nsmul hK hI hz j) _) _).trans ?_
  rw [← ENNReal.ofReal_mul hD', ← ENNReal.ofReal_add (mul_nonneg hD' (by positivity)) hD']
  refine ENNReal.ofReal_le_ofReal ?_
  change D' * (κ ^ j * W z + L / (1 - κ)) + D' ≤ _
  nlinarith [mul_nonneg hD' (mul_nonneg hL hw)]

/- From every interior start the moment is eventually below one common bound. -/
theorem Drift.eventually_moment_le (hK : Solves d K)
    (hI : ∀ t, ∀ z ∈ inner n m, K t z (inner n m)ᶜ = 0) (hW : Drift K W T κ L D) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ inner n m, ∀ᶠ t in atTop, moment K W t z ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB, h⟩ := hW.moment_le hK hI
  refine ⟨B * 2 + 1, by positivity, fun z hz => ?_⟩
  have hT := hW.time_pos
  have hl : Tendsto (fun j : ℕ => κ ^ j * W z) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hW.rate_nonneg hW.rate_lt).mul_const (W z)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hl.eventually (ge_mem_nhds one_pos))
  filter_upwards [eventually_ge_atTop (N • T)] with t ht
  have hle : ⌊t / T⌋₊ • T ≤ t := by
    rw [nsmul_eq_mul]
    exact (le_div_iff₀ hT).mp (Nat.floor_le bot_le)
  have hr : t - ⌊t / T⌋₊ • T ≤ T := by
    rw [tsub_le_iff_left, nsmul_eq_mul]
    have := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
    rw [add_mul, one_mul] at this
    exact this.le
  have hj : N ≤ ⌊t / T⌋₊ := Nat.le_floor ((le_div_iff₀ hT).mpr (by rwa [nsmul_eq_mul] at ht))
  have e := h ⌊t / T⌋₊ _ hr z hz
  rw [add_tsub_cancel_of_le hle] at e
  exact e.trans (ENNReal.ofReal_le_ofReal (by nlinarith [hN _ hj]))

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
