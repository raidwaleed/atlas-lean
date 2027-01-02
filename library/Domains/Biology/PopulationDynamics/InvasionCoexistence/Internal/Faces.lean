/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Semigroup

/-!
# Preservation of faces

Subtract the log of a regularized population from the log of one plus that population.
The difference lies between zero and the negative log of the regularization parameter.
Both the difference and its complement in this interval have drift controlled uniformly
in the parameter. Their respective divergence sets cannot be reached from a point where
they stay bounded.
-/

noncomputable section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {U : (Fin n → ℝ) → ℝ}

/- The Lyapunov drift absorbs a fixed multiple of the growth control. This makes the
bound uniform over a sequence of tests, without a pathwise stopping argument. -/
private theorem no_divergence (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U)
    (t : ℝ≥0) (z : State n m) (F : ℕ → (Fin n → ℝ) → ℝ)
    (hs : ∀ j x, ContDiffAt ℝ 2 (F j) (coords x)) (hf : ∀ j x, 0 ≤ F j (coords x))
    {B D : ℝ} (hB : 0 < B) (hL : ∀ j y, d.generator (fun _ => F j) y ≤ B * control d y)
    (hz : ∀ j, F j (coords z.1) ≤ D) :
    ∀ᵐ y ∂K t z, ¬Tendsto (fun j => F j (coords y.1)) atTop atTop := by
  obtain ⟨C, γ, hC, hγ, hgen⟩ := hU.drift
  let k := B / γ
  have hk : 0 < k := div_pos hB hγ
  have he : k * γ = B := div_mul_cancel₀ _ hγ.ne'
  let W := fun j x => k * U x + F j x
  let f := fun j (y : State n m) => ENNReal.ofReal (F j (coords y.1))
  have hm (j) : Measurable (f j) :=
    ((continuous_comp_coords (hs j)).comp continuous_fst).measurable.ennreal_ofReal
  have hbnd (j) : (∫⁻ y, f j y ∂K t z) ≤ ENNReal.ofReal (k * U (coords z.1) + D + k * C * t) := by
    have hw (x) : k * U (coords x) ≤ W j (coords x) := le_add_of_nonneg_right (hf j x)
    have hw₀ (x) : 0 ≤ W j (coords x) :=
      (mul_nonneg hk.le (zero_le_one.trans (hU.one_le x))).trans (hw x)
    have hw' (x) : ContDiffAt ℝ 2 (W j) (coords x) :=
      (contDiffAt_const.mul (hU.smooth x)).add (hs j x)
    have hp (R : ℝ) : ∃ r : ℝ, ∀ x : Fin n → ℝ≥0, r ≤ ‖coords x‖ → R < W j (coords x) := by
      obtain ⟨r, hr⟩ := hU.proper (R / k)
      exact ⟨r, fun x hx => ((div_lt_iff₀' hk).mp (hr x hx)).trans_le (hw x)⟩
    have hstep (y : State n m) : d.generator (fun _ => W j) y ≤ k * C - 0 := by
      have hc : 0 ≤ control d y := by unfold control; positivity
      have h₁ := mul_le_mul_of_nonneg_left (hgen y) hk.le
      have h₂ := mul_le_mul_of_nonneg_right (hU.one_le y.1) (mul_nonneg hB.le hc)
      unfold W
      rw [generator_add hd (contDiffAt_const.mul (hU.smooth y.1)) (hs j y.1),
        generator_const_mul hd (hU.smooth y.1)]
      rw [mul_sub, ← mul_assoc, ← mul_assoc, he] at h₁
      linarith [hL j y]
    have h := lyapunov_bound hd hK hw' hw₀ hp (k := fun _ => 0) continuous_const
      (fun _ => le_rfl) (mul_pos hk hC).le hstep t z
    refine le_trans (b := ∫⁻ y, ENNReal.ofReal (W j (coords y.1)) ∂K t z) ?_
      ((le_self_add.trans h).trans (ENNReal.ofReal_le_ofReal ?_))
    · exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left
        (mul_nonneg hk.le (zero_le_one.trans (hU.one_le y.1))))
    · exact add_le_add_left (add_le_add_right (hz j) _) _
  have he' := (lintegral_liminf_le (u := atTop) hm).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hbnd).frequently)
  filter_upwards [ae_lt_top (Measurable.liminf hm) (he'.trans_lt ENNReal.ofReal_lt_top).ne]
    with y hy h
  exact hy.ne (ENNReal.tendsto_ofReal_atTop.comp h).liminf_eq

/- A logarithmic test regularized at the coordinate hyperplane. -/
private def shiftedLog (i : Fin n) (r : ℝ) (x : Fin n → ℝ) := log (x i + r)

private theorem shifted_smooth (i : Fin n) {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ≥0) :
    ContDiffAt ℝ 2 (shiftedLog i r) (coords x) :=
  log_coord_contDiffAt hr x i

private theorem shifted_bound (hd : Regular d) (i : Fin n) {r : ℝ} (hr : 0 < r)
    (z : State n m) : |d.generator (fun _ => shiftedLog i r) z| ≤
      (1 + |(d.Γ.transpose * d.Γ) i i|) * control d z :=
  (congrArg abs (generator_log_coord hd hr i z)).trans_le (abs_growth_le d z i (ratio_mem hr z i))

private theorem keeps_coordinate (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U)
    (t : ℝ≥0) (z : State n m) (i : Fin n) : ∀ᵐ y ∂K t z, y.1 i = 0 ↔ z.1 i = 0 := by
  let r := fun j : ℕ => exp (-(j : ℝ))
  have hr (j) : 0 < r j := exp_pos _
  have hr' (j) : r j ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  let F := fun j (x : Fin n → ℝ) => (-1 : ℝ) * shiftedLog i (r j) x + shiftedLog i 1 x
  let B := 1 + |(d.Γ.transpose * d.Γ) i i|
  have hB : 0 < 2 * B := by unfold B; positivity
  have hs (j x) : ContDiffAt ℝ 2 (F j) (coords x) :=
    (contDiffAt_const.mul (shifted_smooth i (hr j) x)).add (shifted_smooth i one_pos x)
  have hL (j) (y : State n m) : |d.generator (fun _ => F j) y| ≤ 2 * B * control d y := by
    unfold F
    rw [generator_add hd (contDiffAt_const.mul (shifted_smooth i (hr j) y.1))
      (shifted_smooth i one_pos y.1), generator_const_mul hd (shifted_smooth i (hr j) y.1),
      neg_one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, two_mul, add_mul]
    exact add_le_add (shifted_bound hd i (hr j) y) (shifted_bound hd i one_pos y)
  have h0 (j) (x : Fin n → ℝ≥0) : 0 ≤ F j (coords x) := by
    rw [show F j (coords x) = log (coords x i + 1) - log (coords x i + r j) by
      simp [F, shiftedLog, sub_eq_neg_add]]
    exact sub_nonneg.mpr (log_le_log (add_pos_coords (hr j) x i) (add_le_add_right (hr' j) _))
  have he (j) (x : Fin n → ℝ≥0) (hx : x i = 0) : F j (coords x) = j := by
    simp [F, shiftedLog, coords, hx, r]
  by_cases hz : z.1 i = 0
  · let G := fun j x => (-1 : ℝ) * F j x + (j : ℝ)
    have hG (j) (x : Fin n → ℝ≥0) : 0 ≤ G j (coords x) := by
      have hx : 0 ≤ coords x i := (x i).coe_nonneg
      have h : r j * (coords x i + 1) ≤ coords x i + r j := by
        rw [mul_add, mul_one]
        exact add_le_add_left (mul_le_of_le_one_left hx (hr' j)) _
      have e := log_le_log (mul_pos (hr j) (by positivity)) h
      rw [log_mul (hr j).ne' (by positivity), show log (r j) = -(j : ℝ) from log_exp _] at e
      unfold G F shiftedLog
      linarith
    have hGs (j x) : ContDiffAt ℝ 2 (G j) (coords x) :=
      (contDiffAt_const.mul (hs j x)).add contDiffAt_const
    have hGL (j y) : d.generator (fun _ => G j) y ≤ 2 * B * control d y := by
      unfold G
      rw [generator_add hd (contDiffAt_const.mul (hs j y.1)) contDiffAt_const,
        generator_const_mul hd (hs j y.1), generator_const hd, add_zero, neg_one_mul]
      exact (neg_le_abs _).trans (hL j y)
    have hGz (j) : G j (coords z.1) ≤ 0 := by simp [G, he j z.1 hz]
    filter_upwards [no_divergence hd hK hU t z G hGs hG hB hGL hGz] with y hy
    refine ⟨fun _ => hz, fun _ => by_contra fun h => hy ?_⟩
    have hx : coords y.1 i ≠ 0 := NNReal.coe_ne_zero.mpr h
    have hl : Tendsto (fun j => log (coords y.1 i + r j)) atTop (𝓝 (log (coords y.1 i))) := by
      have htr : Tendsto r atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp
        tendsto_natCast_atTop_atTop
      have hl' := htr.const_add (coords y.1 i)
      rw [add_zero] at hl'
      exact hl'.log hx
    have hlim := tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_add
      (((hl.const_mul (-1)).add_const (log (coords y.1 i + 1))).const_mul (-1))
    exact hlim.congr fun j => add_comm _ _
  · have hbound (j) : F j (coords z.1) ≤ -log (coords z.1 i) + log (coords z.1 i + 1) := by
      have hx : 0 < coords z.1 i := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
      have h := log_le_log hx (le_add_of_nonneg_right (hr j).le :
        coords z.1 i ≤ coords z.1 i + r j)
      unfold F shiftedLog
      linarith
    filter_upwards [no_divergence hd hK hU t z F hs h0 hB
      (fun j y => (le_abs_self _).trans (hL j y)) hbound] with y hy
    exact ⟨fun h => (hy (tendsto_natCast_atTop_atTop.congr fun j => (he j y.1 h).symm)).elim,
      fun h => (hz h).elim⟩

public theorem inner_preserved (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U) (t : ℝ≥0)
    {z : State n m} (hz : z ∈ inner n m) : K t z (inner n m)ᶜ = 0 := by
  refine ae_iff.mp (show ∀ᵐ y ∂K t z, ∀ i, 0 < y.1 i from ae_all_iff.mpr fun i => ?_)
  filter_upwards [keeps_coordinate hd hK hU t z i] with y hy
  exact pos_iff_ne_zero.mpr (hy.not.mpr (hz i).ne')

public theorem absent_preserved (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U) (t : ℝ≥0)
    {z : State n m} {i : Fin n} (hz : z.1 i = 0) : K t z {y | y.1 i ≠ 0} = 0 := by
  exact ae_iff.mp ((keeps_coordinate hd hK hU t z i).mono fun _ hy => hy.mpr hz)

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
