/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Debye–Smoluchowski diffusion-limited rate constant

Debye (1942, Appendix and equation (5)): molecules `B` diffuse with relative diffusion coefficient
`D` in an interaction potential `U(r)` around a molecule `A`, and react on contact at distance `R`
(absorbing boundary `n(R) = 0`), with bulk number density `n(r) → n₀` as `r → ∞`. In the steady
state the radial current through every sphere of radius `r ≥ R`,

  `J = 4π r² D (n'(r) + n(r) U'(r) / k_B T)`,

is constant and equals `J = 4π D β n₀`, where `1/β = ∫_R^∞ e^{U(r)/k_B T} r^{-2} dr`. For
arbitrary real `n₀` (without imposing `n ≥ 0`), this is a linear steady-profile current identity
(with `J = 0` when `n₀ = 0`). In the physical regime of a nonnegative density with positive bulk
density `n₀ > 0`, dividing by `n₀` gives the diffusion-limited rate constant `k_D = J / n₀`:

  `k_D = 4π D β`,  `1/β = ∫_R^∞ e^{U(r)/k_B T} r^{-2} dr`;

for `U = 0` this is Smoluchowski's `k_D = 4π D R` (1917). Debye writes the result as a collision
frequency with the Stokes–Einstein diffusion coefficient; the diffusion-coefficient form stated here
is the specific current of his Appendix before the friction constants are substituted.

The potential is assumed differentiable on `[R, ∞)` with `U(r) → 0` as `r → ∞` and
`e^{U/k_B T} r^{-2}` integrable on `[R, ∞)`. A steady profile is a function `n` with a derivative
within `[R, ∞)` at every `r ≥ R` for which the current above is a constant `J`. Not recorded here:
the finite-intrinsic-rate formula `k = 4π D β k_r / (k_r + 4π D β e^{U(R)/k_B T})` (the
Collins–Kimball radiation boundary condition), whose source is not held.

Sources: P. Debye, "Reaction rates in ionic solutions", Transactions of the Electrochemical
Society 82 (1942) 265–272, equations (4′), (5) and Appendix; M. v. Smoluchowski, "Versuch einer
mathematischen Theorie der Koagulationskinetik kolloider Lösungen", Zeitschrift für physikalische
Chemie 92 (1917) 129–168.
-/
module

public import Domains.Biology.Biophysics.DiffusionLimitedRate
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace WantedExt.Biology.Biophysics.DiffusionLimitedRateWanted

open MeasureTheory Filter Topology Set

/-- `1/β = ∫_R^∞ e^{U(r)/kT} r^{-2} dr`. -/
noncomputable def invBeta (kT R : ℝ) (U : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi R, Real.exp (U r / kT) / r ^ 2

/-- **Steady radial current with an interaction potential** (Debye 1942): let `D, kT, R > 0`, let
`U` have derivative `U'(r)` within `[R, ∞)` at every `r ≥ R`, let `U(r) → 0` as `r → ∞`, and let
`r ↦ e^{U(r)/kT} r^{-2}` be integrable on `(R, ∞)`. For every real asymptotic value `n₀` (without
restricting `n` to be nonnegative), there is a steady radial profile `n` with some current `J`,
`n(R) = 0` and `n(r) → n₀`, and every such profile satisfies `J = 4π D β n₀` with
`1/β = ∫_R^∞ e^{U(r)/kT} r^{-2} dr` (so `J = 0` at `n₀ = 0`). When `n` is a nonnegative density
with positive bulk density `n₀ > 0`, the quotient `k_D = J / n₀ = 4π D β` is the
diffusion-limited rate constant.

Source: Debye (1942), equation (5) and Appendix. -/
public theorem current_eq (D kT R : ℝ) (hD : 0 < D) (hkT : 0 < kT) (hR : 0 < R)
    (U U' : ℝ → ℝ) (hU : ∀ r, R ≤ r → HasDerivWithinAt U (U' r) (Ici R) r)
    (hU0 : Tendsto U atTop (𝓝 0))
    (hint : IntegrableOn (fun r => Real.exp (U r / kT) / r ^ 2) (Ioi R)) (n₀ : ℝ) :
    (∃ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile D kT R U' n J ∧ n R = 0 ∧
        Tendsto n atTop (𝓝 n₀)) ∧
      ∀ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile D kT R U' n J → n R = 0 →
        Tendsto n atTop (𝓝 n₀) → J = 4 * Real.pi * D * n₀ / invBeta kT R U := by
  set A : ℝ := 4 * Real.pi * D with hA
  have hA0 : 0 < A := by positivity
  set φ : ℝ → ℝ := fun r => Real.exp (U r / kT) with hφ
  set w : ℝ → ℝ := fun r => Real.exp (U r / kT) / r ^ 2 with hw
  set G : ℝ → ℝ := fun r => ∫ s in R..r, w s with hG
  have hφpos : ∀ r, 0 < φ r := fun r => Real.exp_pos _
  have hUc : ContinuousOn U (Ici R) := fun r hr => (hU r hr).continuousWithinAt
  have hwc : ContinuousOn w (Ici R) :=
    ((hUc.div_const kT).rexp).div (continuousOn_id.pow 2)
      fun r hr => pow_ne_zero 2 (hR.trans_le hr).ne'
  have hwpos : ∀ r, R ≤ r → 0 < w r := fun r hr =>
    div_pos (Real.exp_pos _) (pow_pos (hR.trans_le hr) 2)
  have hii : ∀ r, R ≤ r → IntervalIntegrable w MeasureTheory.volume R r := fun r hr =>
    (hwc.mono (by rw [uIcc_of_le hr]; exact Icc_subset_Ici_self)).intervalIntegrable
  -- the fundamental theorem of calculus within `[R, ∞)`
  have hGd : ∀ r, R ≤ r → HasDerivWithinAt G (w r) (Ici R) r := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hlt
    · exact intervalIntegral.integral_hasDerivWithinAt_right (hii R le_rfl)
        ((hwc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi R)
        ((hwc R (mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self)
    · have hwo : ContinuousOn w (Ioi R) := hwc.mono Ioi_subset_Ici_self
      exact (intervalIntegral.integral_hasDerivAt_right (hii r hr)
        (hwo.stronglyMeasurableAtFilter isOpen_Ioi r hlt)
        (hwo.continuousAt (Ioi_mem_nhds hlt))).hasDerivWithinAt
  have hφd : ∀ r, R ≤ r → HasDerivWithinAt φ (φ r * (U' r / kT)) (Ici R) r := fun r hr =>
    ((hU r hr).div_const kT).exp
  -- limits at infinity
  have hGlim : Tendsto G atTop (𝓝 (invBeta kT R U)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi R hint tendsto_id
  have hφlim : Tendsto φ atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto (0 / kT)).comp (hU0.div_const kT)
    simpa [Function.comp_def, zero_div, Real.exp_zero] using h
  -- the integral `1/β` is positive
  have hIpos : 0 < invBeta kT R U := by
    have hpos1 : 0 < G (R + 1) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hii _ (by linarith))
        (fun x hx => hwpos x hx.1.le) (by linarith)
    refine lt_of_lt_of_le hpos1 (ge_of_tendsto hGlim ?_)
    filter_upwards [eventually_ge_atTop (R + 1)] with r hr
    have hsub : uIcc (R + 1) r ⊆ Ici R := by
      rw [uIcc_of_le hr]
      intro x hx
      exact mem_Ici.2 (by linarith [hx.1])
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hii (R + 1) (by linarith))
      ((hwc.mono hsub).intervalIntegrable)
    have hnn : 0 ≤ ∫ s in (R + 1)..r, w s :=
      intervalIntegral.integral_nonneg hr fun x hx => (hwpos x (by linarith [hx.1])).le
    simp only [hG]
    linarith
  have hI0 : invBeta kT R U ≠ 0 := hIpos.ne'
  refine ⟨?_, ?_⟩
  · -- existence: `n = (n₀ / I) G / φ` with `J = A n₀ / I`
    set c := n₀ / invBeta kT R U with hc
    refine ⟨fun r => c * G r / φ r, A * c, ⟨fun r =>
      (c * w r * φ r - c * G r * (φ r * (U' r / kT))) / φ r ^ 2, fun r hr => ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · exact ((hGd r hr).const_mul c).div (hφd r hr) (hφpos r).ne'
    · have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
      have hφ0 := (hφpos r).ne'
      simp only [hw, hφ, hA] at hφ0 ⊢
      field_simp
      ring
    · simp [hG]
    · have h := (hGlim.const_mul c).div hφlim one_ne_zero
      rw [hc, div_mul_cancel₀ _ hI0, div_one] at h
      exact h
  · -- uniqueness: `n φ` and `(J / A) G` have the same derivative and agree at `R`
    rintro n J ⟨n', hn'⟩ hnR hlim
    have hnφd : ∀ r ∈ Ici R, HasDerivWithinAt (fun r => n r * φ r) (J / A * w r) (Ici R) r := by
      intro r hr
      obtain ⟨hd, hcur⟩ := hn' r hr
      have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
      refine ((hd.mul (hφd r hr))).congr_deriv ?_
      have hcur' : n' r + n r * U' r / kT = J / (A * r ^ 2) := by
        rw [eq_div_iff (mul_ne_zero hA0.ne' (pow_ne_zero 2 hr0)), ← hcur, hA]
        ring
      rw [show n' r * φ r + n r * (φ r * (U' r / kT)) = φ r * (n' r + n r * U' r / kT) by ring,
        hcur']
      simp only [hw, hφ]
      field_simp
    have hgd : ∀ r ∈ Ici R, HasDerivWithinAt (fun r => J / A * G r) (J / A * w r) (Ici R) r :=
      fun r hr => (hGd r hr).const_mul _
    have heq : EqOn (fun r => n r * φ r) (fun r => J / A * G r) (Ici R) := by
      refine (convex_Ici R).eqOn_of_fderivWithin_eq
        (fun r hr => (hnφd r hr).differentiableWithinAt)
        (fun r hr => (hgd r hr).differentiableWithinAt) (uniqueDiffOn_Ici R) ?_ (le_refl R) ?_
      · intro r hr
        have hu := uniqueDiffOn_Ici R r hr
        rw [(hnφd r hr).hasFDerivWithinAt.fderivWithin hu,
          (hgd r hr).hasFDerivWithinAt.fderivWithin hu]
      · simp [hG, hnR]
    have hlim1 : Tendsto (fun r => n r * φ r) atTop (𝓝 (n₀ * 1)) := hlim.mul hφlim
    have hlim2 : Tendsto (fun r => n r * φ r) atTop (𝓝 (J / A * invBeta kT R U)) :=
      (hGlim.const_mul (J / A)).congr' ((eventually_ge_atTop R).mono fun r hr => (heq hr).symm)
    have hbulk := tendsto_nhds_unique hlim1 hlim2
    rw [mul_one] at hbulk
    rw [hbulk]
    field_simp

end WantedExt.Biology.Biophysics.DiffusionLimitedRateWanted
