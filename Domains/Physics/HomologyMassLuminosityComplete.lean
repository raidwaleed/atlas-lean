/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.OrderClosed

/-! # Stellar homology, mass–luminosity scaling, and main-sequence lifetimes -/

open Set Real Filter Topology

namespace WantedExt.Physics

/-- Two homologous radiative ideal-gas stars with constant opacity satisfy the density,
pressure, temperature, and luminosity scaling laws. Stars 1 and 2 are indexed by `0` and `1`
in `Fin 2`. Their mass coordinate is `x = m / M`, and their surface luminosities are `l i 1`.
The radius profiles are continuous and strictly increasing on `[0, 1]`, vanish at the centre,
and attain the stellar radii at the surface. Density and temperature are positive on `(0, 1)`.
Pressure is continuous on `[0, 1]`, continuously differentiable on `(0, 1)`, and zero at the
surface. Mass conservation, hydrostatic equilibrium, the ideal-gas law, and radiative diffusion
hold on `(0, 1)`. Luminosity is continuous and positive on `(0, 1]`.

The interior luminosity ratio is constant and equals the surface ratio. The surface luminosity
scales as `μ ^ 4 * M ^ 3 / κ`, independently of radius and the energy-generation mechanism.
For constant luminosity and a common fuel fraction `f` and energy release per unit mass `q`,
the lifetimes `τᵢ = f * q * Mᵢ / Lᵢ` have the corresponding ratio, scaling as
`κ / (μ ^ 4 * M ^ 2)`. The common physical constants `G`, `ℛ`, `a`, and `c` are positive.
The fuel model takes `f > 0` and `q > 0`, excluding zero lifetimes in the lifetime ratio.
All density, pressure, and temperature ratios are restricted to the open interval.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], Utrecht University lecture
notes (September 2011), Section 7.4, Eq. (7.20), Eqs. (7.23)–(7.24), and Eqs. (7.28)–(7.33);
MIT OpenCourseWare, [8.284 *Modern Astrophysics*][mit], Spring 2006, readings for sessions
14 (scaling laws) and 17 (stellar evolution).

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter7-8.pdf
[mit]: https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/ -/
public theorem homology_mass_luminosity
    (M R μ κ : Fin 2 → ℝ) (G ℛ a c : ℝ)
    (hM : ∀ i, 0 < M i) (hR : ∀ i, 0 < R i)
    (hμ : ∀ i, 0 < μ i) (hκ : ∀ i, 0 < κ i)
    (hG : 0 < G) (hℛ : 0 < ℛ) (ha : 0 < a) (hc : 0 < c)
    (r P ρ T l : Fin 2 → ℝ → ℝ)
    (hr_cont : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (hr_mono : ∀ i, StrictMonoOn (r i) (Icc 0 1))
    (hr_zero : ∀ i, r i 0 = 0) (hr_surface : ∀ i, r i 1 = R i)
    (hρ_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < ρ i x)
    (hT_pos : ∀ i, ∀ x ∈ Ioo 0 1, 0 < T i x)
    (hP_cont : ∀ i, ContinuousOn (P i) (Icc 0 1))
    (hP_diff : ∀ i, ContDiffOn ℝ 1 (P i) (Ioo 0 1))
    (hP_surface : ∀ i, P i 1 = 0)
    (hMass : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (r i) (M i / (4 * π * r i x ^ 2 * ρ i x)) x)
    (hHydro : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (P i) (-G * M i ^ 2 * x / (4 * π * r i x ^ 4)) x)
    (hGas : ∀ i, ∀ x ∈ Ioo 0 1, P i x = ℛ * ρ i x * T i x / μ i)
    (hRadiative : ∀ i, ∀ x ∈ Ioo 0 1,
      HasDerivAt (fun y => T i y ^ 4)
        (-(3 * M i * κ i * l i x) / (16 * π ^ 2 * a * c * r i x ^ 4)) x)
    (hl_cont : ∀ i, ContinuousOn (l i) (Ioc 0 1))
    (hl_pos : ∀ i, ∀ x ∈ Ioc 0 1, 0 < l i x)
    (hHomology : ∀ x ∈ Ioc 0 1, r 1 x / r 0 x = R 1 / R 0) :
    let L₁ := l 0 1
    let L₂ := l 1 1
    (∀ x ∈ Ioo 0 1,
      ρ 1 x / ρ 0 x = (M 1 / M 0) * ((R 1 / R 0) ^ 3)⁻¹ ∧
      P 1 x / P 0 x = (M 1 / M 0) ^ 2 * ((R 1 / R 0) ^ 4)⁻¹ ∧
      T 1 x / T 0 x = (μ 1 / μ 0) * (M 1 / M 0) * (R 1 / R 0)⁻¹ ∧
      l 1 x / l 0 x = L₂ / L₁) ∧
    L₂ / L₁ = (μ 1 / μ 0) ^ 4 * (M 1 / M 0) ^ 3 * (κ 1 / κ 0)⁻¹ ∧
    (∀ f q : ℝ, 0 < f → 0 < q →
      let τ₁ := f * q * M 0 / L₁
      let τ₂ := f * q * M 1 / L₂
      τ₂ / τ₁ = (μ 0 / μ 1) ^ 4 * ((M 1 / M 0) ^ 2)⁻¹ * (κ 1 / κ 0)) := by
  let _ := hr_cont
  let _ := hr_surface
  let _ := hP_diff
  intro L₁ L₂
  set cR : ℝ := R 1 / R 0
  set cM : ℝ := M 1 / M 0
  set cμ : ℝ := μ 1 / μ 0
  set cκ : ℝ := κ 1 / κ 0
  set cρ : ℝ := cM * (cR ^ 3)⁻¹
  set cP : ℝ := cM ^ 2 * (cR ^ 4)⁻¹
  set cT : ℝ := cμ * cM * cR⁻¹
  set cL : ℝ := cμ ^ 4 * cM ^ 3 * cκ⁻¹
  have hM0_ne : M 0 ≠ 0 := (hM 0).ne'
  have hM1_ne : M 1 ≠ 0 := (hM 1).ne'
  have hR0_ne : R 0 ≠ 0 := (hR 0).ne'
  have hR1_ne : R 1 ≠ 0 := (hR 1).ne'
  have hμ0_ne : μ 0 ≠ 0 := (hμ 0).ne'
  have hμ1_ne : μ 1 ≠ 0 := (hμ 1).ne'
  have hκ0_ne : κ 0 ≠ 0 := (hκ 0).ne'
  have hκ1_ne : κ 1 ≠ 0 := (hκ 1).ne'
  have hπ_ne : π ≠ 0 := Real.pi_pos.ne'
  have hG_ne : G ≠ 0 := hG.ne'
  have hℛ_ne : ℛ ≠ 0 := hℛ.ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  -- Radius is strictly positive on `(0, 1]`, and `r 1 x = cR * r 0 x` on `(0, 1]`.
  have hr_pos : ∀ i, ∀ x ∈ Ioc 0 1, 0 < r i x := by
    intro i x hx
    rw [← hr_zero i]
    exact hr_mono i ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2⟩ hx.1
  have hr_scale : ∀ x ∈ Ioc 0 1, r 1 x = cR * r 0 x := by
    intro x hx
    have h0 : r 0 x ≠ 0 := (hr_pos 0 x hx).ne'
    have h := hHomology x hx
    rw [div_eq_iff h0] at h
    exact h
  -- 1. Density scaling on `(0, 1)` from mass conservation.
  have hρ_scale : ∀ x ∈ Ioo 0 1, ρ 1 x / ρ 0 x = cρ := by
    intro x hx
    have hr0_ne : r 0 x ≠ 0 := (hr_pos 0 x ⟨hx.1, hx.2.le⟩).ne'
    have hρ0_ne : ρ 0 x ≠ 0 := (hρ_pos 0 x hx).ne'
    have hρ1_ne : ρ 1 x ≠ 0 := (hρ_pos 1 x hx).ne'
    have hd1 := hMass 1 x hx
    have hd0 := (hMass 0 x hx).const_mul cR
    have hev : r 1 =ᶠ[𝓝 x] fun y => cR * r 0 y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hr_scale y ⟨hy.1, hy.2.le⟩
    have hd_eq : M 1 / (4 * π * r 1 x ^ 2 * ρ 1 x) =
        cR * (M 0 / (4 * π * r 0 x ^ 2 * ρ 0 x)) :=
      (hd1.congr_of_eventuallyEq hev.symm).unique hd0
    rw [hr_scale x ⟨hx.1, hx.2.le⟩] at hd_eq
    have hcR_ne : cR ≠ 0 := div_ne_zero hR1_ne hR0_ne
    have hmul : ρ 1 x = cρ * ρ 0 x := by
      dsimp only [cρ, cM, cR] at hd_eq ⊢
      field_simp [hπ_ne, hr0_ne, hρ0_ne, hρ1_ne, hM0_ne, hR0_ne, hR1_ne] at hd_eq ⊢
      linarith
    rw [hmul, mul_div_cancel_right₀ _ hρ0_ne]
  -- 2. Pressure scaling on `(0, 1)` from hydrostatic equilibrium and zero surface pressure.
  have hP_eq : ∀ x ∈ Ioo 0 1, P 1 x = cP * P 0 x := by
    let g : ℝ → ℝ := fun y => P 1 y - cP * P 0 y
    have hg_deriv : ∀ y ∈ Ioo 0 1, HasDerivAt g 0 y := by
      intro y hy
      have hd := (hHydro 1 y hy).sub ((hHydro 0 y hy).const_mul cP)
      convert hd using 1
      rw [hr_scale y ⟨hy.1, hy.2.le⟩]
      have hr0_ne : r 0 y ≠ 0 := (hr_pos 0 y ⟨hy.1, hy.2.le⟩).ne'
      dsimp only [cP, cM, cR]
      field_simp [hπ_ne, hr0_ne, hM0_ne, hR0_ne, hR1_ne]
      ring
    have hg_const : ∀ x ∈ Ioo 0 1, ∀ y ∈ Ioo 0 1, g y = g x := fun x hx y hy =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz => (hg_deriv z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hg_deriv z hz).deriv) hy hx
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      (hP_cont 1).sub (continuousOn_const.mul (hP_cont 0))
    have hg1 : g 1 = 0 := by simp [g, hP_surface 0, hP_surface 1]
    have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] (1 : ℝ) :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
        exact ⟨hy.1.le, hy.2.le⟩))
    have htend0 : Tendsto g (𝓝[<] 1) (𝓝 0) := by
      rw [← hg1]
      exact (hg_cont.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.mono_left hle
    intro x hx
    have hgx : g x = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
      exact (hg_const x hx y hy).symm)) htend0
    exact sub_eq_zero.mp hgx
  have hP0_pos : ∀ x ∈ Ioo 0 1, 0 < P 0 x := by
    intro x hx
    rw [hGas 0 x hx]
    have := hρ_pos 0 x hx
    have := hT_pos 0 x hx
    have := hμ 0
    positivity
  have hP_scale : ∀ x ∈ Ioo 0 1, P 1 x / P 0 x = cP := by
    intro x hx
    rw [hP_eq x hx, mul_div_cancel_right₀ _ (hP0_pos x hx).ne']
  -- 3. Temperature scaling on `(0, 1)` from the ideal-gas law.
  have hT_scale : ∀ x ∈ Ioo 0 1, T 1 x / T 0 x = cT := by
    intro x hx
    have hT0_ne : T 0 x ≠ 0 := (hT_pos 0 x hx).ne'
    have hρ0_ne : ρ 0 x ≠ 0 := (hρ_pos 0 x hx).ne'
    have hρ1_ne : ρ 1 x ≠ 0 := (hρ_pos 1 x hx).ne'
    have hg0 := hGas 0 x hx
    have hg1 := hGas 1 x hx
    have hP1 := hP_eq x hx
    have hρ1 : ρ 1 x = cρ * ρ 0 x := (div_eq_iff hρ0_ne).mp (hρ_scale x hx)
    rw [hP1, hg0, hρ1] at hg1
    have hT1 : T 1 x = cT * T 0 x := by
      dsimp only [cT, cP, cρ, cμ, cM, cR] at hg1 ⊢
      field_simp [hℛ_ne, hμ0_ne, hμ1_ne, hM0_ne, hR0_ne, hR1_ne, hρ0_ne] at hg1 ⊢
      have hcoeff : ℛ * (M 1 * R 0 ^ 3 * ρ 0 x) * R 1 ≠ 0 := by
        have := hM 1; have := hR 0; have := hR 1; have := hρ_pos 0 x hx; positivity
      nlinarith
    rw [hT1, mul_div_cancel_right₀ _ hT0_ne]
  -- 4. Interior luminosity scaling on `(0, 1)` from radiative diffusion.
  have hl_int : ∀ x ∈ Ioo 0 1, l 1 x / l 0 x = cL := by
    intro x hx
    have hr0_ne : r 0 x ≠ 0 := (hr_pos 0 x ⟨hx.1, hx.2.le⟩).ne'
    have hl0_ne : l 0 x ≠ 0 := (hl_pos 0 x ⟨hx.1, hx.2.le⟩).ne'
    have hd1 := hRadiative 1 x hx
    have hd0 := (hRadiative 0 x hx).const_mul (cT ^ 4)
    have hev : (fun y => T 1 y ^ 4) =ᶠ[𝓝 x] fun y => cT ^ 4 * T 0 y ^ 4 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hT0_ne : T 0 y ≠ 0 := (hT_pos 0 y hy).ne'
      have hT1 : T 1 y = cT * T 0 y := (div_eq_iff hT0_ne).mp (hT_scale y hy)
      rw [hT1, mul_pow]
    have hd_eq : -(3 * M 1 * κ 1 * l 1 x) / (16 * π ^ 2 * a * c * r 1 x ^ 4) =
        cT ^ 4 * (-(3 * M 0 * κ 0 * l 0 x) / (16 * π ^ 2 * a * c * r 0 x ^ 4)) :=
      (hd1.congr_of_eventuallyEq hev.symm).unique hd0
    rw [hr_scale x ⟨hx.1, hx.2.le⟩] at hd_eq
    have hcR_ne : cR ≠ 0 := div_ne_zero hR1_ne hR0_ne
    have hl1 : l 1 x = cL * l 0 x := by
      dsimp only [cL, cT, cμ, cM, cκ, cR] at hd_eq ⊢
      field_simp [hπ_ne, ha_ne, hc_ne, hr0_ne, hM0_ne, hM1_ne, hR0_ne, hR1_ne,
        hμ0_ne, hκ0_ne, hκ1_ne] at hd_eq ⊢
      have hpos : 3 * M 1 * κ 1 * R 1 ^ 4 * M 0 ^ 4 * μ 0 ^ 4 * (16 * π ^ 2 * a * c * r 0 x ^ 4)
          ≠ 0 := by
        have := hM 0; have := hM 1; have := hκ 1; have := hR 1; have := hμ 0
        have := Real.pi_pos; have := hr_pos 0 x ⟨hx.1, hx.2.le⟩
        positivity
      nlinarith
    rw [hl1, mul_div_cancel_right₀ _ hl0_ne]
  -- 5. Surface luminosity ratio by continuity from the left at `x = 1`.
  have hL_ratio : L₂ / L₁ = cL := by
    have hL1_ne : L₁ ≠ 0 := (hl_pos 0 1 ⟨zero_lt_one, le_rfl⟩).ne'
    have hcont : ContinuousWithinAt (fun x => l 1 x / l 0 x) (Ioc 0 1) 1 :=
      ((hl_cont 1).continuousWithinAt ⟨zero_lt_one, le_rfl⟩).div
        ((hl_cont 0).continuousWithinAt ⟨zero_lt_one, le_rfl⟩) hL1_ne
    have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Ioc 0 1] (1 : ℝ) :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
        exact ⟨hx.1, hx.2.le⟩))
    have htend1 : Tendsto (fun x => l 1 x / l 0 x) (𝓝[<] 1) (𝓝 (L₂ / L₁)) :=
      hcont.tendsto.mono_left hle
    exact tendsto_nhds_unique htend1 (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact (hl_int x hx).symm))
  -- 6. Main-sequence lifetime scaling.
  have hτ_ratio : ∀ f q : ℝ, 0 < f → 0 < q →
      (f * q * M 1 / L₂) / (f * q * M 0 / L₁) =
        (μ 0 / μ 1) ^ 4 * ((M 1 / M 0) ^ 2)⁻¹ * (κ 1 / κ 0) := by
    intro f q hf hq
    have hL1_ne : L₁ ≠ 0 := (hl_pos 0 1 ⟨zero_lt_one, le_rfl⟩).ne'
    have hL2_ne : L₂ ≠ 0 := (hl_pos 1 1 ⟨zero_lt_one, le_rfl⟩).ne'
    have hL2_eq : L₂ = cL * L₁ := (div_eq_iff hL1_ne).mp hL_ratio
    rw [hL2_eq]
    dsimp only [cL, cμ, cM, cκ]
    field_simp [hf.ne', hq.ne', hM0_ne, hM1_ne, hμ0_ne, hμ1_ne, hκ0_ne, hκ1_ne, hL1_ne]
  refine ⟨fun x hx => ⟨hρ_scale x hx, hP_scale x hx, hT_scale x hx, ?_⟩, hL_ratio, hτ_ratio⟩
  rw [hl_int x hx, hL_ratio]

end WantedExt.Physics
