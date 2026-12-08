/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.AngularMomentumRotorHydrogen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduced-mass isotope shift of hydrogenic lines -/

namespace WantedExt.Physics

open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

/-- Reduced-mass isotope shift for equal-charge Coulomb-model hydrogenic atoms. The electron
and nuclear masses are positive, the atom masses are `μ_X = m_e * M_X / (m_e + M_X)`, and the
Coulomb couplings agree and are nonzero. For any common emission transition, the wavelength
ratio is `λ_D / λ_H = μ_H / μ_D = (1 + m_e / M_D) / (1 + m_e / M_H)`.

If `M_H < M_D`, the deuterium wavelength is shorter and the fractional shift
`δ = (λ_H - λ_D) / λ_H` lies strictly between zero and `ε / (1 + ε)`, where `ε = m_e / M_H`.
Conversely, every shift in that interval determines a unique positive nuclear mass consistent
with the ratio law, with `M_D / M_H = ε / (ε - δ * (1 + ε)) > 1`.

The wavelength hypotheses use `wavelength_inv_eq_rydbergWavenumber`: they hold for the
Physlib wavelengths of the two three-dimensional atoms. Physlib indexes levels from zero,
so their principal quantum numbers are `n₁ + 1` and `n₂ + 1`. The shared `SpeedOfLight`
contains its positivity condition. Only the reduced-mass effect is modeled.

Sources: MIT Department of Physics, *Optical Spectroscopy of Hydrogenic Atoms*, Junior Lab,
MIT OpenCourseWare 8.13–8.14 (2016–2017),
https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp17/;
University of Oxford, Physics Practical Course, script OP32,
https://www-teaching.physics.ox.ac.uk/practical_course/scripts/;
H. C. Urey, F. G. Brickwedde and G. M. Murphy, *A hydrogen isotope of mass 2 and its
concentration*, Physical Review 40(1), 1–15 (1932), https://doi.org/10.1103/PhysRev.40.1. -/
public theorem reduced_mass_isotope_shift
    (m_e M_H M_D : ℝ) (hm_e : 0 < m_e) (hM_H : 0 < M_H) (hM_D : 0 < M_D)
    (H D : QuantumMechanics.HydrogenAtom 3)
    (hH_mass : H.m = m_e * M_H / (m_e + M_H))
    (hD_mass : D.m = m_e * M_D / (m_e + M_D))
    (hk : H.k ≠ 0) (hcoupling : D.k = H.k)
    (c : SpeedOfLight) (n₁ n₂ : ℕ) (htransition : n₁ < n₂) (lam_H lam_D : ℝ)
    (hH_wavelength : lam_H⁻¹ =
      rydbergWavenumber (H.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat)
    (hD_wavelength : lam_D⁻¹ =
      rydbergWavenumber (D.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat) :
    let μ_H := m_e * M_H / (m_e + M_H)
    let μ_D := m_e * M_D / (m_e + M_D)
    let ε := m_e / M_H
    let δ := (lam_H - lam_D) / lam_H
    (lam_D / lam_H = μ_H / μ_D ∧ μ_H / μ_D = (1 + m_e / M_D) / (1 + ε)) ∧
      (M_H < M_D → lam_D < lam_H ∧ 0 < δ ∧ δ < ε / (1 + ε)) ∧
      (∀ δ' : ℝ, 0 < δ' → δ' < ε / (1 + ε) →
        ∃ M : ℝ, 0 < M ∧ (1 + m_e / M) / (1 + ε) = 1 - δ' ∧
          (∀ M' : ℝ, 0 < M' → (1 + m_e / M') / (1 + ε) = 1 - δ' → M' = M) ∧
          M / M_H = ε / (ε - δ' * (1 + ε)) ∧ 1 < M / M_H) := by
  intro μ_H μ_D ε δ
  have hμ_H_pos : 0 < μ_H := by positivity
  have hμ_D_pos : 0 < μ_D := by positivity
  have hε_pos : 0 < ε := by positivity
  have h1ε_pos : 0 < 1 + ε := by positivity
  have hc_pos : (0 : ℝ) < (c : ℝ) := c.pos
  have hkD : D.k ≠ 0 := by rwa [hcoupling]
  have h12 : n₁.succPNat < n₂.succPNat := by
    exact_mod_cast Nat.succ_lt_succ htransition
  have hwnH_pos :
      0 < rydbergWavenumber (H.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat :=
    rydbergWavenumber_pos (div_pos (H.rydbergFrequency_pos hk) hc_pos) one_ne_zero h12
  have hwnD_pos :
      0 < rydbergWavenumber (D.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat :=
    rydbergWavenumber_pos (div_pos (D.rydbergFrequency_pos hkD) hc_pos) one_ne_zero h12
  have hlamH_pos : 0 < lam_H := inv_pos.mp (hH_wavelength ▸ hwnH_pos)
  have hlamD_pos : 0 < lam_D := inv_pos.mp (hD_wavelength ▸ hwnD_pos)
  have hfac_pos :
      0 < (1 / ((n₁.succPNat : ℕ) : ℝ) ^ 2 - 1 / ((n₂.succPNat : ℕ) : ℝ) ^ 2) := by
    have hn1_pos : (0 : ℝ) < ((n₁.succPNat : ℕ) : ℝ) := by positivity
    have hn12 : ((n₁.succPNat : ℕ) : ℝ) < ((n₂.succPNat : ℕ) : ℝ) := by exact_mod_cast h12
    have hsq : ((n₁.succPNat : ℕ) : ℝ) ^ 2 < ((n₂.succPNat : ℕ) : ℝ) ^ 2 := by nlinarith
    have hdiv : 1 / ((n₂.succPNat : ℕ) : ℝ) ^ 2 < 1 / ((n₁.succPNat : ℕ) : ℝ) ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) hsq
    linarith
  have hfreq_ratio : H.rydbergFrequency / D.rydbergFrequency = μ_H / μ_D := by
    have hfreqD_pos : 0 < D.rydbergFrequency := D.rydbergFrequency_pos hkD
    have hden_ne : (4 * Real.pi * (Constants.ℏ : ℝ) ^ 3) ≠ 0 := by
      intro h0
      rw [D.rydbergFrequency_eq, h0, div_zero] at hfreqD_pos
      exact lt_irrefl 0 hfreqD_pos
    rw [H.rydbergFrequency_eq, D.rydbergFrequency_eq, hcoupling,
      div_div_div_cancel_right₀ hden_ne, mul_div_mul_right _ _ (pow_ne_zero 2 hk),
      hH_mass, hD_mass]
  have hratio1 : lam_D / lam_H = μ_H / μ_D := by
    have hinv : lam_D / lam_H = lam_H⁻¹ / lam_D⁻¹ := by field_simp
    rw [hinv, hH_wavelength, hD_wavelength]
    simp only [rydbergWavenumber, one_pow, mul_one]
    have hfac_ne : (1 / ((n₁.succPNat : ℕ) : ℝ) ^ 2 - 1 / ((n₂.succPNat : ℕ) : ℝ) ^ 2) ≠ 0 :=
      hfac_pos.ne'
    rw [mul_div_mul_right _ _ hfac_ne, div_div_div_cancel_right₀ hc_pos.ne', hfreq_ratio]
  have hratio2 : μ_H / μ_D = (1 + m_e / M_D) / (1 + ε) := by
    simp only [μ_H, μ_D, ε]
    have hm_ne : m_e ≠ 0 := hm_e.ne'
    have hMH_ne : M_H ≠ 0 := hM_H.ne'
    have hMD_ne : M_D ≠ 0 := hM_D.ne'
    have hsumH : m_e + M_H ≠ 0 := by positivity
    have hsumD : m_e + M_D ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨⟨hratio1, hratio2⟩, ?_, ?_⟩
  · intro hlt
    have hratio_lt : lam_D / lam_H < 1 := by
      rw [hratio1, hratio2, div_lt_one h1ε_pos]
      have : m_e / M_D < m_e / M_H := div_lt_div_of_pos_left hm_e hM_H hlt
      linarith
    have hlam_lt : lam_D < lam_H := (div_lt_one hlamH_pos).mp hratio_lt
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlam_lt) hlamH_pos
    have hδ_eq : δ = 1 - lam_D / lam_H := by
      simp only [δ]
      field_simp
    have hδ_lt : δ < ε / (1 + ε) := by
      rw [hδ_eq, hratio1, hratio2]
      have hsub : 1 - (1 + m_e / M_D) / (1 + ε) = (ε - m_e / M_D) / (1 + ε) := by
        field_simp
        ring
      rw [hsub]
      exact div_lt_div_of_pos_right (by linarith [div_pos hm_e hM_D]) h1ε_pos
    exact ⟨hlam_lt, hδ_pos, hδ_lt⟩
  · intro δ' hδ'_pos hδ'_lt
    have hden_pos : 0 < ε - δ' * (1 + ε) := by
      have hmul : δ' * (1 + ε) < ε := (lt_div_iff₀ h1ε_pos).mp hδ'_lt
      linarith
    let M : ℝ := m_e / (ε - δ' * (1 + ε))
    have hM_pos : 0 < M := div_pos hm_e hden_pos
    have hMeq : (1 + m_e / M) / (1 + ε) = 1 - δ' := by
      simp only [M]
      have hm_ne : m_e ≠ 0 := hm_e.ne'
      have hden_ne : ε - δ' * (1 + ε) ≠ 0 := hden_pos.ne'
      have h1ε_ne : 1 + ε ≠ 0 := h1ε_pos.ne'
      field_simp
      ring
    have hMuniq : ∀ M' : ℝ, 0 < M' → (1 + m_e / M') / (1 + ε) = 1 - δ' → M' = M := by
      intro M' hM'_pos hM'_eq
      have h1 : 1 + m_e / M' = (1 - δ') * (1 + ε) := (div_eq_iff h1ε_pos.ne').mp hM'_eq
      have h2 : m_e / M' = ε - δ' * (1 + ε) := by linarith
      have hM'_ne : M' ≠ 0 := hM'_pos.ne'
      have hden_ne : ε - δ' * (1 + ε) ≠ 0 := hden_pos.ne'
      simp only [M]
      rw [eq_div_iff hden_ne, ← h2]
      field_simp
    have hMratio : M / M_H = ε / (ε - δ' * (1 + ε)) := by
      simp only [M, ε]
      field_simp
    have hMgt : 1 < M / M_H := by
      rw [hMratio, one_lt_div hden_pos]
      have : 0 < δ' * (1 + ε) := mul_pos hδ'_pos h1ε_pos
      linarith
    exact ⟨M, hM_pos, hMeq, hMuniq, hMratio, hMgt⟩

end WantedExt.Physics
