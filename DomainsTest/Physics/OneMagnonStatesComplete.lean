/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.OneMagnonStatesComplete

open scoped BigOperators Topology
open WantedExt.Physics

namespace DomainsTest.Physics.OneMagnonStatesComplete

/-- Nonzero positive test: 3-site ferromagnetic ring (`N = 3`, `A = 2`). Verifies polarized ground
energy `Eg = -3`, exact one-magnon hopping `H (flip 0) = flip 0 - 2 (flip 1 + flip 2)`, exact
spin-wave energy `3` at `q = 1` (`k = 2π / 3`), ground-state minimality `IsLeast ... (-3)`, and
quadratic dispersion limit `→ 2`. -/
theorem one_magnon_states_ring3_test :
    letI : NeZero 3 := ⟨by decide⟩
    letI : DecidableEq (ZMod 3 → Fin 2) := Classical.decEq _
    let Config := ZMod 3 → Fin 2
    let SpinSpace := EuclideanSpace ℂ Config
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJx 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJy 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJz 2]
    let site : Matrix (Fin 2) (Fin 2) ℂ → ZMod 3 → Matrix Config Config ℂ :=
      fun B n => Matrix.of fun s t =>
        B (s n) (t n) * ∏ j ∈ Finset.univ.erase n, (if s j = t j then 1 else 0)
    let H : SpinSpace →ₗ[ℂ] SpinSpace :=
      Matrix.toEuclideanLin
        ((-((2 : ℝ) : ℂ) / 2) • ∑ n : ZMod 3, ∑ j : Fin 3, site (σ j) n * site (σ j) (n + 1))
    let polarized : SpinSpace := EuclideanSpace.single (fun _ => 0) 1
    let flip : ZMod 3 → SpinSpace :=
      fun m => EuclideanSpace.single (fun n => if n = m then 1 else 0) 1
    let wave : ℝ → SpinSpace := fun k =>
      ((Real.sqrt ((3 : ℕ) : ℝ) : ℂ)⁻¹) •
        ∑ m : ZMod 3, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) • flip m
    H polarized = (-3 : ℂ) • polarized ∧
    H (flip 0) = (1 : ℂ) • flip 0 - (2 : ℂ) • (flip 1 + flip 2) ∧
    H (wave (2 * Real.pi / 3)) = (3 : ℂ) • wave (2 * Real.pi / 3) ∧
    IsLeast {E : ℝ | ∃ v : SpinSpace, v ≠ 0 ∧ H v = (E : ℂ) • v} (-3) ∧
    Filter.Tendsto (fun k : ℝ => 2 * 2 * (1 - Real.cos k) / k ^ 2) (𝓝[≠] 0) (𝓝 2) := by
  intro Config SpinSpace σ site H polarized flip wave
  have hmain := one_magnon_states 3 (le_refl 3) 2
  rcases hmain with ⟨_, hpol, hflip, _, hwave, _, hpos⟩
  have hpos' := hpos (by norm_num)
  have hEg : -((3 : ℕ) : ℝ) * (2 : ℝ) / 2 = -3 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, hpos'.2.2⟩
  · have h : H polarized = ((-((3 : ℕ) : ℝ) * 2 / 2 : ℝ) : ℂ) • polarized := hpol
    rw [hEg] at h
    simpa using h
  · have h : H (flip 0) = ((-((3 : ℕ) : ℝ) * 2 / 2 + 2 * 2 : ℝ) : ℂ) • flip 0 -
        ((2 : ℝ) : ℂ) • (flip (0 + 1) + flip (0 - 1)) := hflip 0
    have hsub : (0 : ZMod 3) - 1 = 2 := by decide
    have hadd : (0 : ZMod 3) + 1 = 1 := by decide
    have hc : -((3 : ℕ) : ℝ) * 2 / 2 + 2 * 2 = 1 := by norm_num
    rw [hsub, hadd, hc] at h
    simpa using h
  · have h1 : H (wave (2 * Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))) =
        ((-((3 : ℕ) : ℝ) * 2 / 2 +
          2 * 2 * (1 - Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))) : ℝ) : ℂ) •
          wave (2 * Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) := (hwave 1).2
    have hk : 2 * Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) = 2 * Real.pi / 3 := by
      push_cast; ring
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    have he : -((3 : ℕ) : ℝ) * 2 / 2 + 2 * 2 * (1 - Real.cos (2 * Real.pi / 3)) = 3 := by
      rw [hcos]; norm_num
    rw [hk, he] at h1
    simpa using h1
  · have hleast : IsLeast {E : ℝ | ∃ v : SpinSpace, v ≠ 0 ∧ H v = (E : ℂ) • v}
        (-((3 : ℕ) : ℝ) * 2 / 2) := hpos'.1
    rw [hEg] at hleast
    exact hleast

/-- Genuine negative boundary test: dropping ONLY `0 < A` by taking the antiferromagnetic coupling
`A = -2 < 0` on the `N = 3` ring (`hN : 3 ≤ 3` still holds) gives polarized energy `Eg = 3`, while
the `q = 1` spin wave is a nonzero eigenvector with energy `-3 < 3`, refuting
`IsLeast {E | ∃ v ≠ 0, H v = E • v} Eg`. -/
theorem one_magnon_states_ground_fails_for_antiferromagnet :
    letI : NeZero 3 := ⟨by decide⟩
    letI : DecidableEq (ZMod 3 → Fin 2) := Classical.decEq _
    let Config := ZMod 3 → Fin 2
    let SpinSpace := EuclideanSpace ℂ Config
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJx 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJy 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJz 2]
    let site : Matrix (Fin 2) (Fin 2) ℂ → ZMod 3 → Matrix Config Config ℂ :=
      fun B n => Matrix.of fun s t =>
        B (s n) (t n) * ∏ j ∈ Finset.univ.erase n, (if s j = t j then 1 else 0)
    let H : SpinSpace →ₗ[ℂ] SpinSpace :=
      Matrix.toEuclideanLin
        ((-((-2 : ℝ) : ℂ) / 2) • ∑ n : ZMod 3, ∑ j : Fin 3, site (σ j) n * site (σ j) (n + 1))
    let Eg : ℝ := -((3 : ℕ) : ℝ) * (-2) / 2
    ¬ IsLeast {E : ℝ | ∃ v : SpinSpace, v ≠ 0 ∧ H v = (E : ℂ) • v} Eg := by
  intro Config SpinSpace σ site H Eg hleast
  obtain ⟨_, _, _, _, hwave, _, _⟩ := one_magnon_states 3 (le_refl 3) (-2)
  obtain ⟨hw_ne, hw_eig⟩ := hwave 1
  have hcos : Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) = -1 / 2 := by
    have : 2 * Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
      push_cast; ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have he : -((3 : ℕ) : ℝ) * (-2 : ℝ) / 2 + 2 * (-2 : ℝ) *
      (1 - Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))) = -3 := by
    rw [hcos]; norm_num
  have hmem : (-3 : ℝ) ∈ {E : ℝ | ∃ v : SpinSpace, v ≠ 0 ∧ H v = (E : ℂ) • v} := by
    refine ⟨_, hw_ne, ?_⟩
    dsimp only at hw_eig
    rw [he] at hw_eig
    exact hw_eig
  have hle : Eg ≤ -3 := hleast.2 hmem
  have hEg : Eg = 3 := by norm_num [Eg]
  linarith

end DomainsTest.Physics.OneMagnonStatesComplete
