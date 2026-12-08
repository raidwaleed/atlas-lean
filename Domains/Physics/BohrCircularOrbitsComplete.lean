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

/-! # Bohr's circular orbits of a one-electron atom -/

namespace WantedExt.Physics

open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

/-- Bohr's circular Coulomb orbits about a fixed, infinitely heavy nucleus, with positive
electron mass `m`, reduced Planck constant `hbar`, coupling `k`, radius `r` and speed `v`.
The nonrelativistic circular-orbit condition is `m * v ^ 2 / r = k / r ^ 2`.
With `h = 2 * π * hbar`, orbital frequency `f = v / (2 * π * r)`, angular momentum
`L = m * v * r`, kinetic energy `T = m * v ^ 2 / 2`, potential energy `V = -k / r`, and
binding energy `W = -(T + V)`:

1. Every circular orbit satisfies `V = -2 * T` and `W = T > 0`.
2. For each positive principal quantum number `n`, `L = n * hbar` selects exactly one
   radius-speed pair, `rₙ = n ^ 2 * hbar ^ 2 / (m * k)` and `vₙ = k / (n * hbar)`.
   Its orbital frequency is `m * k ^ 2 / (2 * π * hbar ^ 3 * n ^ 3)` and its energy is
   `-R / n ^ 2`, where `R = m * k ^ 2 / (2 * hbar ^ 2)`.
3. On any circular orbit, `L = n * hbar` is equivalent to `W = n * h * f / 2`.
4. In SI units, substituting `k = Z * e ^ 2 / (4 * π * ε₀)` yields
   `rₙ = n ^ 2 * a₀ / Z` and `vₙ = Z * α * c / n`, with
   `a₀ = 4 * π * ε₀ * hbar ^ 2 / (m * e ^ 2)` and
   `α = e ^ 2 / (4 * π * ε₀ * hbar * c)`.
   Here `Z`, `ε₀` and `c` are positive and `e ≠ 0`, ensuring meaningful SI denominators.
   For a three-dimensional hydrogen-like atom with the same mass and coupling and
   `hbar = Constants.ℏ`, these energies are its Bohr levels. Physlib's zero-based index `j`
   corresponds to principal number `j.succPNat`; nuclear charge is already in `k`, as in
   `energyLevel_eq_hydrogenEnergy`.

Uniqueness concerns radius and speed, independently of orientation and phase. This is the
classical stationary-orbit model, with no radiation on a stationary orbit.

Source: N. Bohr, "On the constitution of atoms and molecules", Philosophical Magazine,
Series 6, 26 (1913), 1–25, Part I, Section 1, pp. 3 and 5, Eqs. (2)–(3), and Section 3,
p. 15. https://doi.org/10.1080/14786441308634955 -/
public theorem bohr_circular_orbits {m hbar k : ℝ}
    (hm : 0 < m) (hhbar : 0 < hbar) (hk : 0 < k) :
    let N : ℕ+ → ℝ := fun n => ((n : ℕ) : ℝ)
    let h : ℝ := 2 * Real.pi * hbar
    let circular : ℝ → ℝ → Prop := fun r v =>
      0 < r ∧ 0 < v ∧ m * v ^ 2 / r = k / r ^ 2
    let f : ℝ → ℝ → ℝ := fun r v => v / (2 * Real.pi * r)
    let L : ℝ → ℝ → ℝ := fun r v => m * v * r
    let T : ℝ → ℝ := fun v => m * v ^ 2 / 2
    let V : ℝ → ℝ := fun r => -k / r
    let W : ℝ → ℝ → ℝ := fun r v => -(T v + V r)
    let R : ℝ := m * k ^ 2 / (2 * hbar ^ 2)
    let rₙ : ℕ+ → ℝ := fun n => N n ^ 2 * hbar ^ 2 / (m * k)
    let vₙ : ℕ+ → ℝ := fun n => k / (N n * hbar)
    (∀ r v : ℝ, circular r v →
      V r = -2 * T v ∧ W r v = T v ∧ 0 < T v) ∧
    (∀ n : ℕ+,
      (∀ r v : ℝ, (circular r v ∧ L r v = N n * hbar) ↔
        (r = rₙ n ∧ v = vₙ n)) ∧
      f (rₙ n) (vₙ n) = m * k ^ 2 / (2 * Real.pi * hbar ^ 3 * N n ^ 3) ∧
      T (vₙ n) + V (rₙ n) = -R / N n ^ 2) ∧
    (∀ (n : ℕ+) (r v : ℝ), circular r v →
      (L r v = N n * hbar ↔ W r v = N n * h * f r v / 2)) ∧
    (∀ Z e ε₀ c : ℝ, 0 < Z → e ≠ 0 → 0 < ε₀ → 0 < c →
      k = Z * e ^ 2 / (4 * Real.pi * ε₀) →
      let a₀ : ℝ := 4 * Real.pi * ε₀ * hbar ^ 2 / (m * e ^ 2)
      let α : ℝ := e ^ 2 / (4 * Real.pi * ε₀ * hbar * c)
      ∀ n : ℕ+, rₙ n = N n ^ 2 * a₀ / Z ∧ vₙ n = Z * α * c / N n) ∧
    (∀ H : QuantumMechanics.HydrogenAtom 3, H.m = m → H.k = k →
      hbar = (Constants.ℏ : ℝ) → ∀ j : ℕ,
      T (vₙ j.succPNat) + V (rₙ j.succPNat) = H.energyLevel j ∧
      H.energyLevel j = hydrogenEnergy 1 R j.succPNat) := by
  intro N h circular f L T V W R rₙ vₙ
  have hNpos : ∀ n : ℕ+, 0 < N n := fun n => Nat.cast_pos.mpr n.pos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : ∀ r v : ℝ, circular r v → V r = -2 * T v ∧ W r v = T v ∧ 0 < T v := by
    rintro r v ⟨hr, hv, hcirc⟩
    have hmv2 : m * v ^ 2 = k / r := by
      have h1 := congrArg (fun x => x * r) hcirc
      field_simp [ne_of_gt hr] at h1 ⊢
      linarith
    have hV : V r = -2 * T v := by
      dsimp [V, T]
      rw [hmv2]
      ring
    refine ⟨hV, ?_, ?_⟩
    · dsimp [W]; linarith
    · dsimp [T]; positivity
  have h2 : ∀ n : ℕ+,
      (∀ r v : ℝ, (circular r v ∧ L r v = N n * hbar) ↔ (r = rₙ n ∧ v = vₙ n)) ∧
      f (rₙ n) (vₙ n) = m * k ^ 2 / (2 * Real.pi * hbar ^ 3 * N n ^ 3) ∧
      T (vₙ n) + V (rₙ n) = -R / N n ^ 2 := by
    intro n
    have hn : 0 < N n := hNpos n
    refine ⟨?_, ?_, ?_⟩
    · intro r v
      constructor
      · rintro ⟨⟨hr, hv, hcirc⟩, hL⟩
        have hmv2r : m * v ^ 2 * r = k := by
          field_simp [ne_of_gt hr] at hcirc
          linarith
        have hv_eq : v = vₙ n := by
          dsimp [vₙ]
          dsimp [L] at hL
          have h1 : v * (N n * hbar) = k := by
            calc v * (N n * hbar) = v * (m * v * r) := by rw [← hL]
              _ = m * v ^ 2 * r := by ring
              _ = k := hmv2r
          field_simp [ne_of_gt hn, ne_of_gt hhbar]
          linarith
        have hr_eq : r = rₙ n := by
          dsimp [rₙ]
          dsimp [L] at hL
          rw [hv_eq] at hL
          dsimp [vₙ] at hL
          field_simp [ne_of_gt hm, ne_of_gt hk, ne_of_gt hn, ne_of_gt hhbar] at hL ⊢
          nlinarith
        exact ⟨hr_eq, hv_eq⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨by dsimp [rₙ]; positivity, by dsimp [vₙ]; positivity, ?_⟩, ?_⟩
        · dsimp [rₙ, vₙ]
          field_simp [ne_of_gt hm, ne_of_gt hk, ne_of_gt hn, ne_of_gt hhbar]
        · dsimp [L, rₙ, vₙ]
          field_simp [ne_of_gt hm, ne_of_gt hk, ne_of_gt hn, ne_of_gt hhbar]
    · dsimp [f, rₙ, vₙ]
      field_simp [ne_of_gt hm, ne_of_gt hk, ne_of_gt hn, ne_of_gt hhbar, hpi]
    · dsimp [T, V, R, rₙ, vₙ]
      field_simp [ne_of_gt hm, ne_of_gt hk, ne_of_gt hn, ne_of_gt hhbar]
      ring
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rintro n r v hcirc
    have ⟨_, hW, _⟩ := h1 r v hcirc
    rcases hcirc with ⟨hr, hv, _⟩
    rw [hW]
    dsimp [L, T, h, f]
    have hmul : v / (2 * r) ≠ 0 := by positivity
    constructor
    · intro hL
      field_simp [ne_of_gt hr, hpi]
      nlinarith
    · intro hW'
      field_simp [ne_of_gt hr, hpi] at hW'
      exact hW'
  · intro Z e ε₀ c hZ he hε₀ hc hk_eq a₀ α n
    have hn : 0 < N n := hNpos n
    constructor
    · dsimp [rₙ, a₀]
      rw [hk_eq]
      field_simp [ne_of_gt hm, ne_of_gt hZ, he, ne_of_gt hε₀, hpi]
    · dsimp [vₙ, α]
      rw [hk_eq]
      field_simp [ne_of_gt hn, ne_of_gt hhbar, ne_of_gt hε₀, ne_of_gt hc, hpi]
  · intro H hHm hHk hHhbar j
    have hE := (h2 j.succPNat).2.2
    have hRyd : H.rydbergEnergy = R := by
      rw [QuantumMechanics.HydrogenAtom.rydbergEnergy_eq, hHm, hHk, ← hHhbar]
    have hlevel : H.energyLevel j = hydrogenEnergy 1 R j.succPNat := by
      rw [energyLevel_eq_hydrogenEnergy H rfl j, hRyd]
    have hhyd : hydrogenEnergy 1 R j.succPNat = -R / N j.succPNat ^ 2 := by
      simp [hydrogenEnergy, N]
    exact ⟨hE.trans (hhyd.symm.trans hlevel.symm), hlevel⟩

end WantedExt.Physics
