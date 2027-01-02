/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PhyslibExt.Mechanics.OrbitalPorts

/-!
# Deflection and closest approach of a point charge by a fixed Coulomb centre

The target states the classical orbit of a point charge scattered by a fixed point charge, for a
nonzero coupling, a positive incoming speed and a positive impact parameter: the deflection angle,
the hyperbolic orbit and, for repulsion, the closest approach. For repulsion it also states the
distance at which a particle aimed at the centre with the same speed stops. It also reduces the
motion of a particle and a target of finite mass under their mutual force to the fixed centre. The
motion of the scattered particle is a solution of Newton's equation on all of `ℝ` whose incoming
speed, direction and asymptote are given as `t → -∞`. Positions and velocities are in `Fin 3 → ℝ`,
with the dot product `⬝ᵥ`; the Euclidean distance from the centre is `OrbitalPorts.radius`, and the
squared speed is `OrbitalPorts.speedSq`.
-/

open Filter Matrix Real Set Topology

namespace CoulombDeflection

/-- **Deflection angle and closest approach in a repulsive Coulomb field.**
Let `m > 0`, `u > 0`, `p > 0` and `κ ≠ 0`. A particle of mass `m` has, at every real time `t`,
a position `x t ≠ 0` and a velocity `v t` in `Fin 3 → ℝ`, and solves Newton's equation for the
central force `κ x / r³` of a fixed point charge at the origin, where `r = √(x ⬝ᵥ x)` is the
Euclidean distance from the origin: `x' = v` and `v' = (κ / (m r³)) x`. The force is repulsive
for `κ > 0` and attractive for `κ < 0`. As `t → -∞`, the velocity tends to `u e` for a unit
vector `e`, and the component `x t - (x t ⬝ᵥ e) e` of the position orthogonal to `e` tends to
a vector `a` with `a ⬝ᵥ e = 0` and `√(a ⬝ᵥ a) = p`: the path is asymptotic to the line through
`a` with direction `e`, at distance `p` from the origin. Let `b = 2 |κ| / (m u²)`,
`ε = √(1 + (2 p / b)²)`, `ℓ = 2 p² / b`, `r_min = b / 2 + √(b² / 4 + p²)` and
`Φ q = 2 arctan (b / (2 q))` for real `q`.

* As `t → +∞`, the velocity tends to `u e'` for a unit vector `e'`. The deflection angle
  `φ = arccos (e' ⬝ᵥ e)` lies in `(0, π)`, `e' ⬝ᵥ e = cos φ`, `cot (φ / 2) = 2 p / b`, and
  `φ = Φ p`.
* There are orthonormal vectors `e₁` and `e₂` such that, writing a point of their plane as
  `s e₁ + w e₂`, the orbit (the range of `x`) is the set of points of that plane whose distance
  `√(s² + w²)` from the origin is `ε s - ℓ` if `κ > 0`, and `ℓ - ε s` if `κ < 0`. Each of these
  sets is one branch of the hyperbola `(ε s - ℓ)² = s² + w²`, of eccentricity `ε`, with foci at
  the origin and at `(2 ε ℓ / (ε² - 1)) e₁`: for `κ > 0` the branch nearer the second focus,
  so that the origin is its outer focus; for `κ < 0` the branch nearer the origin, its inner
  focus.
* If `κ > 0`, the least distance from the origin over all times is `r_min`, and
  `r_min = (b / 2) (1 + 1 / sin (φ / 2))`. At every time at which the distance is `r_min`, the
  speed `√(v ⬝ᵥ v)` is `u p / r_min`, and `u p / r_min = u √(1 - b / r_min)`.
* For either sign of `κ`, `Φ` is strictly decreasing on `(0, ∞)` and maps `(0, ∞)` bijectively
  onto `(0, π)`; `Φ q → π` as `q → 0⁺` and `Φ q → 0` as `q → ∞`.
* If `κ > 0`, `b` is the distance at which a particle aimed at the origin stops: for every
  solution `y`, `z` of the same equation on all of `ℝ` (`y' = z` and `z' = (κ / (m r³)) y` with
  `r = √(y ⬝ᵥ y)`), with `y t ≠ 0` for every `t`, whose velocity `z` tends to `u e` and whose
  component `y t - (y t ⬝ᵥ e) e` orthogonal to `e` tends to `0` as `t → -∞`, the least distance
  from the origin over all times is `b`, and `z t = 0` at every time `t` at which the distance
  is `b`.
* Target of finite mass `M > 0`: let a particle of mass `m` at `x₁` with velocity `v₁` and a
  target of mass `M` at `x₂` with velocity `v₂`, with `x₁ t ≠ x₂ t`, `x₁' = v₁` and `x₂' = v₂` at
  every real time, move under their mutual force, `v₁' = (κ / (m ρ³)) (x₁ - x₂)` and
  `v₂' = -(κ / (M ρ³)) (x₁ - x₂)` with `ρ` the distance `√((x₁ - x₂) ⬝ᵥ (x₁ - x₂))`. Then
  `x₁ t - x₂ t ≠ 0`, and the relative position `x₁ - x₂` and velocity `v₁ - v₂` solve the
  equation of the fixed centre with `m` replaced by `μ = m M / (m + M)`. The velocity
  `V = (m v₁ + M v₂) / (m + M)` of the centre of mass has derivative `0` at every time, so it is
  constant, and the velocities in the centre-of-mass frame are `v₁ - V = (M / (m + M)) (v₁ - v₂)`
  and `v₂ - V = -(m / (m + M)) (v₁ - v₂)`. Applied to the
  relative motion, with `m` replaced by `μ` and with `u`, `e`, `a` and `p` taken from the incoming
  relative velocity and relative position, the statements above give its deflection angle `φ`;
  by these two identities, `φ` is also the angle through which each body's velocity turns in the
  centre-of-mass frame.

Source: the page cites [E. Rutherford, *The scattering of α and β particles by matter and the
structure of the atom* (Philosophical Magazine, Series 6, 21, 1911, pp. 669–688), Section 2,
pp. 671–673, Eq. (1) and the footnote on attractive forces][rutherford1911scattering]
(not read; unverified). -/
public theorem_wanted deflection_angle_and_closest_approach {m u p κ : ℝ}
    (hm : 0 < m) (hu : 0 < u) (hp : 0 < p) (hκ : κ ≠ 0)
    (x v : ℝ → Fin 3 → ℝ) (e a : Fin 3 → ℝ)
    (hx : ∀ t, x t ≠ 0)
    (hxv : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v ((κ / (m * OrbitalPorts.radius (x t) ^ 3)) • x t) t)
    (he : e ⬝ᵥ e = 1) (hin : Tendsto v atBot (𝓝 (u • e)))
    (hae : a ⬝ᵥ e = 0) (hap : OrbitalPorts.radius a = p)
    (hasym : Tendsto (fun t => x t - (x t ⬝ᵥ e) • e) atBot (𝓝 a)) :
    let b := 2 * |κ| / (m * u ^ 2)
    let ε := √(1 + (2 * p / b) ^ 2)
    let ℓ := 2 * p ^ 2 / b
    let rmin := b / 2 + √(b ^ 2 / 4 + p ^ 2)
    let Φ : ℝ → ℝ := fun q => 2 * arctan (b / (2 * q))
    (∃ e' : Fin 3 → ℝ, e' ⬝ᵥ e' = 1 ∧ Tendsto v atTop (𝓝 (u • e')) ∧
      (let φ := arccos (e' ⬝ᵥ e)
       φ ∈ Ioo 0 π ∧ e' ⬝ᵥ e = cos φ ∧ cot (φ / 2) = 2 * p / b ∧ φ = Φ p ∧
       ∃ e₁ e₂ : Fin 3 → ℝ, e₁ ⬝ᵥ e₁ = 1 ∧ e₂ ⬝ᵥ e₂ = 1 ∧ e₁ ⬝ᵥ e₂ = 0 ∧
        (0 < κ →
          range x = {y | ∃ s w : ℝ, y = s • e₁ + w • e₂ ∧ ε * s - ℓ = √(s ^ 2 + w ^ 2)} ∧
          IsLeast (range fun t => OrbitalPorts.radius (x t)) rmin ∧
          rmin = b / 2 * (1 + 1 / sin (φ / 2)) ∧
          (∀ t, OrbitalPorts.radius (x t) = rmin →
            √(OrbitalPorts.speedSq (v t)) = u * p / rmin) ∧
          u * p / rmin = u * √(1 - b / rmin)) ∧
        (κ < 0 →
          range x = {y | ∃ s w : ℝ, y = s • e₁ + w • e₂ ∧ ℓ - ε * s = √(s ^ 2 + w ^ 2)}))) ∧
    (StrictAntiOn Φ (Ioi 0) ∧ BijOn Φ (Ioi 0) (Ioo 0 π) ∧
      Tendsto Φ (𝓝[>] 0) (𝓝 π) ∧ Tendsto Φ atTop (𝓝 0)) ∧
    (0 < κ → ∀ y z : ℝ → Fin 3 → ℝ, (∀ t, y t ≠ 0) → (∀ t, HasDerivAt y (z t) t) →
      (∀ t, HasDerivAt z ((κ / (m * OrbitalPorts.radius (y t) ^ 3)) • y t) t) →
      Tendsto z atBot (𝓝 (u • e)) → Tendsto (fun t => y t - (y t ⬝ᵥ e) • e) atBot (𝓝 0) →
      IsLeast (range fun t => OrbitalPorts.radius (y t)) b ∧
        ∀ t, OrbitalPorts.radius (y t) = b → z t = 0) ∧
    (∀ M : ℝ, 0 < M → ∀ x₁ v₁ x₂ v₂ : ℝ → Fin 3 → ℝ, (∀ t, x₁ t ≠ x₂ t) →
      (∀ t, HasDerivAt x₁ (v₁ t) t) → (∀ t, HasDerivAt x₂ (v₂ t) t) →
      (∀ t, HasDerivAt v₁
        ((κ / (m * OrbitalPorts.radius (x₁ t - x₂ t) ^ 3)) • (x₁ t - x₂ t)) t) →
      (∀ t, HasDerivAt v₂
        (-((κ / (M * OrbitalPorts.radius (x₁ t - x₂ t) ^ 3)) • (x₁ t - x₂ t))) t) →
      let μ := m * M / (m + M)
      let V : ℝ → Fin 3 → ℝ := fun t => (m + M)⁻¹ • (m • v₁ t + M • v₂ t)
      ∀ t, x₁ t - x₂ t ≠ 0 ∧ HasDerivAt (fun s => x₁ s - x₂ s) (v₁ t - v₂ t) t ∧
        HasDerivAt (fun s => v₁ s - v₂ s)
          ((κ / (μ * OrbitalPorts.radius (x₁ t - x₂ t) ^ 3)) • (x₁ t - x₂ t)) t ∧
        HasDerivAt V 0 t ∧ v₁ t - V t = (M / (m + M)) • (v₁ t - v₂ t) ∧
        v₂ t - V t = -((m / (m + M)) • (v₁ t - v₂ t)))

end CoulombDeflection
