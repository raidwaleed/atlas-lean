/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Compton scattering energy relation

This module proves Arthur Compton's (1923) relativistic scattering relations for an elastic
collision of a photon of energy $E$ with a free electron of rest mass $m$ at rest:
$$E' = \frac{E}{1 + \frac{E}{m c^2}(1 - \cos\theta)}, \qquad
  \lambda' - \lambda = \frac{h}{m c}(1 - \cos\theta),$$
together with the recoil kinetic energy $E_e - m c^2 = E - E'$ and its strict monotonicity in the
scattering angle $\theta \in [0, \pi]$.

Sources: A. H. Compton, *Physical Review* 21 (1923), 483–502; MIT Junior Lab guide (8.13–8.14).
-/

open Set

namespace WantedExt.Physics

open Real InnerProductGeometry

set_option linter.unusedVariables false in
/-- Let `m > 0` be the electron mass, `c > 0` the speed of light and `h > 0` Planck's constant. A
photon with energy `E > 0` and momentum `(E / c) • e`, for a unit vector `e` of `ℝ³`, collides
elastically with a free electron at rest. After the collision the photon has energy `E' > 0` and
momentum `(E' / c) • e'`, for a unit vector `e'` whose angle to `e` is `θ ∈ [0, π]`, and the
electron has momentum `pₑ` and energy `Eₑ = √((m c²)² + c² ‖pₑ‖²)`. Total energy
`E + m c² = E' + Eₑ` and total momentum `(E / c) • e = (E' / c) • e' + pₑ` are conserved. Then

* `E' = E / (1 + (E / (m c²)) (1 - cos θ))` and `1 / E' - 1 / E = (1 - cos θ) / (m c²)`;
* with `λ = h c / E` and `λ' = h c / E'`, the Compton shift is `λ' - λ = (h / (m c)) (1 - cos θ)`;
* the electron's kinetic energy is `Eₑ - m c² = E - E'`, and, as a function of the scattering angle
  by the first item, `θ ↦ E - E / (1 + (E / (m c²)) (1 - cos θ))` is `0` at `θ = 0` and strictly
  increasing on `[0, π]`.

The electron's binding energy is neglected: the target is free and at rest.

Source: MIT Department of Physics, *Compton Scattering* (Junior Lab guide, 8.13–8.14), Eq. (1) and
Eq. (C4); A. H. Compton, *A quantum theory of the scattering of X-rays by light elements*,
Physical Review 21 (1923), 483–502. -/
public theorem compton_scattering_energy {m c h E E' θ : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hh : 0 < h) (hE : 0 < E) (hE' : 0 < E') (e e' pₑ : EuclideanSpace ℝ (Fin 3))
    (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hθ : θ ∈ Icc 0 π) (hangle : angle e e' = θ)
    (hEnergy : E + m * c ^ 2 = E' + √((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2))
    (hMomentum : (E / c) • e = (E' / c) • e' + pₑ) :
    (E' = E / (1 + (E / (m * c ^ 2)) * (1 - cos θ)) ∧
      1 / E' - 1 / E = (1 - cos θ) / (m * c ^ 2)) ∧
    (h * c / E' - h * c / E = h / (m * c) * (1 - cos θ)) ∧
    (√((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2) - m * c ^ 2 = E - E' ∧
      E - E / (1 + (E / (m * c ^ 2)) * (1 - cos 0)) = 0 ∧
      StrictMonoOn (fun φ : ℝ => E - E / (1 + (E / (m * c ^ 2)) * (1 - cos φ))) (Icc 0 π)) := by
  have hcp : c • pₑ = E • e - E' • e' := by
    have hp : pₑ = (E / c) • e - (E' / c) • e' := eq_sub_of_add_eq' hMomentum.symm
    rw [hp, smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne']
  have hinner : @inner ℝ _ _ e e' = cos θ := by
    have hcos := cos_angle e e'
    rw [hangle, he, he', mul_one, div_one] at hcos
    exact hcos.symm
  have hnorm_sq : c ^ 2 * ‖pₑ‖ ^ 2 = E ^ 2 + E' ^ 2 - 2 * E * E' * cos θ := by
    have h1 : c ^ 2 * ‖pₑ‖ ^ 2 = ‖c • pₑ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
    rw [h1, hcp, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hE.le,
      Real.norm_of_nonneg hE'.le, he, he', mul_one, mul_one, real_inner_smul_left,
      real_inner_smul_right, hinner]
    ring
  have hcore : m * c ^ 2 * (E - E') = E * E' * (1 - cos θ) := by
    have hsqrt_eq : √((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2) = E - E' + m * c ^ 2 := by
      linarith [hEnergy]
    have hsq := congrArg (· ^ 2) hsqrt_eq
    rw [Real.sq_sqrt (by positivity), hnorm_sq] at hsq
    nlinarith
  have hmc2_pos : 0 < m * c ^ 2 := by positivity
  have hden_pos : 0 < 1 + E / (m * c ^ 2) * (1 - cos θ) := by
    have hcos1 : 0 ≤ 1 - cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    have hterm : 0 ≤ E / (m * c ^ 2) * (1 - cos θ) := mul_nonneg (by positivity) hcos1
    linarith
  have hE'_eq : E' = E / (1 + E / (m * c ^ 2) * (1 - cos θ)) := by
    rw [eq_div_iff hden_pos.ne']
    field_simp
    linarith [hcore]
  have hinv_eq : 1 / E' - 1 / E = (1 - cos θ) / (m * c ^ 2) := by
    field_simp
    linarith [hcore]
  have hwave_eq : h * c / E' - h * c / E = h / (m * c) * (1 - cos θ) := by
    field_simp
    nlinarith [hcore]
  have hkin_eq : √((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2) - m * c ^ 2 = E - E' := by
    linarith [hEnergy]
  have hzero : E - E / (1 + E / (m * c ^ 2) * (1 - cos 0)) = 0 := by
    simp
  have hmono : StrictMonoOn
      (fun φ : ℝ => E - E / (1 + E / (m * c ^ 2) * (1 - cos φ))) (Icc 0 π) := by
    intro φ₁ hφ₁ φ₂ hφ₂ hlt
    have hcos_lt : cos φ₂ < cos φ₁ := Real.strictAntiOn_cos hφ₁ hφ₂ hlt
    have hden1_pos : 0 < 1 + E / (m * c ^ 2) * (1 - cos φ₁) := by
      have : 0 ≤ 1 - cos φ₁ := sub_nonneg.mpr (Real.cos_le_one φ₁)
      have : 0 ≤ E / (m * c ^ 2) * (1 - cos φ₁) := mul_nonneg (by positivity) this
      linarith
    have hden_lt : 1 + E / (m * c ^ 2) * (1 - cos φ₁) < 1 + E / (m * c ^ 2) * (1 - cos φ₂) := by
      have : 0 < E / (m * c ^ 2) := by positivity
      nlinarith
    have hdiv_lt : E / (1 + E / (m * c ^ 2) * (1 - cos φ₂)) <
        E / (1 + E / (m * c ^ 2) * (1 - cos φ₁)) :=
      div_lt_div_of_pos_left hE hden1_pos hden_lt
    linarith
  exact ⟨⟨hE'_eq, hinv_eq⟩, hwave_eq, ⟨hkin_eq, hzero, hmono⟩⟩

end WantedExt.Physics
