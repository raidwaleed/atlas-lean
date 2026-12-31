/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.OrderClosed

/-!
# Group and phase velocity of a wave packet

For a dispersion relation `ω : ℝ → ℝ` and a central wavenumber `k₀`, the group velocity `v_g` is
Mathlib's `deriv ω k₀`, which is `ω' k₀` where `ω` is differentiable and `0` otherwise, and the
phase velocity is `v_p = ω k₀ / k₀`, which Lean sets to `0` at `k₀ = 0`. A packet with amplitude `a`
is `u x t = ∫ a k e^{i (k x - ω k t)} dk` and its envelope is `𝒜 ξ = ∫ a k e^{i (k - k₀) ξ} dk`.
Both are Bochner integrals over `ℝ` for Lebesgue measure, with value `0` when the integrand is not
integrable.

## Main results

The first three results assume `k₀ ≠ 0`, `δ > 0`, `ω` of class `C¹` on an open interval
containing the band `[k₀ - δ, k₀ + δ]`, and `a` integrable with support in the band.

* `MathlibExt.Physics.wavePacket_of_linear`: if `ω k = c k` on the band, then
  `u x t = u (x - c t) 0` for all `x, t`, and `v_g = v_p = c`.
* `MathlibExt.Physics.wavePacket_of_affine`: if `ω k = ω k₀ + v_g (k - k₀)` on the band, then
  `u x t = e^{i (k₀ x - ω k₀ t)} 𝒜 (x - v_g t)`, so `‖u x t‖ = ‖𝒜 (x - v_g t)‖`; the carrier
  equals `e^{i k₀ (x - v_p t)}`, and `v_p ≠ v_g` exactly when `ω k₀ ≠ v_g k₀`.
* `MathlibExt.Physics.linearisedPacket_eq`: with no condition on the shape of `ω`, the packet with
  `ω` replaced by its tangent line at `k₀` equals `e^{i (k₀ x - ω k₀ t)} 𝒜 (x - v_g t)`, and agrees
  with `u` at `t = 0`, where both equal `e^{i k₀ x} 𝒜 x`.
* `MathlibExt.Physics.groupVelocity_sqrt_mul`: for `ω k = √(g k)`, every real `g` and `k₀ > 0`,
  `v_g = v_p / 2`.
* `MathlibExt.Physics.phaseVelocity_mul_groupVelocity_sqrt`: for `ω k = √(c² k² + μ²)` with
  `μ > 0` and `k₀ ≠ 0`, `v_g = c² k₀ / ω k₀` and `v_p v_g = c²`.
* `MathlibExt.Physics.abs_groupVelocity_sqrt_lt`: for the same relation with `c > 0` and `μ > 0`,
  `|v_g| < c` at every `k₀`.

When `ω` is not affine on the band, nothing is stated here about the difference between the packet
and the linearised packet at times `t ≠ 0`; the spreading of a Gaussian packet is not stated either.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (Basic Books, 2010), Secs. 48-4 to 48-6; NPTEL course *Wave Propagation in
Continuous Media*, course notes, lecture 8, "Dispersion and Propagation of Wave Packets".
-/

open MeasureTheory Complex

namespace MathlibExt.Physics

@[expose] public section

/-- The **group velocity** `ω' k₀` of the dispersion relation `ω` at the wavenumber `k₀`
(Mathlib's `deriv`, which is `0` where `ω` is not differentiable). -/
noncomputable def groupVelocity (ω : ℝ → ℝ) (k₀ : ℝ) : ℝ :=
  deriv ω k₀

/-- The **phase velocity** `ω k₀ / k₀` of the dispersion relation `ω` at the wavenumber `k₀`.
Lean's division gives `0` at `k₀ = 0`, where the phase velocity is undefined. -/
noncomputable def phaseVelocity (ω : ℝ → ℝ) (k₀ : ℝ) : ℝ :=
  ω k₀ / k₀

/-- The **wave packet** `u x t = ∫ a k e^{i (k x - ω k t)} dk` with amplitude `a` and dispersion
relation `ω` (a Bochner integral over `ℝ` for Lebesgue measure, which is `0` when the integrand
is not integrable). -/
noncomputable def wavePacket (a : ℝ → ℂ) (ω : ℝ → ℝ) (x t : ℝ) : ℂ :=
  ∫ k : ℝ, a k * exp (((k * x - ω k * t : ℝ) : ℂ) * I)

/-- The **envelope** `𝒜 ξ = ∫ a k e^{i (k - k₀) ξ} dk` of the amplitude `a` about the wavenumber
`k₀` (a Bochner integral over `ℝ` for Lebesgue measure, `0` when the integrand is not
integrable). -/
noncomputable def packetEnvelope (a : ℝ → ℂ) (k₀ ξ : ℝ) : ℂ :=
  ∫ k : ℝ, a k * exp ((((k - k₀) * ξ : ℝ) : ℂ) * I)

/-- If `ω` agrees on the support of `a` with an affine function of slope `v` through
`(k₀, ω k₀)`, the packet is the carrier times the envelope evaluated at `x - v t`. -/
private theorem wavePacket_eq_carrier_mul (a : ℝ → ℂ) (ω : ℝ → ℝ) (k₀ v : ℝ) (s : Set ℝ)
    (hsupp : Function.support a ⊆ s) (hω : ∀ k ∈ s, ω k = ω k₀ + v * (k - k₀)) (x t : ℝ) :
    wavePacket a ω x t =
      exp (((k₀ * x - ω k₀ * t : ℝ) : ℂ) * I) * packetEnvelope a k₀ (x - v * t) := by
  unfold wavePacket packetEnvelope
  rw [← integral_const_mul]
  congr 1
  funext k
  by_cases hk : a k = 0
  · simp [hk]
  · have hks : k ∈ s := hsupp hk
    rw [hω k hks, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- The packet at `t = 0` is `e^{i k₀ x} 𝒜 x`, for every amplitude and dispersion relation. -/
private theorem wavePacket_zero_time (a : ℝ → ℂ) (ω : ℝ → ℝ) (k₀ x : ℝ) :
    wavePacket a ω x 0 = exp (((k₀ * x : ℝ) : ℂ) * I) * packetEnvelope a k₀ x := by
  unfold wavePacket packetEnvelope
  rw [← integral_const_mul]
  congr 1
  funext k
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The derivative at `k₀` of a function that agrees with `k ↦ ω k₀ + v (k - k₀)` on
`[k₀ - δ, k₀ + δ]`, `δ > 0`, is `v`. -/
private theorem deriv_of_affine_on_band (ω : ℝ → ℝ) (k₀ δ v : ℝ) (hδ : 0 < δ)
    (hω : ∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ), ω k = ω k₀ + v * (k - k₀)) :
    deriv ω k₀ = v := by
  have hev : ω =ᶠ[nhds k₀] fun k ↦ ω k₀ + v * (k - k₀) :=
    Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) hω
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun k ↦ ω k₀ + v * (k - k₀)) (v * 1) k₀ :=
    (((hasDerivAt_id k₀).sub_const k₀).const_mul v).const_add (ω k₀)
  exact h.deriv.trans (mul_one v)

/-- **Linear dispersion: exact translation.** Let `k₀ ≠ 0` and `δ > 0`, let `ω` be `C¹` on an
open interval `(k₁, k₂)` containing `[k₀ - δ, k₀ + δ]`, and let `a` be integrable with support
in `[k₀ - δ, k₀ + δ]`. If `ω k = c k` on `[k₀ - δ, k₀ + δ]`, then the packet satisfies
`u x t = u (x - c t) 0` for all `x, t`, and the group and phase velocities at `k₀` both equal `c`.

The translation uses only the support of `a` and `ω k = c k` on the band; the group velocity also
uses `δ > 0`, and the phase velocity `k₀ ≠ 0`. The interval `(k₁, k₂)`, the `C¹` hypothesis and
the integrability of `a` are part of the setting but not needed (if `a` is not integrable, neither
integrand is, and both Bochner integrals are `0`). -/
theorem wavePacket_of_linear (a : ℝ → ℂ) (ω : ℝ → ℝ) (k₀ δ c : ℝ) (hk₀ : k₀ ≠ 0) (hδ : 0 < δ)
    {k₁ k₂ : ℝ} (_hk₁ : k₁ < k₀ - δ) (_hk₂ : k₀ + δ < k₂) (_hω : ContDiffOn ℝ 1 ω (Set.Ioo k₁ k₂))
    (_ha : Integrable a) (hsupp : Function.support a ⊆ Set.Icc (k₀ - δ) (k₀ + δ))
    (hlin : ∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ), ω k = c * k) :
    (∀ x t : ℝ, wavePacket a ω x t = wavePacket a ω (x - c * t) 0) ∧
      groupVelocity ω k₀ = c ∧ phaseVelocity ω k₀ = c := by
  have haff : ∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ), ω k = ω k₀ + c * (k - k₀) := by
    intro k hk
    have hk0 : k₀ ∈ Set.Icc (k₀ - δ) (k₀ + δ) := ⟨by linarith, by linarith⟩
    rw [hlin k hk, hlin k₀ hk0]
    ring
  refine ⟨fun x t ↦ ?_, deriv_of_affine_on_band ω k₀ δ c hδ haff, ?_⟩
  · unfold wavePacket
    congr 1
    funext k
    by_cases hk : a k = 0
    · simp [hk]
    · rw [hlin k (hsupp hk)]
      congr 2
      push_cast
      ring
  · have hk0 : k₀ ∈ Set.Icc (k₀ - δ) (k₀ + δ) := ⟨by linarith, by linarith⟩
    rw [phaseVelocity, hlin k₀ hk0]
    field_simp

/-- **Affine dispersion: exact rigid translation of the envelope.** Let `k₀ ≠ 0` and `δ > 0`, let
`ω` be `C¹` on an open interval `(k₁, k₂)` containing `[k₀ - δ, k₀ + δ]`, and let `a` be integrable
with support in `[k₀ - δ, k₀ + δ]`. Write `v_g = deriv ω k₀`, which is `ω' k₀` where `ω` is
differentiable at `k₀` and `0` otherwise, and `v_p = ω k₀ / k₀`. If `ω k = ω k₀ + v_g (k - k₀)` on
`[k₀ - δ, k₀ + δ]`, then for all `x, t`:

* `u x t = e^{i (k₀ x - ω k₀ t)} 𝒜 (x - v_g t)`;
* `‖u x t‖ = ‖𝒜 (x - v_g t)‖`, so the modulus moves rigidly at `v_g`;
* the carrier is `e^{i (k₀ x - ω k₀ t)} = e^{i k₀ (x - v_p t)}`, so its crests move at `v_p`;

and `v_p ≠ v_g` exactly when `ω k₀ ≠ v_g k₀`.

The formula for `u` uses only the support of `a` and the affine form of `ω` on the band; the
carrier and the comparison of velocities use `k₀ ≠ 0`. The interval `(k₁, k₂)`, `δ > 0`, the
`C¹` hypothesis and the integrability of `a` are part of the setting but not needed (if `a` is
not integrable, neither integrand is, and both Bochner integrals are `0`). -/
theorem wavePacket_of_affine (a : ℝ → ℂ) (ω : ℝ → ℝ) (k₀ δ : ℝ) (hk₀ : k₀ ≠ 0) (_hδ : 0 < δ)
    {k₁ k₂ : ℝ} (_hk₁ : k₁ < k₀ - δ) (_hk₂ : k₀ + δ < k₂) (_hω : ContDiffOn ℝ 1 ω (Set.Ioo k₁ k₂))
    (_ha : Integrable a) (hsupp : Function.support a ⊆ Set.Icc (k₀ - δ) (k₀ + δ))
    (haff : ∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ),
      ω k = ω k₀ + groupVelocity ω k₀ * (k - k₀)) :
    (∀ x t : ℝ, wavePacket a ω x t = exp (((k₀ * x - ω k₀ * t : ℝ) : ℂ) * I) *
        packetEnvelope a k₀ (x - groupVelocity ω k₀ * t)) ∧
      (∀ x t : ℝ, ‖wavePacket a ω x t‖ = ‖packetEnvelope a k₀ (x - groupVelocity ω k₀ * t)‖) ∧
      (∀ x t : ℝ, exp (((k₀ * x - ω k₀ * t : ℝ) : ℂ) * I) =
        exp (((k₀ * (x - phaseVelocity ω k₀ * t) : ℝ) : ℂ) * I)) ∧
      (phaseVelocity ω k₀ ≠ groupVelocity ω k₀ ↔ ω k₀ ≠ groupVelocity ω k₀ * k₀) := by
  have hu := wavePacket_eq_carrier_mul a ω k₀ (groupVelocity ω k₀) _ hsupp haff
  refine ⟨hu, fun x t ↦ ?_, fun x t ↦ ?_, ?_⟩
  · rw [hu, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · congr 3
    rw [phaseVelocity]
    field_simp
  · rw [phaseVelocity, Ne, Ne, div_eq_iff hk₀]

/-- **Tangent-line packet.** Let `k₀ ≠ 0` and `δ > 0`, let `ω` be `C¹` on an open interval
`(k₁, k₂)` containing `[k₀ - δ, k₀ + δ]`, and let `a` be integrable with support in
`[k₀ - δ, k₀ + δ]`; write `v_g = deriv ω k₀`, which is `ω' k₀` where `ω` is differentiable at `k₀`
and `0` otherwise. The linearised packet `u_lin`, the packet of `a` with `ω` replaced by its tangent
line `k ↦ ω k₀ + v_g (k - k₀)`, satisfies `u_lin x t = e^{i (k₀ x - ω k₀ t)} 𝒜 (x - v_g t)` for all
`x, t`, and `u_lin x 0 = u x 0` for all `x`. Both packets at `t = 0` equal `e^{i k₀ x} 𝒜 x`.

Nothing is stated about `u - u_lin` at `t ≠ 0`. Every hypothesis is part of the setting but not
needed: with `u_lin` defined by the line `k ↦ ω k₀ + v_g (k - k₀)`, the identities hold for every
amplitude and every function `ω`. Where `ω` is not differentiable at `k₀`, this line is constant. -/
theorem linearisedPacket_eq (a : ℝ → ℂ) (ω : ℝ → ℝ) (k₀ δ : ℝ) (_hk₀ : k₀ ≠ 0) (_hδ : 0 < δ)
    {k₁ k₂ : ℝ} (_hk₁ : k₁ < k₀ - δ) (_hk₂ : k₀ + δ < k₂) (_hω : ContDiffOn ℝ 1 ω (Set.Ioo k₁ k₂))
    (_ha : Integrable a) (_hsupp : Function.support a ⊆ Set.Icc (k₀ - δ) (k₀ + δ)) :
    (∀ x t : ℝ, wavePacket a (fun k ↦ ω k₀ + groupVelocity ω k₀ * (k - k₀)) x t =
        exp (((k₀ * x - ω k₀ * t : ℝ) : ℂ) * I) *
          packetEnvelope a k₀ (x - groupVelocity ω k₀ * t)) ∧
      (∀ x : ℝ, wavePacket a (fun k ↦ ω k₀ + groupVelocity ω k₀ * (k - k₀)) x 0 =
        wavePacket a ω x 0) ∧
      (∀ x : ℝ, wavePacket a ω x 0 = exp (((k₀ * x : ℝ) : ℂ) * I) * packetEnvelope a k₀ x) := by
  refine ⟨fun x t ↦ ?_, fun x ↦ ?_, fun x ↦ wavePacket_zero_time a ω k₀ x⟩
  · have h := wavePacket_eq_carrier_mul a (fun k ↦ ω k₀ + groupVelocity ω k₀ * (k - k₀)) k₀
      (groupVelocity ω k₀) Set.univ (Set.subset_univ _) (fun k _ ↦ by ring) x t
    simpa using h
  · simp [wavePacket]

/-- **Group and phase velocity of deep-water gravity waves.** For the dispersion relation
`ω k = √(g k)`, with any real `g`, and `k₀ > 0`, the group velocity at `k₀` is half the phase
velocity.

For `g > 0` this means `v_g = √(g / k₀) / 2`. For `g ≤ 0` (no physical meaning) Lean's
`Real.sqrt`, which is `0` on non-positive numbers, makes `ω` vanish for `k > 0`, so both velocities
are `0`. This paragraph is not part of the formal statement. -/
theorem groupVelocity_sqrt_mul (g k₀ : ℝ) (hk₀ : 0 < k₀) :
    groupVelocity (fun k ↦ √(g * k)) k₀ = phaseVelocity (fun k ↦ √(g * k)) k₀ / 2 := by
  rcases le_or_gt g 0 with hg | hg
  · have hev : (fun k ↦ √(g * k)) =ᶠ[nhds k₀] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hk₀] with k hk
      exact Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hg (le_of_lt hk))
    rw [groupVelocity, hev.deriv_eq, phaseVelocity,
      Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hg hk₀.le)]
    simp
  · have hpos : 0 < g * k₀ := mul_pos hg hk₀
    have h : HasDerivAt (fun k ↦ √(g * k)) (g * 1 / (2 * √(g * k₀))) k₀ :=
      ((hasDerivAt_id' k₀).const_mul g).sqrt hpos.ne'
    have hs : 0 < √(g * k₀) := Real.sqrt_pos.2 hpos
    have hsq : √(g * k₀) ^ 2 = g * k₀ := Real.sq_sqrt hpos.le
    rw [groupVelocity, h.deriv, phaseVelocity]
    field_simp
    nlinarith [hsq]

/-- **Group and phase velocity for relativistic dispersion.** For the dispersion relation
`ω k = √(c² k² + μ²)` with `μ > 0`, and `k₀ ≠ 0`, the group velocity at `k₀` is
`c² k₀ / ω k₀` and the product of the phase and group velocities is `c²`, for every real `c`.
The bound `|v_g| < c` needs `c > 0` and is `abs_groupVelocity_sqrt_lt`. -/
theorem phaseVelocity_mul_groupVelocity_sqrt (c μ k₀ : ℝ) (hμ : 0 < μ) (hk₀ : k₀ ≠ 0) :
    groupVelocity (fun k ↦ √(c ^ 2 * k ^ 2 + μ ^ 2)) k₀ =
        c ^ 2 * k₀ / √(c ^ 2 * k₀ ^ 2 + μ ^ 2) ∧
      phaseVelocity (fun k ↦ √(c ^ 2 * k ^ 2 + μ ^ 2)) k₀ *
        groupVelocity (fun k ↦ √(c ^ 2 * k ^ 2 + μ ^ 2)) k₀ = c ^ 2 := by
  have hpos : 0 < c ^ 2 * k₀ ^ 2 + μ ^ 2 := by positivity
  have h : HasDerivAt (fun k ↦ √(c ^ 2 * k ^ 2 + μ ^ 2))
      (c ^ 2 * (2 * k₀) / (2 * √(c ^ 2 * k₀ ^ 2 + μ ^ 2))) k₀ := by
    have h0 : HasDerivAt (fun k : ℝ ↦ c ^ 2 * k ^ 2 + μ ^ 2) (c ^ 2 * (2 * k₀)) k₀ := by
      simpa using ((hasDerivAt_pow 2 k₀).const_mul (c ^ 2)).add_const (μ ^ 2)
    exact h0.sqrt hpos.ne'
  have hs : 0 < √(c ^ 2 * k₀ ^ 2 + μ ^ 2) := Real.sqrt_pos.2 hpos
  have hvg : groupVelocity (fun k ↦ √(c ^ 2 * k ^ 2 + μ ^ 2)) k₀ =
      c ^ 2 * k₀ / √(c ^ 2 * k₀ ^ 2 + μ ^ 2) := by
    rw [groupVelocity, h.deriv]
    field_simp
  refine ⟨hvg, ?_⟩
  rw [hvg, phaseVelocity]
  field_simp

/-- **Bound on the group velocity for relativistic dispersion.** For the dispersion relation
`ω k = √(c² k² + μ²)` with `c > 0` and `μ > 0`, the group velocity satisfies `|v_g| < c` at every
wavenumber `k₀`.

The hypothesis `c > 0` cannot be dropped: for `c ≤ 0` the bound fails, since `|v_g| ≥ 0`. This
remark is not part of the formal statement. -/
theorem abs_groupVelocity_sqrt_lt (c μ k₀ : ℝ) (hc : 0 < c) (hμ : 0 < μ) :
    |groupVelocity (fun k ↦ √(c ^ 2 * k ^ 2 + μ ^ 2)) k₀| < c := by
  have hpos : 0 < c ^ 2 * k₀ ^ 2 + μ ^ 2 := by positivity
  have h0 : HasDerivAt (fun k : ℝ ↦ c ^ 2 * k ^ 2 + μ ^ 2) (c ^ 2 * (2 * k₀)) k₀ := by
    simpa using ((hasDerivAt_pow 2 k₀).const_mul (c ^ 2)).add_const (μ ^ 2)
  have h := h0.sqrt hpos.ne'
  have hs : 0 < √(c ^ 2 * k₀ ^ 2 + μ ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : √(c ^ 2 * k₀ ^ 2 + μ ^ 2) ^ 2 = c ^ 2 * k₀ ^ 2 + μ ^ 2 := Real.sq_sqrt hpos.le
  have key : |c * k₀| < √(c ^ 2 * k₀ ^ 2 + μ ^ 2) := by
    apply abs_lt_of_sq_lt_sq _ hs.le
    rw [hsq]
    nlinarith [sq_pos_of_pos hμ]
  have heq : c ^ 2 * (2 * k₀) / (2 * √(c ^ 2 * k₀ ^ 2 + μ ^ 2)) =
      c * (c * k₀) / √(c ^ 2 * k₀ ^ 2 + μ ^ 2) := by
    field_simp
  rw [groupVelocity, h.deriv, heq, abs_div, abs_mul, abs_of_pos hc, abs_of_pos hs,
    div_lt_iff₀ hs]
  exact mul_lt_mul_of_pos_left key hc

end

end MathlibExt.Physics
