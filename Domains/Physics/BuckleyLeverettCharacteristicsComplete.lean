/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.FluidMechanics.ImmiscibleDisplacement
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

namespace WantedExt.Physics

/-- **Buckley–Leverett characteristics before shocks.** Let `S t x` be a jointly `C¹`
saturation field on an open shock-free space-time domain `Ω`, with values in an open saturation
domain `J` on which the fractional flow `f` is `C¹`. For constant porosity `φ > 0` and constant
total flux `q` (possibly zero), assume `φ S_t + (q f(S))_x = 0`, the saturation equation supplied
by `Engineering.Resource.ImmiscibleDisplacement.immiscible_displacement_and_fractional_flow`.
Let `x` be a `C¹` curve on an open connected time interval `T`, remaining in `Ω` and satisfying
`x'(t) = q f'(S(t, x(t))) / φ`.

Then `S(t, x(t))` has derivative zero and equals its value at any reference time `t₀ ∈ T`.
The curve is the straight line
`x(t) = x(t₀) + (t - t₀) * q * f'(S(t₀, x(t₀))) / φ`, the frontal advance equation.
Connectedness of the time interval is explicit so that constancy holds along the whole curve.
Shocks, entropy solutions and the Welge construction are outside this statement.

Source: PERM Inc., *Fundamentals of Fluid Flow in Porous Media*, Chapter 4,
“Buckley-Leverett Theory”, fractional flow, model assumptions and the frontal advance equation.
<https://perminc.com/resources/fundamentals-of-fluid-flow-in-porous-media/chapter-4-immiscible-displacement/buckley-leverett-theory/> -/
public theorem buckley_leverett_characteristics_before_shocks
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {J T : Set ℝ} (hJ : IsOpen J)
    (hT : IsOpen T) (hTconnected : IsPreconnected T) {t₀ φ q : ℝ}
    (ht₀ : t₀ ∈ T) (hφ : 0 < φ) (S : ℝ → ℝ → ℝ) (f x : ℝ → ℝ)
    (hS : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => S p.1 p.2) Ω)
    (hSrange : ∀ p ∈ Ω, S p.1 p.2 ∈ J) (hf : ContDiffOn ℝ 1 f J)
    (hPDE : ∀ p ∈ Ω,
      φ * deriv (fun τ => S τ p.2) p.1 + deriv (fun y => q * f (S p.1 y)) p.2 = 0)
    (hx : ContDiffOn ℝ 1 x T) (hcurve : ∀ t ∈ T, (t, x t) ∈ Ω)
    (hcharacteristic : ∀ t ∈ T, deriv x t = q * deriv f (S t (x t)) / φ) :
    ∀ t ∈ T, HasDerivAt (fun τ => S τ (x τ)) 0 t ∧
      S t (x t) = S t₀ (x t₀) ∧
      x t = x t₀ + (t - t₀) * q * deriv f (S t₀ (x t₀)) / φ := by
  have hTconv : Convex ℝ T := hTconnected.convex
  have hS_diff : ∀ p ∈ Ω, DifferentiableAt ℝ (fun q : ℝ × ℝ => S q.1 q.2) p := fun p hp =>
    (hS.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero
  have hf_diff : ∀ s ∈ J, DifferentiableAt ℝ f s := fun s hs =>
    (hf.contDiffAt (hJ.mem_nhds hs)).differentiableAt one_ne_zero
  have hx_diff : ∀ t ∈ T, DifferentiableAt ℝ x t := fun t ht =>
    (hx.contDiffAt (hT.mem_nhds ht)).differentiableAt one_ne_zero
  have hderiv_zero : ∀ t ∈ T, HasDerivAt (fun τ => S τ (x τ)) 0 t := by
    intro t ht
    have hp : (t, x t) ∈ Ω := hcurve t ht
    set L := fderiv ℝ (fun p : ℝ × ℝ => S p.1 p.2) (t, x t)
    have hL : HasFDerivAt (fun p : ℝ × ℝ => S p.1 p.2) L (t, x t) :=
      (hS_diff (t, x t) hp).hasFDerivAt
    have hSt : HasDerivAt (fun τ => S τ (x t)) (L (1, 0)) t := by
      have h1 := (HasFDerivAt.comp t hL
        ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (x t) t))).hasDerivAt
      simpa [Function.comp_def] using h1
    have hSy : HasDerivAt (fun y => S t y) (L (0, 1)) (x t) := by
      have h1 : HasDerivAt (fun y => S t y) _ (x t) :=
        (hL.comp (x t) ((hasFDerivAt_const t (x t)).prodMk (hasFDerivAt_id (x t)))).hasDerivAt
      simpa using h1
    have hfS : HasDerivAt (fun y => q * f (S t y))
        (q * (deriv f (S t (x t)) * L (0, 1))) (x t) := by
      have hf_at : HasDerivAt f (deriv f (S t (x t))) (S t (x t)) :=
        (hf_diff (S t (x t)) (hSrange (t, x t) hp)).hasDerivAt
      exact (hf_at.comp (x t) hSy).const_mul q
    have hpde := hPDE (t, x t) hp
    rw [hSt.deriv, hfS.deriv] at hpde
    have hcomp : HasDerivAt (fun τ => S τ (x τ)) (L (1, deriv x t)) t := by
      have h1 := (HasFDerivAt.comp t hL
        ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hx_diff t ht).hasDerivAt.hasFDerivAt)).hasDerivAt
      simpa [Function.comp_def] using h1
    have hlin : L (1, deriv x t) = L (1, 0) + deriv x t * L (0, 1) := by
      have hvec : ((1 : ℝ), deriv x t) = (1, 0) + deriv x t • ((0 : ℝ), 1) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, smul_eq_mul]
    have hval0 : L (1, deriv x t) = 0 := by
      have hchar := hcharacteristic t ht
      have hmul : φ * L (1, deriv x t) = 0 := by
        rw [hlin, hchar]
        field_simp [hφ.ne']
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hφ.ne'
    rwa [hval0] at hcomp
  have hS_const : ∀ t ∈ T, S t (x t) = S t₀ (x t₀) := by
    intro t ht
    apply hTconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun τ => S τ (x τ))
    · exact fun τ hτ => (hderiv_zero τ hτ).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [(hderiv_zero τ hτ).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hT.uniqueDiffWithinAt hτ)]
      ext
      simp
    · exact ht
    · exact ht₀
  have hx_line : ∀ t ∈ T, x t = x t₀ + (t - t₀) * q * deriv f (S t₀ (x t₀)) / φ := by
    intro t ht
    set v₀ : ℝ := q * deriv f (S t₀ (x t₀)) / φ
    let g : ℝ → ℝ := fun τ => x τ - (τ - t₀) * v₀
    have hg_deriv : ∀ τ ∈ T, HasDerivAt g 0 τ := by
      intro τ hτ
      have h1 : HasDerivAt x v₀ τ := by
        have hdx : deriv x τ = v₀ := by
          rw [hcharacteristic τ hτ, hS_const τ hτ]
        simpa [hdx] using (hx_diff τ hτ).hasDerivAt
      have h2 : HasDerivAt (fun s => (s - t₀) * v₀) v₀ τ := by
        simpa using ((hasDerivAt_id τ).sub_const t₀).mul_const v₀
      convert h1.sub h2 using 1
      ring
    have hg_const : g t = g t₀ := by
      apply hTconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      · exact fun τ hτ => (hg_deriv τ hτ).differentiableAt.differentiableWithinAt
      · intro τ hτ
        rw [(hg_deriv τ hτ).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hT.uniqueDiffWithinAt hτ)]
        ext
        simp
      · exact ht
      · exact ht₀
    simp only [g, sub_self, zero_mul, sub_zero] at hg_const
    have hmul : (t - t₀) * v₀ = (t - t₀) * q * deriv f (S t₀ (x t₀)) / φ := by
      simp only [v₀]
      ring
    linarith
  intro t ht
  exact ⟨hderiv_zero t ht, hS_const t ht, hx_line t ht⟩

end WantedExt.Physics
