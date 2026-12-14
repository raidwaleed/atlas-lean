/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Domains.Biology.Biophysics.GouyChapman
public import Domains.Biology.Biophysics.GouyChapmanRescaling
public import MathlibExt.Analysis.SpecialFunctions.GouyChapmanBridge

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Gouy–Chapman solution of the planar Poisson–Boltzmann equation

Near a planar charged surface in a $1{:}1$ electrolyte, the reduced potential $\Phi(X)$ solves the
nonlinear planar Poisson–Boltzmann equation $\Phi''(X) = \sinh \Phi(X)$ on $[0, \infty)$ with
$\Phi(X) \to 0$ as $X \to \infty$.

This module proves the four main theorems of Gouy–Chapman electrical double-layer theory:

1. `existsUnique_potential`: existence and uniqueness on $[0, \infty)$ for any prescribed surface
   potential $\Phi_0 \in \mathbb{R}$, given by
   $\Phi(X) = 2 \ln\bigl((1 + g e^{-X}) / (1 - g e^{-X})\bigr)$ with $g = \tanh(\Phi_0 / 4)$.
2. `existsUnique_charge`: existence and uniqueness on $[0, \infty)$ for any prescribed reduced
   surface charge $h = -\Phi'(0) \in \mathbb{R}$, with $g = h / (2 + \sqrt{4 + h^2})$.
3. `g_eq_printed_of_pos`: for positive surface charge $\sigma > 0$,
   $h / (2 + \sqrt{4 + h^2}) = -a + \sqrt{1 + a^2} \in (0, 1)$ where $a = x_0 / \lambda_D$.
4. `profile_eq_zero_of_uncharged`: for an uncharged surface ($\sigma = 0$), $h = 0$, $g = 0$, and
   $\Phi \equiv 0$.

## References

* G. Gouy, *Sur la constitution de la charge électrique à la surface d'un électrolyte*,
  Journal de Physique Théorique et Appliquée 9 (1910), 457–468.
* D. L. Chapman, *A contribution to the theory of electrocapillarity*,
  Philosophical Magazine 25 (1913), 475–481.
* A. Tokmakoff, *Concepts in Biophysical Chemistry* (University of Chicago), Section 6.7.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.GouyChapmanWanted

open Filter Topology Set

/-- The **Gouy–Chapman profile** `Φ(X) = 2 ln((1 + g e^{-X}) / (1 - g e^{-X}))`. -/
noncomputable def gcProfile (g X : ℝ) : ℝ :=
  2 * Real.log ((1 + g * Real.exp (-X)) / (1 - g * Real.exp (-X)))

/-- `Φ` solves the reduced planar Poisson–Boltzmann equation `Φ_XX = sinh Φ` on `[0, ∞)` with
derivative `Φ'` (both derivatives taken within `[0, ∞)`) and decays: `Φ(X) → 0` as `X → ∞`. -/
def IsDecayingPBSolution (Φ Φ' : ℝ → ℝ) : Prop :=
  (∀ X, 0 ≤ X → HasDerivWithinAt Φ (Φ' X) (Ici 0) X ∧
      HasDerivWithinAt Φ' (Real.sinh (Φ X)) (Ici 0) X) ∧
    Tendsto Φ atTop (𝓝 0)

section Helpers

/-- First derivative of the Gouy–Chapman profile: `Φ'(X) = -4 u / (1 - u²)` with `u = g e^{-X}`. -/
private noncomputable def gcProfileDeriv (g X : ℝ) : ℝ :=
  -4 * (g * Real.exp (-X)) / (1 - (g * Real.exp (-X)) ^ 2)

private lemma abs_mul_exp_neg_lt_one {g X : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hX : 0 ≤ X) :
    |g * Real.exp (-X)| < 1 := by
  have habs_g : |g| < 1 := abs_lt.mpr hg
  have hexp_le : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-X) := Real.exp_pos _
  rw [abs_mul, abs_of_pos hexp_pos]
  nlinarith

private lemma gcProfile_isDecayingPBSolution {g : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) :
    IsDecayingPBSolution (gcProfile g) (gcProfileDeriv g) := by
  constructor
  · intro X hX
    set u : ℝ → ℝ := fun t => g * Real.exp (-t)
    have hu_abs : |u X| < 1 := abs_mul_exp_neg_lt_one hg hX
    have h1pu : 0 < 1 + u X := by linarith [(abs_lt.mp hu_abs).1]
    have h1mu : 0 < 1 - u X := by linarith [(abs_lt.mp hu_abs).2]
    have h1mu2 : 0 < 1 - (u X) ^ 2 := by nlinarith [(abs_lt.mp hu_abs).1, (abs_lt.mp hu_abs).2]
    have hu_deriv : HasDerivAt u (-u X) X := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-X)) X := by
        simpa using (hasDerivAt_id X).neg.exp
      simpa [u] using h1.const_mul g
    constructor
    · -- First derivative: `gcProfile g` has derivative `gcProfileDeriv g X`.
      have hnum : HasDerivAt (fun t => 1 + u t) (-u X) X := hu_deriv.const_add 1
      have hden : HasDerivAt (fun t => 1 - u t) (u X) X := by
        simpa using (hasDerivAt_const X (1 : ℝ)).fun_sub hu_deriv
      have hquot : HasDerivAt (fun t => (1 + u t) / (1 - u t))
          ((-u X * (1 - u X) - (1 + u X) * u X) / (1 - u X) ^ 2) X :=
        hnum.div hden h1mu.ne'
      have hlog : HasDerivAt (fun t => Real.log ((1 + u t) / (1 - u t)))
          (((-u X * (1 - u X) - (1 + u X) * u X) / (1 - u X) ^ 2) /
            ((1 + u X) / (1 - u X))) X :=
        hquot.log (div_pos h1pu h1mu).ne'
      have h2log := hlog.const_mul (2 : ℝ)
      have hval : 2 * (((-u X * (1 - u X) - (1 + u X) * u X) / (1 - u X) ^ 2) /
          ((1 + u X) / (1 - u X))) = gcProfileDeriv g X := by
        simp only [gcProfileDeriv, u]
        field_simp [h1pu.ne', h1mu.ne', h1mu2.ne']
        ring
      rw [hval] at h2log
      exact h2log.hasDerivWithinAt
    · -- Second derivative: `gcProfileDeriv g` has derivative `Real.sinh (gcProfile g X)`.
      have hnum : HasDerivAt (fun t => -4 * u t) (4 * u X) X := by
        have h1 := hu_deriv.const_mul (-4 : ℝ)
        simpa [mul_neg, neg_mul] using h1
      have hden : HasDerivAt (fun t => 1 - (u t) ^ 2) (2 * (u X) ^ 2) X := by
        have hsq : HasDerivAt (fun t => (u t) ^ 2) (2 * u X * (-u X)) X := by
          simpa [pow_two, two_mul, add_mul, mul_add] using hu_deriv.fun_mul hu_deriv
        have hsub := (hasDerivAt_const X (1 : ℝ)).fun_sub hsq
        convert hsub using 1
        ring
      have hquot : HasDerivAt (gcProfileDeriv g)
          ((4 * u X * (1 - (u X) ^ 2) - (-4 * u X) * (2 * (u X) ^ 2)) /
            (1 - (u X) ^ 2) ^ 2) X :=
        hnum.div hden h1mu2.ne'
      have hsinh : Real.sinh (gcProfile g X) =
          (4 * u X * (1 - (u X) ^ 2) - (-4 * u X) * (2 * (u X) ^ 2)) /
            (1 - (u X) ^ 2) ^ 2 := by
        have hexp1 : Real.exp (gcProfile g X) = ((1 + u X) / (1 - u X)) ^ 2 := by
          simp only [gcProfile, u]
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
            Real.exp_log (div_pos h1pu h1mu)]
        have hexp2 : Real.exp (-gcProfile g X) = ((1 - u X) / (1 + u X)) ^ 2 := by
          rw [Real.exp_neg, hexp1, ← inv_pow, inv_div]
        rw [Real.sinh_eq, hexp1, hexp2]
        field_simp [h1pu.ne', h1mu.ne', h1mu2.ne']
        ring
      rw [← hsinh] at hquot
      exact hquot.hasDerivWithinAt
  · -- Decay: `gcProfile g X → 0` as `X → ∞`.
    have hexp : Tendsto (fun X : ℝ => Real.exp (-X)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hu : Tendsto (fun X : ℝ => g * Real.exp (-X)) atTop (𝓝 0) := by
      simpa using hexp.const_mul g
    have hnum : Tendsto (fun X : ℝ => 1 + g * Real.exp (-X)) atTop (𝓝 1) := by
      simpa using hu.const_add (1 : ℝ)
    have hden : Tendsto (fun X : ℝ => 1 - g * Real.exp (-X)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu
    have hquot : Tendsto (fun X : ℝ => (1 + g * Real.exp (-X)) / (1 - g * Real.exp (-X)))
        atTop (𝓝 1) := by
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    have hlog : Tendsto (fun X : ℝ => Real.log ((1 + g * Real.exp (-X)) /
        (1 - g * Real.exp (-X)))) atTop (𝓝 0) := by
      have hc : Tendsto (Real.log ∘ fun X : ℝ =>
          (1 + g * Real.exp (-X)) / (1 - g * Real.exp (-X))) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
      rw [Real.log_one] at hc
      exact hc
    have hmul := hlog.const_mul (2 : ℝ)
    rw [mul_zero] at hmul
    exact hmul

/-- Core uniqueness lemma via the Lyapunov energy $E(X) = \frac{1}{2}(\Phi_1(X) - \Phi_2(X))^2$:
since $E''(X) \ge 0$ and $E(X) \to 0$, $E'$ is nondecreasing and nonpositive on $[0, \infty)$,
so $E$ is nonincreasing on $[0, \infty)$. -/
private lemma lyapunov_properties {Φ₁ Φ₁' Φ₂ Φ₂' : ℝ → ℝ}
    (h1 : IsDecayingPBSolution Φ₁ Φ₁') (h2 : IsDecayingPBSolution Φ₂ Φ₂') :
    let E : ℝ → ℝ := fun X => 1 / 2 * (Φ₁ X - Φ₂ X) ^ 2
    let E' : ℝ → ℝ := fun X => (Φ₁ X - Φ₂ X) * (Φ₁' X - Φ₂' X)
    MonotoneOn E' (Ici 0) ∧
    (∀ X, 0 ≤ X → E' X ≤ 0) ∧
    AntitoneOn E (Ici 0) ∧
    Tendsto E atTop (𝓝 0) ∧
    (∀ X, 0 ≤ X → HasDerivWithinAt E (E' X) (Ici 0) X) := by
  intro E E'
  have hE_deriv : ∀ X, 0 ≤ X → HasDerivWithinAt E (E' X) (Ici 0) X := by
    intro X hX
    have hD : HasDerivWithinAt (fun t => Φ₁ t - Φ₂ t) (Φ₁' X - Φ₂' X) (Ici 0) X :=
      (h1.1 X hX).1.fun_sub (h2.1 X hX).1
    have hsq := (hD.fun_mul hD).const_mul (1 / 2 : ℝ)
    convert hsq using 1
    · ext t; simp [E, pow_two]
    · simp only [E']; ring
  have hE'_deriv : ∀ X, 0 ≤ X →
      HasDerivWithinAt E' ((Φ₁' X - Φ₂' X) ^ 2 +
        (Φ₁ X - Φ₂ X) * (Real.sinh (Φ₁ X) - Real.sinh (Φ₂ X))) (Ici 0) X := by
    intro X hX
    have hD : HasDerivWithinAt (fun t => Φ₁ t - Φ₂ t) (Φ₁' X - Φ₂' X) (Ici 0) X :=
      (h1.1 X hX).1.fun_sub (h2.1 X hX).1
    have hD' : HasDerivWithinAt (fun t => Φ₁' t - Φ₂' t)
        (Real.sinh (Φ₁ X) - Real.sinh (Φ₂ X)) (Ici 0) X :=
      (h1.1 X hX).2.fun_sub (h2.1 X hX).2
    have hmul := hD.fun_mul hD'
    convert hmul using 1
    ring
  have hE'_mono : MonotoneOn E' (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun X hX => (hE'_deriv X hX).continuousWithinAt)
      (fun X hX => (hE'_deriv X (interior_subset hX)).differentiableWithinAt.mono interior_subset)
      ?_
    intro X hX
    have hX0 : 0 ≤ X := interior_subset hX
    have hopen : IsOpen (interior (Ici (0 : ℝ))) := isOpen_interior
    have hd : HasDerivAt E' ((Φ₁' X - Φ₂' X) ^ 2 +
        (Φ₁ X - Φ₂ X) * (Real.sinh (Φ₁ X) - Real.sinh (Φ₂ X))) X :=
      (hE'_deriv X hX0).hasDerivAt (mem_nhds_iff.mpr ⟨interior (Ici 0), interior_subset, hopen, hX⟩)
    rw [hd.deriv]
    have hsinh_mono : 0 ≤ (Φ₁ X - Φ₂ X) * (Real.sinh (Φ₁ X) - Real.sinh (Φ₂ X)) := by
      rcases le_total (Φ₁ X) (Φ₂ X) with hle | hle
      · have hs : Real.sinh (Φ₁ X) ≤ Real.sinh (Φ₂ X) := Real.sinh_strictMono.monotone hle
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hs)
      · have hs : Real.sinh (Φ₂ X) ≤ Real.sinh (Φ₁ X) := Real.sinh_strictMono.monotone hle
        exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hs)
    nlinarith [sq_nonneg (Φ₁' X - Φ₂' X)]
  have hE_tendsto : Tendsto E atTop (𝓝 0) := by
    have hD_lim : Tendsto (fun X => Φ₁ X - Φ₂ X) atTop (𝓝 0) := by
      simpa using h1.2.sub h2.2
    have hsq := (hD_lim.pow 2).const_mul (1 / 2 : ℝ)
    simpa [E] using hsq
  have hE'_nonpos : ∀ X, 0 ≤ X → E' X ≤ 0 := by
    intro X₀ hX₀
    by_contra hpos
    push Not at hpos
    -- For all `X ≥ X₀`, `E(X) ≥ E(X₀) + E'(X₀) * (X - X₀)`, contradicting `E(X) → 0`.
    have hlin : ∀ X, X₀ ≤ X → E X₀ + E' X₀ * (X - X₀) ≤ E X := by
      intro X hX
      rcases eq_or_lt_of_le hX with rfl | hlt
      · simp
      · have hcont : ContinuousOn E (Icc X₀ X) := fun t ht =>
          (hE_deriv t (le_trans hX₀ ht.1)).continuousWithinAt.mono
            (fun y hy => le_trans hX₀ hy.1)
        have hdiff : ∀ t ∈ Ioo X₀ X, HasDerivAt E (E' t) t := fun t ht =>
          (hE_deriv t (le_trans hX₀ ht.1.le)).hasDerivAt
            (Ici_mem_nhds (lt_of_le_of_lt hX₀ ht.1))
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope E E' hlt hcont hdiff
        have hc_ge : E' X₀ ≤ E' c := hE'_mono hX₀ (le_trans hX₀ hc.1.le) hc.1.le
        have hpos_dx : 0 < X - X₀ := sub_pos.mpr hlt
        rw [eq_div_iff hpos_dx.ne'] at hslope
        nlinarith
    have hE0_nonneg : 0 ≤ E X₀ := by dsimp [E]; positivity
    have hbig : ∀ᶠ X in atTop, 1 ≤ E X := by
      filter_upwards [eventually_ge_atTop (X₀ + 1 / E' X₀)] with X hX
      have hX_ge : X₀ ≤ X := by linarith [div_pos one_pos hpos]
      have h1' := hlin X hX_ge
      have h2' : 1 ≤ E' X₀ * (X - X₀) := by
        have : 1 / E' X₀ ≤ X - X₀ := by linarith
        calc (1 : ℝ) = E' X₀ * (1 / E' X₀) := by field_simp [hpos.ne']
          _ ≤ E' X₀ * (X - X₀) := mul_le_mul_of_nonneg_left this hpos.le
      linarith
    have h1_le_0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hE_tendsto hbig
    linarith
  have hE_anti : AntitoneOn E (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun X hX => (hE_deriv X hX).continuousWithinAt)
      (fun X hX => (hE_deriv X (interior_subset hX)).differentiableWithinAt.mono interior_subset)
      ?_
    intro X hX
    have hX0 : 0 ≤ X := interior_subset hX
    have hd : HasDerivAt E (E' X) X :=
      (hE_deriv X hX0).hasDerivAt (mem_nhds_iff.mpr ⟨interior (Ici 0), interior_subset,
        isOpen_interior, hX⟩)
    rw [hd.deriv]
    exact hE'_nonpos X hX0
  exact ⟨hE'_mono, hE'_nonpos, hE_anti, hE_tendsto, hE_deriv⟩

end Helpers

/-- **Prescribed surface potential** (Gouy 1910, Chapman 1913; Tokmakoff, Section 6.7): for every
real `Φ₀`, with `g = tanh(Φ₀ / 4)`, the profile `gcProfile g` (with its derivative) is a decaying
solution of `Φ_XX = sinh Φ` on `[0, ∞)` with `Φ(0) = Φ₀`, and every decaying solution `Φ` with
`Φ(0) = Φ₀` (and any derivative `Φ'`) equals `gcProfile g` on `[0, ∞)`.

Source: Tokmakoff, Section 6.7, after Gouy (1910) and Chapman (1913). -/
public theorem existsUnique_potential (Φ₀ : ℝ) :
    (∃ Φ' : ℝ → ℝ, IsDecayingPBSolution (gcProfile (Real.tanh (Φ₀ / 4))) Φ') ∧
      gcProfile (Real.tanh (Φ₀ / 4)) 0 = Φ₀ ∧
      ∀ Φ Φ' : ℝ → ℝ, IsDecayingPBSolution Φ Φ' → Φ 0 = Φ₀ →
        ∀ X, 0 ≤ X → Φ X = gcProfile (Real.tanh (Φ₀ / 4)) X := by
  have hbridge := MathlibExt.Biology.Biophysics.GouyChapmanWanted.potential_g_charge_bridge.1 Φ₀
  have hsol : IsDecayingPBSolution (gcProfile (Real.tanh (Φ₀ / 4)))
      (gcProfileDeriv (Real.tanh (Φ₀ / 4))) :=
    gcProfile_isDecayingPBSolution hbridge.1
  have hval0 : gcProfile (Real.tanh (Φ₀ / 4)) 0 = Φ₀ := by
    simpa [gcProfile] using hbridge.2
  refine ⟨⟨gcProfileDeriv (Real.tanh (Φ₀ / 4)), hsol⟩, hval0, ?_⟩
  intro Φ Φ' hΦ hΦ0 X hX
  obtain ⟨_, _, hE_anti, _, _⟩ := lyapunov_properties hΦ hsol
  have hE0 : 1 / 2 * (Φ 0 - gcProfile (Real.tanh (Φ₀ / 4)) 0) ^ 2 = 0 := by
    rw [hΦ0, hval0]
    ring
  have hEX_le : 1 / 2 * (Φ X - gcProfile (Real.tanh (Φ₀ / 4)) X) ^ 2 ≤ 0 := by
    rw [← hE0]
    exact hE_anti (le_refl 0) hX hX
  have hsq : (Φ X - gcProfile (Real.tanh (Φ₀ / 4)) X) ^ 2 = 0 := by
    nlinarith [sq_nonneg (Φ X - gcProfile (Real.tanh (Φ₀ / 4)) X)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Prescribed surface charge** (labelled extension of Tokmakoff, Section 6.7): for every real
`h`, with `g = h / (2 + √(4 + h²))`, the profile `gcProfile g` has a derivative `Φ'` making it a
decaying solution of `Φ_XX = sinh Φ` on `[0, ∞)` with `-Φ'(0) = h`, and every decaying solution
`Φ` with derivative `Φ'` and `-Φ'(0) = h` equals `gcProfile g` on `[0, ∞)`.

Source: Tokmakoff, Section 6.7, after Gouy (1910) and Chapman (1913). -/
public theorem existsUnique_charge (h : ℝ) :
    (∃ Φ' : ℝ → ℝ, IsDecayingPBSolution (gcProfile (h / (2 + Real.sqrt (4 + h ^ 2)))) Φ' ∧
        -Φ' 0 = h) ∧
      ∀ Φ Φ' : ℝ → ℝ, IsDecayingPBSolution Φ Φ' → -Φ' 0 = h →
        ∀ X, 0 ≤ X → Φ X = gcProfile (h / (2 + Real.sqrt (4 + h ^ 2))) X := by
  set g := h / (2 + Real.sqrt (4 + h ^ 2))
  have hbridge := MathlibExt.Biology.Biophysics.GouyChapmanWanted.potential_g_charge_bridge.2.2.1 h
  have hsol : IsDecayingPBSolution (gcProfile g) (gcProfileDeriv g) :=
    gcProfile_isDecayingPBSolution hbridge.1
  have hderiv0 : -gcProfileDeriv g 0 = h := by
    have h1 : -gcProfileDeriv g 0 = 4 * g / (1 - g ^ 2) := by
      simp only [gcProfileDeriv, neg_zero, Real.exp_zero, mul_one]
      ring
    rw [h1]
    exact hbridge.2
  refine ⟨⟨gcProfileDeriv g, hsol, hderiv0⟩, ?_⟩
  intro Φ Φ' hΦ hΦ'0 X hX
  obtain ⟨hE'_mono, hE'_nonpos, _, hE_tendsto, hE_deriv⟩ := lyapunov_properties hΦ hsol
  have hE'0 : (Φ 0 - gcProfile g 0) * (Φ' 0 - gcProfileDeriv g 0) = 0 := by
    have h' : Φ' 0 = gcProfileDeriv g 0 := by linarith
    rw [h', sub_self, mul_zero]
  have hE'_zero : ∀ t, 0 ≤ t → (Φ t - gcProfile g t) * (Φ' t - gcProfileDeriv g t) = 0 := by
    intro t ht
    exact le_antisymm (hE'_nonpos t ht) (hE'0 ▸ hE'_mono (le_refl 0) ht ht)
  have hE_const : ∀ t, 0 ≤ t →
      1 / 2 * (Φ t - gcProfile g t) ^ 2 = 1 / 2 * (Φ X - gcProfile g X) ^ 2 := by
    intro t ht
    refine (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (f := fun u => 1 / 2 * (Φ u - gcProfile g u) ^ 2)
      (fun u hu => (hE_deriv u hu).differentiableWithinAt) ?_ ht hX
    intro u hu
    rw [(hE_deriv u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 u hu)]
    dsimp only
    rw [hE'_zero u hu]
    ext
    simp
  have hEX_zero : 1 / 2 * (Φ X - gcProfile g X) ^ 2 = 0 := by
    have hconst_lim : Tendsto (fun _ : ℝ => 1 / 2 * (Φ X - gcProfile g X) ^ 2) atTop (𝓝 0) :=
      hE_tendsto.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact hE_const t ht)
    exact tendsto_nhds_unique tendsto_const_nhds hconst_lim
  have hsq : (Φ X - gcProfile g X) ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **The printed branch for positive charge** (Tokmakoff, Section 6.7): for `e, ε, k_B, T, C₀ > 0`
and `σ > 0`, with `h = 4π ℓ_B σ λ_D / e` and `a = x₀ / λ_D > 0`,
`h / (2 + √(4 + h²)) = -a + √(1 + a²)`, and this value lies in `(0, 1)`.

Source: Tokmakoff, Section 6.7. -/
public theorem g_eq_printed_of_pos (e ε kB T C₀ σ : ℝ) (he : 0 < e) (hε : 0 < ε)
    (hkB : 0 < kB) (hT : 0 < T) (hC : 0 < C₀) (hσ : 0 < σ) :
    reducedCharge e ε kB T C₀ σ / (2 + Real.sqrt (4 + reducedCharge e ε kB T C₀ σ ^ 2)) =
        -chargeRatio e ε kB T C₀ σ + Real.sqrt (1 + chargeRatio e ε kB T C₀ σ ^ 2) ∧
      -chargeRatio e ε kB T C₀ σ + Real.sqrt (1 + chargeRatio e ε kB T C₀ σ ^ 2) ∈ Ioo 0 1 := by
  set h := reducedCharge e ε kB T C₀ σ
  set a := chargeRatio e ε kB T C₀ σ
  have hha : h * a = 2 := reducedCharge_mul_chargeRatio e ε kB T C₀ σ he hε hkB hT hC hσ.ne'
  have hh : 0 < h := by
    rw [show h = σ / Real.sqrt (2 * (ε * kB * T) * C₀) from
      reducedCharge_eq_div_sqrt e ε kB T C₀ σ he hε hkB hT hC]
    positivity
  have ha : 0 < a := pos_of_mul_pos_right (hha.symm ▸ (by norm_num : (0 : ℝ) < 2)) hh.le
  have h_eq : h = 2 / a := (eq_div_iff ha.ne').2 hha
  set s := Real.sqrt (1 + a ^ 2)
  have hs_sq : s ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have ha_lt : a < s := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hs_lt : s < 1 + a := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  have hs_eq : Real.sqrt (4 + h ^ 2) = 2 * s / a := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [h_eq, div_pow, div_pow, mul_pow, hs_sq]
    field_simp [ha.ne']
    ring
  refine ⟨?_, ⟨by linarith, by linarith⟩⟩
  rw [hs_eq, h_eq]
  have hden : 0 < 2 + 2 * s / a := by positivity
  rw [div_eq_iff hden.ne']
  field_simp [ha.ne']
  nlinarith [hs_sq]

/-- **The uncharged surface** (Tokmakoff, Section 6.7): for any `e, ε, k_B, T, C₀` and `σ = 0`,
`h = 0`, hence `g = h / (2 + √(4 + h²)) = 0` and the profile `gcProfile 0` vanishes identically.

Source: Tokmakoff, Section 6.7. -/
public theorem profile_eq_zero_of_uncharged (e ε kB T C₀ : ℝ) :
    reducedCharge e ε kB T C₀ 0 = 0 ∧
      reducedCharge e ε kB T C₀ 0 / (2 + Real.sqrt (4 + reducedCharge e ε kB T C₀ 0 ^ 2)) = 0 ∧
      ∀ X, gcProfile 0 X = 0 := by
  have h0 : reducedCharge e ε kB T C₀ 0 = 0 := by simp [reducedCharge]
  refine ⟨h0, by rw [h0]; simp, fun X => by simp [gcProfile]⟩

end WantedExt.Biology.Biophysics.GouyChapmanWanted
