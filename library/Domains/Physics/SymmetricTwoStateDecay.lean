/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Oscillation probability in a symmetric two-state decay model -/

open Matrix Complex

namespace WantedExt.Physics

/-- Uniqueness of solutions to the scalar linear ODE `f' = a * f` on `ℝ → ℂ`. -/
private lemma eq_exp_mul_of_hasDerivAt {a : ℂ} {f : ℝ → ℂ}
    (hf : ∀ t : ℝ, HasDerivAt f (a * f t) t) (t : ℝ) :
    f t = Complex.exp (a * (t : ℂ)) * f 0 := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-a * (s : ℂ)) * f s
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -a * (x : ℂ)) (-a) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (-a)
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-a * (x : ℂ)))
        (Complex.exp (-a * (s : ℂ)) * (-a)) s := h1.cexp
    have h3 := h2.mul (hf s)
    convert h3 using 1
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have h0 : g 0 = f 0 := by simp [g]
  rw [h0] at hconst
  calc f t = Complex.exp (a * (t : ℂ)) * (Complex.exp (-a * (t : ℂ)) * f t) := by
        rw [← mul_assoc, ← Complex.exp_add]
        simp
    _ = Complex.exp (a * (t : ℂ)) * f 0 := by rw [← hconst]

/-- Squared norm of `(exp (a₁ + i b₁) + s * exp (a₂ + i b₂)) / 2` when `s ^ 2 = 1`. -/
private lemma norm_exp_comb_div_two_sq {a₁ b₁ a₂ b₂ s : ℝ} (hs : s ^ 2 = 1) :
    ‖(Complex.exp ((a₁ : ℂ) + I * (b₁ : ℂ)) +
      (s : ℂ) * Complex.exp ((a₂ : ℂ) + I * (b₂ : ℂ))) / 2‖ ^ 2 =
      1 / 4 * (Real.exp (2 * a₁) + Real.exp (2 * a₂) +
        2 * s * Real.exp (a₁ + a₂) * Real.cos (b₂ - b₁)) := by
  set z₁ : ℂ := Complex.exp ((a₁ : ℂ) + I * (b₁ : ℂ))
  set z₂ : ℂ := Complex.exp ((a₂ : ℂ) + I * (b₂ : ℂ))
  have hz₁_re : z₁.re = Real.exp a₁ * Real.cos b₁ := by
    simp [z₁, Complex.exp_re]
  have hz₁_im : z₁.im = Real.exp a₁ * Real.sin b₁ := by
    simp [z₁, Complex.exp_im]
  have hz₂_re : z₂.re = Real.exp a₂ * Real.cos b₂ := by
    simp [z₂, Complex.exp_re]
  have hz₂_im : z₂.im = Real.exp a₂ * Real.sin b₂ := by
    simp [z₂, Complex.exp_im]
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((z₁ + (s : ℂ) * z₂) / 2).re = (z₁.re + s * z₂.re) / 2 := by simp
  have him : ((z₁ + (s : ℂ) * z₂) / 2).im = (z₁.im + s * z₂.im) / 2 := by simp
  rw [hre, him, hz₁_re, hz₁_im, hz₂_re, hz₂_im]
  have h1 : Real.cos b₁ ^ 2 + Real.sin b₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq b₁
  have h2 : Real.cos b₂ ^ 2 + Real.sin b₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq b₂
  have hsub : Real.cos (b₂ - b₁) = Real.cos b₂ * Real.cos b₁ + Real.sin b₂ * Real.sin b₁ :=
    Real.cos_sub b₂ b₁
  have he1 : Real.exp (2 * a₁) = Real.exp a₁ ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have he2 : Real.exp (2 * a₂) = Real.exp a₂ ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have he12 : Real.exp (a₁ + a₂) = Real.exp a₁ * Real.exp a₂ := Real.exp_add a₁ a₂
  rw [he1, he2, he12, hsub]
  linear_combination
    (1 / 4 * Real.exp a₁ ^ 2) * h1 +
    (1 / 4 * s ^ 2 * Real.exp a₂ ^ 2) * h2 +
    (1 / 4 * Real.exp a₂ ^ 2) * hs

/-- Let `hbar > 0` (Planck's constant over `2 * π`) and `M, Δ : ℂ`, and let
`H = !![M, Δ; Δ, M]` be the non-Hermitian effective Hamiltonian with equal diagonal entries and
equal off-diagonal entries. Its eigenvalues `M + Δ` and `M - Δ` are written
`Ep - (i / 2) * hbar * Gp` and `Em - (i / 2) * hbar * Gm`, with `Ep, Em, Gp, Gm` real (the
page's `E₊, E₋, Γ₊, Γ₋`). Let `c : ℝ → Fin 2 → ℂ` be the solution of
`i * hbar * c' t = H *ᵥ c t` with `c 0 = e₁`, that is `![1, 0]`. Then for every `t : ℝ`,
the squared amplitudes `‖c t 0‖ ^ 2 = (1 / 4) * (exp (-Gp * t) + exp (-Gm * t) +
2 * exp (-(Gp + Gm) * t / 2) * cos ((Ep - Em) * t / hbar))`, and `‖c t 1‖ ^ 2` is the same
expression with the sign of the interference term reversed.

The statement is an identity between squared amplitudes, for all real `t` and all real
`Gp, Gm`; it needs no sign condition. Reading these as probabilities needs `Gp, Gm ≥ 0` and
`t ≥ 0`, and even then the two weights sum to the survival weight, not necessarily to one.
In the neutral-kaon reading the base states
carry opposite strangeness and `Gp, Gm ≥ 0` are the decay rates of the eigenstates
`(e₁ ± e₂) / √2`; the equal diagonal and symmetric off-diagonal entries are assumptions of this
model, which ignores the small violation of the combined charge-conjugation and parity symmetry.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III,
New Millennium Edition, Section 11-5. -/
public theorem symmetricTwoState_decay_amplitudes {hbar : ℝ} (hh : 0 < hbar) {M Δ : ℂ}
    {Ep Em Gp Gm : ℝ} (hPlus : M + Δ = ↑Ep - I / 2 * ↑hbar * ↑Gp)
    (hMinus : M - Δ = ↑Em - I / 2 * ↑hbar * ↑Gm) (c : ℝ → Fin 2 → ℂ)
    (hc : ∀ t : ℝ, HasDerivAt c (-(I / ↑hbar) • (!![M, Δ; Δ, M] *ᵥ c t)) t) (h0 : c 0 = ![1, 0]) :
    ∀ t : ℝ,
      ‖c t 0‖ ^ 2 = 1 / 4 * (Real.exp (-Gp * t) + Real.exp (-Gm * t) +
        2 * Real.exp (-(Gp + Gm) * t / 2) * Real.cos ((Ep - Em) * t / hbar)) ∧
      ‖c t 1‖ ^ 2 = 1 / 4 * (Real.exp (-Gp * t) + Real.exp (-Gm * t) -
        2 * Real.exp (-(Gp + Gm) * t / 2) * Real.cos ((Ep - Em) * t / hbar)) := by
  have hhc : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  set lamP : ℂ := -(I / ↑hbar) * (M + Δ)
  set lamM : ℂ := -(I / ↑hbar) * (M - Δ)
  have hc0 : ∀ t : ℝ, HasDerivAt (fun s ↦ c s 0) (-(I / ↑hbar) * (M * c t 0 + Δ * c t 1)) t := by
    intro t
    have h := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t (hc t)
    simpa [Function.comp_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hc1 : ∀ t : ℝ, HasDerivAt (fun s ↦ c s 1) (-(I / ↑hbar) * (Δ * c t 0 + M * c t 1)) t := by
    intro t
    have h := (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t (hc t)
    simpa [Function.comp_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hsum_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ c s 0 + c s 1) (lamP * (c t 0 + c t 1)) t := by
    intro t
    convert (hc0 t).add (hc1 t) using 1
    simp only [lamP]; ring
  have hdiff_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ c s 0 - c s 1) (lamM * (c t 0 - c t 1)) t := by
    intro t
    convert (hc0 t).sub (hc1 t) using 1
    simp only [lamM]; ring
  have hsum_eq : ∀ t : ℝ, c t 0 + c t 1 = Complex.exp (lamP * (t : ℂ)) := fun t ↦ by
    have h := eq_exp_mul_of_hasDerivAt hsum_deriv t
    have h0' : c 0 0 + c 0 1 = 1 := by simp [h0]
    simpa [h0'] using h
  have hdiff_eq : ∀ t : ℝ, c t 0 - c t 1 = Complex.exp (lamM * (t : ℂ)) := fun t ↦ by
    have h := eq_exp_mul_of_hasDerivAt hdiff_deriv t
    have h0' : c 0 0 - c 0 1 = 1 := by simp [h0]
    simpa [h0'] using h
  have hlamP : ∀ t : ℝ, lamP * (t : ℂ) = ↑(-Gp * t / 2) + I * ↑(-Ep * t / hbar) := fun t ↦ by
    simp only [lamP, hPlus]
    push_cast
    field_simp [hhc]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hlamM : ∀ t : ℝ, lamM * (t : ℂ) = ↑(-Gm * t / 2) + I * ↑(-Em * t / hbar) := fun t ↦ by
    simp only [lamM, hMinus]
    push_cast
    field_simp [hhc]
    ring_nf
    rw [Complex.I_sq]
    ring
  intro t
  have hct0 : c t 0 =
      (Complex.exp (↑(-Gp * t / 2) + I * ↑(-Ep * t / hbar)) +
        (1 : ℝ) * Complex.exp (↑(-Gm * t / 2) + I * ↑(-Em * t / hbar))) / 2 := by
    rw [← hlamP t, ← hlamM t, ← hsum_eq t, ← hdiff_eq t]
    push_cast
    ring
  have hct1 : c t 1 =
      (Complex.exp (↑(-Gp * t / 2) + I * ↑(-Ep * t / hbar)) +
        ((-1 : ℝ) : ℂ) * Complex.exp (↑(-Gm * t / 2) + I * ↑(-Em * t / hbar))) / 2 := by
    rw [← hlamP t, ← hlamM t, ← hsum_eq t, ← hdiff_eq t]
    push_cast
    ring
  have ha1 : 2 * (-Gp * t / 2) = -Gp * t := by ring
  have ha2 : 2 * (-Gm * t / 2) = -Gm * t := by ring
  have ha12 : -Gp * t / 2 + -Gm * t / 2 = -(Gp + Gm) * t / 2 := by ring
  have hb : -Em * t / hbar - -Ep * t / hbar = (Ep - Em) * t / hbar := by ring
  constructor
  · rw [hct0, norm_exp_comb_div_two_sq (s := 1) (by ring), ha1, ha2, ha12, hb]
    ring
  · rw [hct1, norm_exp_comb_div_two_sq (s := -1) (by ring), ha1, ha2, ha12, hb]
    ring

end WantedExt.Physics
