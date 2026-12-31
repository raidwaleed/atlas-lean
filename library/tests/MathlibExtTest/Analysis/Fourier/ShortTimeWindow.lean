/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.ShortTimeWindow

/-! # Tests for the short-time Fourier transform -/

open MeasureTheory TimeFrequency
open scoped ComplexConjugate InnerProductSpace

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "𝓥" => (volume : Measure E)
local notation "L²" => Lp ℂ 2 𝓥

-- The negative Fourier phase is evaluated at t, not at t - x. The shift is in the first slot.
example (f g : L²) (x ω : E) :
    (∫ t, f t * conj (g (t - x)) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ⟪t, ω⟫_ℝ)) =
      ⟪shiftLp x ω g, f⟫_ℂ := stft_eq_inner f g x ω

-- The two slots have opposite complex scalar conventions.
example (f g : L²) (x ω : E) :
    stft (Complex.I • f) g x ω = -stft f (Complex.I • g) x ω := by
  rw [stft_smul_left, stft_smul_right, Complex.conj_I, neg_mul, neg_neg]

example (f g : L²) (x ω : E) : stft f (shiftLp 0 0 g) x ω = stft f g x ω := by
  simp [stft_shift_window]

-- The inner product at zero need not be real, so conjugation is essential.
example (f g : L²) : stft g f 0 0 = conj (stft f g 0 0) := by
  rw [stft_zero_zero, stft_zero_zero, inner_conj_symm]

example (f g : L²) (x ω : E) : spectrogram f g x ω = spectrogram g f (-x) (-ω) := by
  unfold spectrogram
  rw [← Complex.norm_conj (stft f g x ω), stft_swap, norm_mul, norm_phase, one_mul]

example (f : L²) (x ω : E) : spectrogram 0 f x ω = 0 ∧ spectrogram f 0 x ω = 0 := by
  simp [spectrogram]

-- Shifting both inputs by the same pair preserves their zero-frequency pairing at the origin.
example (f g : L²) (u η : E) :
    stft (shiftLp u η f) (shiftLp u η g) 0 0 = stft f g 0 0 := by
  rw [stft_zero_zero, stft_zero_zero, LinearIsometryEquiv.inner_map_map]

example (f g : L²) (u η : E) :
    stft (shiftLp u η f) g u η = ⟪g, f⟫_ℂ := by
  simp [stft_shift_signal]

-- A pure translation of the signal has a negative phase at a nonzero frequency.
example (f g : L²) (u x ω : E) :
    stft (shiftLp u 0 f) g x ω =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ⟪u, ω⟫_ℝ) * stft f g (x - u) ω := by
  rw [stft_shift_signal, sub_zero, phase_eq_exp, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, real_inner_comm u ω]
  push_cast
  ring_nf

-- The two windows occur in reversed order relative to the two signals in the pairing.
example (f g h : L²) :
    (∫ z : E × E, stft f h z.1 z.2 * conj (stft f g z.1 z.2)) =
      ⟪f, f⟫_ℂ * conj ⟪g, h⟫_ℂ := by
  rw [inner_conj_symm]
  exact stft_orthogonality f f h g

example (f φ : L²) (hφ : ‖φ‖ = 1) :
    (∫ z : E × E, spectrogram f φ z.1 z.2) = ‖f‖ ^ 2 := by
  rw [Measure.volume_eq_prod, integral_spectrogram, hφ, one_pow, mul_one]

-- The pointwise bound at a product-space coordinate includes finiteness of the convolution.
example (f g φ : L²) (hφ : ‖φ‖ = 1) (z : E × E) :
    let F := fun w : E × E ↦ ‖stft f φ w.1 w.2‖ * ‖stft φ g (z - w).1 (z - w).2‖
    Integrable F volume ∧ ‖stft f g z.1 z.2‖ ≤ ∫ w, F w :=
  stft_change_window f g φ hφ z.1 z.2
