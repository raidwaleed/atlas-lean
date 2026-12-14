/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.SpectralInterpolationComplete
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for periodic Fourier aliasing and spectral differentiation

1. **Positive nonzero test**: for $N = 4, M = 2$ and the real-valued trigonometric polynomial
   $u(x) = e^{ix} + e^{-ix} + e^{5ix} + e^{-5ix} = 2\cos x + 2\cos 5x$, mode $5$ aliases onto
   mode $1$ ($\tilde{u}_1 = 2 \ne 1 = \hat{u}_1$), and `spectralInterpolationAliasingIdentity`
   gives the exact aliasing sum, orthogonal $L^2$ splitting, spectral derivative, zero Nyquist
   coefficient, grid-node agreement, and real-valuedness of `symmetricDeriv`.
2. **Genuine negative boundary test**: dropping only the evenness hypothesis $N = 2M$ at
   $M = 1, N = 3$ with $u(x) = e^{-ix}$ (which still satisfies $1 \le M$, `hsum`, and `hpoint`),
   the grid-node identity `symmetricDeriv 3 1 u (↑(gridNode 3 1)) = deriv` of
   `symmetricSampledFourierSum 3 1 u ∘ ↑` at `gridNode 3 1` fails ($0 \ne -\sin(2\pi/3)$).
-/

@[expose] public section

noncomputable section

namespace MathlibExtTest.Analysis.Fourier.SpectralInterpolationComplete

open MeasureTheory
open scoped BigOperators
open WantedExt.Analysis.SpectralInterpolationWanted

private lemma fourierCoeff_finset_sum (S : Finset ℤ) (k : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) => ∑ n ∈ S, (fourier n x : ℂ)) k =
      if k ∈ S then 1 else 0 := by
  induction S using Finset.induction with
  | empty =>
      simp [fourierCoeff]
  | @insert a s ha ih =>
      have hia : Integrable (fun t : AddCircle (2 * Real.pi) =>
          fourier (-k) t • (fourier a t : ℂ)) AddCircle.haarAddCircle :=
        (by fun_prop : Continuous _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have his : Integrable (fun t : AddCircle (2 * Real.pi) =>
          fourier (-k) t • ∑ n ∈ s, (fourier n t : ℂ)) AddCircle.haarAddCircle :=
        (by fun_prop : Continuous _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hstep : fourierCoeff (fun x : AddCircle (2 * Real.pi) =>
          (fourier a x : ℂ) + ∑ n ∈ s, (fourier n x : ℂ)) k =
          fourierCoeff (T := 2 * Real.pi) (fourier a) k +
            fourierCoeff (fun x : AddCircle (2 * Real.pi) => ∑ n ∈ s, (fourier n x : ℂ)) k := by
        simp only [fourierCoeff, smul_add]
        exact integral_add hia his
      simp_rw [Finset.sum_insert ha]
      rw [hstep, ih, fourierCoeff_fourier]
      by_cases hka : k = a
      · subst hka; simp [ha]
      · simp [hka]

/-- Positive nonzero test at $N = 4, M = 2$ with $u = e^{ix} + e^{-ix} + e^{5ix} + e^{-5ix}$,
exhibiting genuine nonzero aliasing ($\tilde{u}_1 = 2 \ne 1 = \hat{u}_1$) and verifying all
clauses of `spectralInterpolationAliasingIdentity`. -/
theorem spectralInterpolation_positive_aliasing :
    let S : Finset ℤ := {1, -1, 5, -5}
    let u : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨fun x => ∑ n ∈ S, (fourier n x : ℂ), by fun_prop⟩
    discreteCoeff 4 u 1 = 2 ∧
    fourierCoeff (symmetricDeriv 4 2 u) 1 = 2 * Complex.I ∧
    fourierCoeff (symmetricDeriv 4 2 u) (-2) = 0 ∧
    (∀ x : AddCircle (2 * Real.pi), (symmetricDeriv 4 2 u x).im = 0) := by
  intro S u
  have hfc : ∀ k : ℤ, fourierCoeff (⇑u) k = if k ∈ S then 1 else 0 :=
    fun k => fourierCoeff_finset_sum S k
  have hsum : Summable (fun k : ℤ => ‖fourierCoeff (⇑u) k‖) := by
    refine summable_of_ne_finset_zero (s := S) fun k hk => ?_
    simp [hfc k, hk]
  have hpoint : ∀ x : AddCircle (2 * Real.pi),
      HasSum (fun k : ℤ => fourierCoeff (⇑u) k • (fourier k) x) (u x) := by
    intro x
    have hfin : HasSum (fun k : ℤ => fourierCoeff (⇑u) k • (fourier k) x)
        (∑ k ∈ S, fourierCoeff (⇑u) k • (fourier k) x) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by simp [hfc k, hk]
    convert hfin using 1
    change (∑ n ∈ S, (fourier n x : ℂ)) = ∑ k ∈ S, fourierCoeff (⇑u) k • (fourier k) x
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [hfc k, hk]
  obtain ⟨halias, _, _, hsym1, hsym_nyq, _, hreal_out⟩ :=
    spectralInterpolationAliasingIdentity (N := 4) (M := 2) rfl (by omega) u hsum hpoint
  have hdisc1 : discreteCoeff 4 u 1 = 2 := by
    rw [halias 1 (by decide)]
    have h1 : fourierCoeff (⇑u) 1 = 1 := by simp [hfc, S]
    have htsum :
        (∑' m : { m : ℤ // m ≠ 0 }, fourierCoeff (⇑u) (1 + (m : ℤ) * ((4 : ℕ) : ℤ))) = 1 := by
      rw [tsum_eq_single (⟨1, by omega⟩ : { m : ℤ // m ≠ 0 })]
      · simp [hfc, S]
      · intro ⟨m, hm⟩ hne
        have hm1 : m ≠ 1 := fun h => hne (Subtype.ext h)
        have hnot : (1 + m * 4 : ℤ) ∉ S := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          omega
        simp [hfc, hnot]
    rw [h1, htsum]
    norm_num
  have hfc_sym1 : fourierCoeff (symmetricDeriv 4 2 u) 1 = 2 * Complex.I := by
    rw [hsym1 1 (by decide) (by omega), hdisc1]
    ring
  have hreal_u : ∀ x : AddCircle (2 * Real.pi), (u x).im = 0 := by
    intro x
    rw [← Complex.conj_eq_iff_im]
    change starRingEnd ℂ (∑ n ∈ S, (fourier n x : ℂ)) = ∑ n ∈ S, (fourier n x : ℂ)
    simp only [S, Finset.sum_insert (by decide : (1 : ℤ) ∉ ({-1, 5, -5} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({5, -5} : Finset ℤ)),
      Finset.sum_insert (by decide : (5 : ℤ) ∉ ({-5} : Finset ℤ)),
      Finset.sum_singleton, map_add, ← fourier_neg, neg_neg]
    ring
  exact ⟨hdisc1, hfc_sym1, hsym_nyq, hreal_out hreal_u⟩

/-- Genuine negative boundary test: dropping only the evenness hypothesis $N = 2M$ at
$M = 1, N = 3$ with $u = \mathrm{fourier}(-1)$ (which still satisfies $1 \le M$, `hsum`,
and `hpoint`), the grid-node agreement between `symmetricDeriv` and `deriv` of
`symmetricSampledFourierSum` fails at $j = 1 \in \mathbb{Z}/3\mathbb{Z}$. -/
theorem spectralInterpolation_odd_N_boundary_fails :
    let u : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨fun x => (fourier (-1) x : ℂ), by fun_prop⟩
    symmetricDeriv 3 1 u (↑(gridNode 3 (1 : ZMod 3)) : AddCircle (2 * Real.pi)) ≠
      deriv (fun y : ℝ => symmetricSampledFourierSum 3 1 u (↑y : AddCircle (2 * Real.pi)))
        (gridNode 3 (1 : ZMod 3)) := by
  intro u
  have hsym0 : symmetricDeriv 3 1 u (↑(gridNode 3 (1 : ZMod 3)) : AddCircle (2 * Real.pi)) = 0 := by
    simp [symmetricDeriv]
  have hdisc_neg1 : discreteCoeff 3 u (-1) = 1 := by
    simp only [discreteCoeff, MathlibExt.Analysis.Fourier.SpectralConventions.normalizedDft,
      ZMod.dft_apply, samples, u, ContinuousMap.coe_mk, smul_eq_mul]
    have hval : ∀ j : ZMod 3,
        ZMod.stdAddChar (-(j * ((-1 : ℤ) : ZMod 3))) *
          (fourier (-1) (↑(gridNode 3 j) : AddCircle (2 * Real.pi)) : ℂ) = 1 := by
      intro j
      rw [fourier_coe_apply]
      have hcast : ((j.val : ℤ) : ZMod 3) = j := by simp
      rw [← hcast]
      have harg : -(((j.val : ℤ) : ZMod 3) * ((-1 : ℤ) : ZMod 3)) = ((j.val : ℤ) : ZMod 3) := by
        ring
      rw [harg, ZMod.stdAddChar_coe, ← Complex.exp_add]
      have hzero : 2 * ↑Real.pi * Complex.I * ↑(j.val : ℤ) / ↑(3 : ℕ) +
          2 * ↑Real.pi * Complex.I * ↑(-1 : ℤ) * ↑(gridNode 3 j) / ↑(2 * Real.pi) = 0 := by
        simp only [gridNode]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast
        field_simp [hpi]
        ring
      rw [hcast, hzero, Complex.exp_zero]
    simp_rw [hval]
    simp
  have hfun : (fun y : ℝ => symmetricSampledFourierSum 3 1 u (↑y : AddCircle (2 * Real.pi))) =
      fun y : ℝ => discreteCoeff 3 u 0 +
        (1 / 2 : ℂ) * ((fourier (-1) (↑y : AddCircle (2 * Real.pi)) : ℂ) +
          (fourier 1 (↑y : AddCircle (2 * Real.pi)) : ℂ)) := by
    ext y
    simp [symmetricSampledFourierSum, hdisc_neg1]
  rw [hsym0, hfun]
  have h1 : HasDerivAt (fun y : ℝ => (fourier (-1) (↑y : AddCircle (2 * Real.pi)) : ℂ))
      ((-Complex.I) * (fourier (-1) (↑(gridNode 3 (1 : ZMod 3)) : AddCircle (2 * Real.pi)) : ℂ))
      (gridNode 3 (1 : ZMod 3)) := by
    have h := hasDerivAt_fourier (2 * Real.pi) (-1) (gridNode 3 (1 : ZMod 3))
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    convert h using 1
    push_cast
    field_simp [hpi]
  have h2 : HasDerivAt (fun y : ℝ => (fourier 1 (↑y : AddCircle (2 * Real.pi)) : ℂ))
      (Complex.I * (fourier 1 (↑(gridNode 3 (1 : ZMod 3)) : AddCircle (2 * Real.pi)) : ℂ))
      (gridNode 3 (1 : ZMod 3)) := by
    have h := hasDerivAt_fourier (2 * Real.pi) 1 (gridNode 3 (1 : ZMod 3))
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    convert h using 1
    push_cast
    field_simp [hpi]
  have hderiv := (hasDerivAt_const (gridNode 3 (1 : ZMod 3)) (discreteCoeff 3 u 0)).fun_add
    ((h1.fun_add h2).const_mul (1 / 2 : ℂ))
  rw [hderiv.deriv]
  intro heq
  have hsin : Complex.sin (gridNode 3 (1 : ZMod 3) : ℂ) = 0 := by
    have hcomb : (0 : ℂ) + (1 / 2 : ℂ) *
        ((-Complex.I) * (fourier (-1) (↑(gridNode 3 (1 : ZMod 3)) : AddCircle (2 * Real.pi)) : ℂ) +
          Complex.I * (fourier 1 (↑(gridNode 3 (1 : ZMod 3)) : AddCircle (2 * Real.pi)) : ℂ)) =
        -Complex.sin (gridNode 3 (1 : ZMod 3) : ℂ) := by
      rw [Complex.sin, fourier_coe_apply, fourier_coe_apply]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have he1 : 2 * ↑Real.pi * Complex.I * ↑(-1 : ℤ) * ↑(gridNode 3 (1 : ZMod 3)) /
          ↑(2 * Real.pi) = -(↑(gridNode 3 (1 : ZMod 3)) * Complex.I) := by
        push_cast; field_simp [hpi]
      have he2 : 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(gridNode 3 (1 : ZMod 3)) /
          ↑(2 * Real.pi) = ↑(gridNode 3 (1 : ZMod 3)) * Complex.I := by
        push_cast; field_simp [hpi]
      rw [he1, he2]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      ring_nf
    rw [hcomb] at heq
    exact neg_eq_zero.mp heq.symm
  have hsin_real : Real.sin (gridNode 3 (1 : ZMod 3)) = 0 := by
    exact_mod_cast (by rwa [← Complex.ofReal_sin, Complex.ofReal_eq_zero] at hsin :
      Real.sin (gridNode 3 (1 : ZMod 3)) = 0)
  have hnode : gridNode 3 (1 : ZMod 3) = 2 * Real.pi / 3 := by
    simp [gridNode, ZMod.val_one]
  rw [hnode] at hsin_real
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

end MathlibExtTest.Analysis.Fourier.SpectralInterpolationComplete
