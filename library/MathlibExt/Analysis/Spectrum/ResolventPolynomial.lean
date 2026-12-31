/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! # Spectral inclusion for a resolvent times a polynomial -/

open Polynomial

namespace MathlibExt

/-- **Spectral inclusion for a polynomial times an inverse linear factor.** Let `x` belong to a
unital complex Banach algebra and let $a$ lie outside its spectrum. For every complex polynomial
$q$, the spectrum of $(a1-x)^{-1}q(x)$ is contained in the image of the spectrum of $x$ under
$z\mapsto q(z)/(a-z)$. In particular, $q=1$ gives the inclusion for the resolvent alone. -/
public theorem spectrum_resolvent_mul_polynomial {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (x : B) (a : ℂ) (ha : a ∉ spectrum ℂ x) :
    let r := Ring.inverse (algebraMap ℂ B a - x)
    (∀ q : ℂ[X], spectrum ℂ (r * aeval x q) ⊆ (fun z ↦ q.eval z / (a - z)) '' spectrum ℂ x) ∧
      spectrum ℂ r ⊆ (fun z ↦ 1 / (a - z)) '' spectrum ℂ x := by
  intro r
  have hD := spectrum.notMem_iff.mp ha
  have hr : IsUnit r := spectrum.isUnit_resolvent.mp (spectrum.mem_resolventSet_iff.mpr hD)
  have h (q : ℂ[X]) :
      spectrum ℂ (r * aeval x q) ⊆ (fun z ↦ q.eval z / (a - z)) '' spectrum ℂ x := by
    intro b hb
    -- Put the linear factor first to cancel it on the left without commuting any factors.
    let p := (C a - X) * C b - q
    have hzero : 0 ∈ spectrum ℂ (aeval x p) := by
      refine (spectrum.zero_mem_iff ℂ).mpr fun hu ↦ spectrum.mem_iff.mp hb ?_
      have heq : r * aeval x p = algebraMap ℂ B b - r * aeval x q := by
        dsimp only [p, r]
        rw [map_sub, map_mul, map_sub, aeval_C, aeval_X, aeval_C, mul_sub,
          Ring.inverse_mul_cancel_left _ _ hD]
      rw [← heq]
      exact hr.mul hu
    rw [spectrum.map_polynomial_aeval] at hzero
    obtain ⟨z, hz, heval⟩ := hzero
    have hne : a - z ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (h.symm ▸ hz)
    refine ⟨z, hz, (div_eq_iff hne).mpr ?_⟩
    simp only [p, eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] at heval
    exact heval.symm.trans (mul_comm _ _)
  exact ⟨h, by simpa only [map_one, mul_one, eval_one] using h 1⟩

end MathlibExt
