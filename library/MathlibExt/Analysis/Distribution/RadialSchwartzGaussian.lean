/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import MathlibExt.Analysis.CKMRVInterpolation.Internal.RadialDensity

/-!
# Gaussians among the radial Schwartz functions

On a finite-dimensional real inner product space, the complex linear combinations of the Gaussians
`x ↦ exp(-a |x|²)`, `a > 0`, are dense in the radial Schwartz functions
(`SchwartzMap.mem_closure_span_gaussian`).
-/

open UpperHalfPlane
open MathlibExt.Analysis.CKMRVInterpolation.Internal
open scoped Real SchwartzMap

namespace SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Gaussians span a dense subspace of the radial Schwartz functions.** Let $V$ be a
finite-dimensional real inner product space, and let $f : V \to \mathbb{C}$ be a Schwartz function
which is radial: $f(x) = f(y)$ whenever $|x| = |y|$. Then, in the topology of the Schwartz space of
$V$, $f$ lies in the closure of the complex linear span of the Gaussians $x \mapsto e^{-a |x|^2}$,
where $a$ runs through the positive real numbers. -/
public theorem mem_closure_span_gaussian {f : 𝓢(V, ℂ)} (hf : ∀ x y : V, ‖x‖ = ‖y‖ → f x = f y) :
    f ∈ closure (Submodule.span ℂ
      {g : 𝓢(V, ℂ) | ∃ a : ℝ, 0 < a ∧ ∀ x, g x = Real.exp (-(a * ‖x‖ ^ 2))} : Set 𝓢(V, ℂ)) := by
  have key : ∀ (z : ℍ), z.re = 0 → ∀ x : V,
      gsum V (Finsupp.single z 1) x = Real.exp (-(π * z.im * ‖x‖ ^ 2)) := by
    intro z hz x
    have h : (z : ℂ) = z.im * Complex.I := by
      apply Complex.ext
      · simpa using hz
      · simp
    rw [gsum_apply, prof_single, pow_zero, one_mul, one_mul, h, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (π * z.im * ‖x‖ ^ 2 : ℂ) * Complex.I_sq
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine subset_closure ?_
    have h : f = f 0 • gsum V (Finsupp.single UpperHalfPlane.I 1) := by
      ext x
      rw [Subsingleton.elim x 0, smul_apply, key _ (by simp)]
      simp
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨π * UpperHalfPlane.I.im, mul_pos Real.pi_pos UpperHalfPlane.I.im_pos, key _ (by simp)⟩)
  · obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
    refine closure_mono ?_ (mem_closure_gsum he hf)
    rintro _ ⟨c, hc, rfl⟩
    rw [gsum_eq_sum]
    exact Submodule.sum_mem _ fun z hz ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨π * z.im, mul_pos Real.pi_pos z.im_pos, key z (hc z hz)⟩)

end SchwartzMap
