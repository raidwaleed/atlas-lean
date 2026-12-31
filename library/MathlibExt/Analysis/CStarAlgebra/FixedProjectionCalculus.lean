/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import MathlibExt.Analysis.Normed.Algebra.FixedIdempotentPowers
public import MathlibExt.Analysis.Normed.Algebra.FixedProjectionSpectrum

/-! # Spectral cutoff calculus for a projection fixed by a selfadjoint element -/

public section

open Filter
open scoped Topology

namespace CStarAlgebra

/-- In a unital C-star algebra, suppose the positive powers of a self-adjoint element `A`
converge to `P` and each real spectral value other than `1` has absolute value at most `r`,
where `0 ≤ r < 1`. Applying any continuous real function that is `1` at `1` and zero on the
rest of the real spectrum of `A` by continuous functional calculus gives `P`. -/
theorem cfc_eq_of_tendsto_pow_of_spectral_cutoff
    {B : Type*} [CStarAlgebra B] {A P : B} (hA : IsSelfAdjoint A)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hlim : Tendsto (fun n : ℕ => A ^ (n + 1)) atTop (nhds P))
    (hSpectrum : ∀ t ∈ spectrum ℝ A, t ≠ 1 → ‖t‖ ≤ r)
    (f : ℝ → ℝ) (hf : Continuous f) (hfOne : f 1 = 1)
    (hfOff : ∀ t ∈ spectrum ℝ A, t ≠ 1 → f t = 0) :
    cfc (p := IsSelfAdjoint) f A = P := by
  have hbound (n : ℕ) : ‖A ^ (n + 1) - cfc (p := IsSelfAdjoint) f A‖ ≤ r ^ (n + 1) := by
    have hp : cfc (p := IsSelfAdjoint) (fun t : ℝ => t ^ (n + 1)) A = A ^ (n + 1) :=
      cfc_pow_id (p := IsSelfAdjoint) A _ hA
    rw [← hp, ← cfc_sub (p := IsSelfAdjoint) (fun t : ℝ => t ^ (n + 1)) f A
      (continuous_id.pow _).continuousOn hf.continuousOn]
    refine norm_cfc_le (p := IsSelfAdjoint) (pow_nonneg hr₀ _) fun t ht => ?_
    by_cases htOne : t = 1
    · subst t
      simp only [one_pow, hfOne, sub_self, norm_zero]
      exact pow_nonneg hr₀ _
    · rw [hfOff t ht htOne, sub_zero, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hSpectrum t ht htOne) _
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop.2 fun n => eventually_atTop.2 ⟨n, fun m hm => hm.trans (Nat.le_succ m)⟩
  have hScalar := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).comp hshift
  have hCfc : Tendsto (fun n : ℕ => A ^ (n + 1)) atTop (nhds (cfc (p := IsSelfAdjoint) f A)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hScalar ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine (hbound n).trans_lt ?_
    simpa only [Function.comp_apply, dist_eq_norm, sub_zero,
      Real.norm_of_nonneg (pow_nonneg hr₀ _)] using hN n hn
  exact tendsto_nhds_unique hCfc hlim

/-- In a unital C-star algebra with `‖1‖ = 1`, let `A` be self-adjoint and `P` idempotent with
`A * P = P * A = P` and `‖A - P‖ < 1`. Applying any continuous real function that is `1` at
`1` and zero on the rest of the real spectrum of `A` by continuous functional calculus gives `P`. -/
theorem cfc_eq_projection_of_fixed_gap
    {B : Type*} [CStarAlgebra B] [NormOneClass B] {A P : B} (hA : IsSelfAdjoint A)
    (hP : P * P = P) (hAP : A * P = P) (hPA : P * A = P) (hgap : ‖A - P‖ < 1)
    (f : ℝ → ℝ) (hf : Continuous f) (hfOne : f 1 = 1)
    (hfOff : ∀ t ∈ spectrum ℝ A, t ≠ 1 → f t = 0) :
    cfc (p := IsSelfAdjoint) f A = P := by
  refine cfc_eq_of_tendsto_pow_of_spectral_cutoff hA (norm_nonneg _) hgap
    (MathlibExt.Analysis.Normed.Algebra.tendsto_pow_succ_of_norm_gap hP hAP hPA hgap)
    ?_ f hf hfOne hfOff
  intro t ht htOne
  have htComplex : (t : ℂ) ∈ spectrum ℂ A := spectrum.algebraMap_mem ℂ ht
  have hnOne : (t : ℂ) ≠ 1 := by exact_mod_cast htOne
  simpa only [Complex.norm_real] using
    spectrum.norm_le_norm_sub_of_mem_ne_one_of_mul_eq hP hAP htComplex hnOne

end CStarAlgebra
