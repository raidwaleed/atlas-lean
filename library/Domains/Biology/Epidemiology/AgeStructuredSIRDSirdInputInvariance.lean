/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AgeStructuredSIRD
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import MathlibExt.Analysis.ODE.IntegralEquationComparison
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Nonnegative vaccination preserves the population box of the age-structured SIRD system

Let `u` be a vaccination rate that is nonnegative on `[0, T]` and integrable there. Every integral
solution of the SIRD system on `[0, T]` that starts in the population box stays in it on `[0, T]`.
The rate may be unbounded and discontinuous, so the susceptible and recovered counts need not be
differentiable. The proof therefore works with the integral equation of each coordinate.

* A solution is continuous on `[0, T]`, so the infection hazards are bounded there. Where a
  susceptible count is negative, vaccination can only increase it. Positive invariance of the
  orthant for integral equations (`MathlibExt.Analysis.ODE.nonneg_of_integral_eq`) then gives
  nonnegative susceptible counts.
* Contacts are nonnegative, so each hazard is at least a fixed negative multiple of the sum of the
  negative parts of the infected counts. The susceptible counts are nonnegative and bounded, so
  the same theorem gives nonnegative infected counts.
* The recovered and deceased counts are then their initial values plus integrals of nonnegative
  functions. The four components of the field in each class sum to zero, so the class total stays
  equal to the class size.

## Main results

* `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_input_invariance`: a solution on
  `[0, T]`, where `T ≥ 0`, that starts in the box, with a vaccination rate that is nonnegative and
  integrable on `[0, T]`, stays in the box at every time in `[0, T]`.

## References

* The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
  locates positive invariance in Section 3 of [C. Sonveaux, C. Prieur, G. Besançon and
  J. J. Winkin, arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer].
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open MeasureTheory Set

variable {n : ℕ} (m : Parameters n)

/-- A continuous linear functional of a solution satisfies the integral equation whose integrand is
the functional of the field, and this integrand is integrable. -/
private theorem solution_apply {T : ℝ} {u : ℝ → Fin n → ℝ} {x : ℝ → State n}
    (hx : m.IsSolutionOn u x (Icc 0 T)) (φ : State n →L[ℝ] ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => φ (m.field (x s) (u s))) volume 0 t ∧
      φ (x t) = φ (x 0) + ∫ s in (0 : ℝ)..t, φ (m.field (x s) (u s)) := by
  obtain ⟨hi, he⟩ := hx t ht
  refine ⟨⟨φ.integrable_comp hi.1, φ.integrable_comp hi.2⟩, ?_⟩
  rw [φ.intervalIntegral_comp_comm hi, ← map_add, ← he]

/-- A solution on `[0, T]`, where `T ≥ 0`, is continuous there. -/
private theorem solution_continuousOn {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin n → ℝ} {x : ℝ → State n}
    (hx : m.IsSolutionOn u x (Icc 0 T)) : ContinuousOn x (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' (hx T ⟨hT, le_rfl⟩).1 left_mem_uIcc
  rw [uIcc_of_le hT] at hc
  exact (hc.const_add (x 0)).congr fun t ht => (hx t ht).2

/-- The hazards along a trajectory that is continuous on `[0, T]` have a common bound in absolute
value there. -/
private theorem exists_force_bound {T : ℝ} {x : ℝ → State n} (hc : ContinuousOn x (Icc 0 T)) :
    ∃ K, 0 ≤ K ∧ ∀ s ∈ Icc 0 T, ∀ k, |m.force (x s).1.2 k| ≤ K := by
  have hF : ContinuousOn (fun s k => m.force (x s).1.2 k) (Icc 0 T) := by
    unfold Parameters.force
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  refine ⟨max C 0, le_max_right _ _, fun s hs k => le_max_of_le_left ?_⟩
  exact (norm_le_pi_norm (fun k => m.force (x s).1.2 k) k).trans (hC s hs)

/-- The hazard is bounded below by a fixed negative multiple of the sum of the negative parts of
the infected counts, because contacts are nonnegative. -/
private theorem exists_force_lower_bound :
    ∃ L, 0 ≤ L ∧ ∀ (i : Fin n → ℝ) (k : Fin n), -(L * ∑ j, max (-i j) 0) ≤ m.force i k := by
  have hw (k j : Fin n) : 0 ≤ m.transmission * (m.contact k j / m.size j) :=
    mul_nonneg m.transmission_mem.1.le (div_nonneg (m.contact_nonneg k j) (m.size_pos j).le)
  refine ⟨∑ k, ∑ j, m.transmission * (m.contact k j / m.size j),
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hw k j, fun i k => ?_⟩
  rw [Parameters.force, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hle : m.transmission * (m.contact k j / m.size j) ≤
      ∑ k, ∑ j, m.transmission * (m.contact k j / m.size j) :=
    (Finset.single_le_sum (fun j _ => hw k j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ j, m.transmission * (m.contact k j / m.size j))
        (fun k _ => Finset.sum_nonneg fun j _ => hw k j) (Finset.mem_univ k))
  have h₁ := mul_le_mul_of_nonneg_right hle (le_max_right (-i j) 0)
  have h₂ := mul_le_mul_of_nonneg_left (neg_le.mp (le_max_left (-i j) 0)) (hw k j)
  calc -((∑ k, ∑ j, m.transmission * (m.contact k j / m.size j)) * max (-i j) 0)
      ≤ m.transmission * (m.contact k j / m.size j) * -max (-i j) 0 := by linarith
    _ ≤ m.transmission * (m.contact k j / m.size j) * i j := h₂
    _ = m.transmission * (m.contact k j * i j / m.size j) := by ring

/-- If `T ≥ 0` and the vaccination rates are nonnegative on `[0, T]`, then the susceptible counts of
a solution on `[0, T]` stay nonnegative when they start nonnegative. -/
private theorem susceptible_nonneg {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin n → ℝ}
    (hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k) {x : ℝ → State n} (h₀ : ∀ k, 0 ≤ (x 0).1.1 k)
    (hx : m.IsSolutionOn u x (Icc 0 T)) (k : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ (x t).1.1 k := by
  have hc := solution_continuousOn m hT hx
  obtain ⟨K, hK, hF⟩ := exists_force_bound m hc
  let φ (k : Fin n) : State n →L[ℝ] ℝ :=
    .proj k ∘L .fst ℝ (Fin n → ℝ) (Fin n → ℝ) ∘L .fst ℝ _ _
  refine MathlibExt.Analysis.ODE.nonneg_of_integral_eq (y := fun k s => (x s).1.1 k)
    (f := fun k s => φ k (m.field (x s) (u s))) hK (fun k => by fun_prop) h₀
    (fun k => (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (solution_apply m hx (φ k) ⟨hT, le_rfl⟩).1)
    (fun k t ht => (solution_apply m hx (φ k) ht).2) (fun k s hs hneg => ?_) k ht
  change -(K * ∑ j, max (-(x s).1.1 j) 0) ≤
    -((x s).1.1 k * m.force (x s).1.2 k) - m.efficacy k * u s k * (x s).1.1 k
  have h₁ : -(x s).1.1 k ≤ ∑ j, max (-(x s).1.1 j) 0 :=
    (le_max_left _ 0).trans (Finset.single_le_sum (f := fun j => max (-(x s).1.1 j) 0)
      (fun j _ => le_max_right _ _) (Finset.mem_univ k))
  have h₂ := mul_le_mul_of_nonneg_left h₁ hK
  have h₃ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hF s hs k)) (neg_nonneg.mpr hneg.le)
  have h₄ := mul_nonneg (mul_nonneg (m.efficacy_mem k).1.le (hu s hs k)) (neg_nonneg.mpr hneg.le)
  linarith

/-- If `T ≥ 0` and the vaccination rates are nonnegative on `[0, T]`, then the infected counts of a
solution on `[0, T]` that starts in the population box stay nonnegative. -/
private theorem infected_nonneg {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin n → ℝ}
    (hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k) {x : ℝ → State n} (h₀ : x 0 ∈ m.box)
    (hx : m.IsSolutionOn u x (Icc 0 T)) (k : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ (x t).1.2 k := by
  have hc := solution_continuousOn m hT hx
  have hS (k : Fin n) {s : ℝ} (hs : s ∈ Icc 0 T) : 0 ≤ (x s).1.1 k :=
    susceptible_nonneg m hT hu (fun k => (h₀ k).1) hx k hs
  obtain ⟨L, hL, hF⟩ := exists_force_lower_bound m
  have hSc : ContinuousOn (fun s => (x s).1.1) (Icc 0 T) := by fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hSc
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB t ht)
  let φ (k : Fin n) : State n →L[ℝ] ℝ :=
    .proj k ∘L .snd ℝ (Fin n → ℝ) (Fin n → ℝ) ∘L .fst ℝ _ _
  refine MathlibExt.Analysis.ODE.nonneg_of_integral_eq (y := fun k s => (x s).1.2 k)
    (f := fun k s => φ k (m.field (x s) (u s))) (mul_nonneg hB₀ hL) (fun k => by fun_prop)
    (fun k => (h₀ k).2.1)
    (fun k => (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (solution_apply m hx (φ k) ⟨hT, le_rfl⟩).1)
    (fun k t ht => (solution_apply m hx (φ k) ht).2) (fun k s hs hneg => ?_) k ht
  change -(B * L * ∑ j, max (-(x s).1.2 j) 0) ≤
    (x s).1.1 k * m.force (x s).1.2 k - m.removal k * (x s).1.2 k
  have hP : 0 ≤ L * ∑ j, max (-(x s).1.2 j) 0 :=
    mul_nonneg hL (Finset.sum_nonneg fun j _ => le_max_right _ _)
  have hSB : (x s).1.1 k ≤ B :=
    (le_abs_self _).trans ((norm_le_pi_norm (x s).1.1 k).trans (hB s hs))
  have h₁ := mul_le_mul_of_nonneg_left (hF (x s).1.2 k) (hS k hs)
  have h₂ := mul_le_mul_of_nonneg_right hSB hP
  have h₃ : 0 ≤ m.removal k * -(x s).1.2 k :=
    mul_nonneg (m.removal_pos k).le (neg_nonneg.mpr hneg.le)
  linarith

/-- Sonveaux, Prieur, Besançon and Winkin state that nonnegative vaccination preserves the
population box. On any `[0,T]` with `T ≥ 0` and nonnegative integrable input, every solution
starting in the box stays there throughout the interval. No solution beyond `T` is assumed.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates positive invariance in Section 3 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem sird_input_invariance (T : ℝ) (hT : 0 ≤ T) (u : ℝ → Fin n → ℝ)
    (hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k) (hint : IntervalIntegrable u volume 0 T)
    (x : ℝ → State n) (h₀ : x 0 ∈ m.box) (hx : m.IsSolutionOn u x (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, x t ∈ m.box := by
  -- The proof needs no integrability of the input beyond that of the field, which `hx` contains.
  have _ := hint
  intro t ht k
  have hS {s : ℝ} (hs : s ∈ Icc 0 T) : 0 ≤ (x s).1.1 k :=
    susceptible_nonneg m hT hu (fun k => (h₀ k).1) hx k hs
  have hI {s : ℝ} (hs : s ∈ Icc 0 T) : 0 ≤ (x s).1.2 k := infected_nonneg m hT hu h₀ hx k hs
  have hsub {s : ℝ} (hs : s ∈ Icc 0 t) : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  let S : State n →L[ℝ] ℝ := .proj k ∘L .fst ℝ (Fin n → ℝ) (Fin n → ℝ) ∘L .fst ℝ _ _
  let I : State n →L[ℝ] ℝ := .proj k ∘L .snd ℝ (Fin n → ℝ) (Fin n → ℝ) ∘L .fst ℝ _ _
  let R : State n →L[ℝ] ℝ := .proj k ∘L .fst ℝ (Fin n → ℝ) (Fin n → ℝ) ∘L .snd ℝ _ _
  let D : State n →L[ℝ] ℝ := .proj k ∘L .snd ℝ (Fin n → ℝ) (Fin n → ℝ) ∘L .snd ℝ _ _
  have hR : (x t).2.1 k = (x 0).2.1 k + ∫ s in (0 : ℝ)..t,
      (m.recovery k * (x s).1.2 k + m.efficacy k * u s k * (x s).1.1 k) :=
    (solution_apply m hx R ht).2
  have hD : (x t).2.2 k = (x 0).2.2 k + ∫ s in (0 : ℝ)..t, m.mortality k * (x s).1.2 k :=
    (solution_apply m hx D ht).2
  have hN : (x t).1.1 k + (x t).1.2 k + (x t).2.1 k + (x t).2.2 k =
      (x 0).1.1 k + (x 0).1.2 k + (x 0).2.1 k + (x 0).2.2 k := by
    have hzero (s : ℝ) : (S + I + R + D) (m.field (x s) (u s)) = 0 := by
      change -((x s).1.1 k * m.force (x s).1.2 k) - m.efficacy k * u s k * (x s).1.1 k +
        ((x s).1.1 k * m.force (x s).1.2 k - (m.recovery k + m.mortality k) * (x s).1.2 k) +
        (m.recovery k * (x s).1.2 k + m.efficacy k * u s k * (x s).1.1 k) +
        m.mortality k * (x s).1.2 k = 0
      ring
    have h := (solution_apply m hx (S + I + R + D) ht).2
    simp only [hzero, intervalIntegral.integral_zero, add_zero] at h
    exact h
  refine ⟨hS ht, hI ht, ?_, ?_, hN.trans (h₀ k).2.2.2.2⟩
  · rw [hR]
    refine add_nonneg (h₀ k).2.2.1 (intervalIntegral.integral_nonneg ht.1 fun s hs => ?_)
    exact add_nonneg (mul_nonneg (m.recovery_nonneg k) (hI (hsub hs)))
      (mul_nonneg (mul_nonneg (m.efficacy_mem k).1.le (hu s (hsub hs) k)) (hS (hsub hs)))
  · rw [hD]
    exact add_nonneg (h₀ k).2.2.2.1 (intervalIntegral.integral_nonneg ht.1 fun s hs =>
      mul_nonneg (m.mortality_nonneg k) (hI (hsub hs)))

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
