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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.IntegralEquationComparison

/-!
# A smaller invariant box for the age-structured SIRD system

For positive thresholds `s`, `i` with `λ (∑ⱼ Mₖⱼ) sₖ ≤ γₖ iₖ` in each class, every solution under
a nonnegative integrable vaccination rate that starts in the population box with `S ≤ s` and
`I ≤ i` keeps both bounds on the whole time interval.

The input is only integrable, so the argument works with the integral equation. Each linear
functional of a solution solves a scalar integral equation, to which the invariance of the
nonnegative orthant from `MathlibExt.Analysis.ODE.nonneg_of_integral_eq` applies. This gives in
turn `S ≥ 0`, `I ≥ 0`, and `R, D ≥ 0`. The class totals are conserved, so `I ≤ N` and the
infection hazard lies between `0` and `λ ∑ⱼ Mₖⱼ`. Then `s - S` has a nonnegative integrand, and
`i - I` has a nonnegative integrand wherever it is negative.

## Main results

* `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_threshold_invariance`: the bounds
  `S ≤ s` and `I ≤ i` persist throughout `[0,T]`.

## References

* The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
  locates the invariance lemma in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and
  J. J. Winkin, arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer].
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open Filter MeasureTheory Set Topology

variable {n : ℕ} (m : Parameters n)

/-- The susceptible count of class `k` as a continuous linear functional of the state. -/
private noncomputable def susceptible (k : Fin n) : State n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The infected count of class `k` as a continuous linear functional of the state. -/
private noncomputable def infected (k : Fin n) : State n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The recovered count of class `k` as a continuous linear functional of the state. -/
private noncomputable def recovered (k : Fin n) : State n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The deceased count of class `k` as a continuous linear functional of the state. -/
private noncomputable def deceased (k : Fin n) : State n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The infection hazard is monotone in the infected counts. -/
private lemma force_mono {i i' : Fin n → ℝ} (h : i ≤ i') (k : Fin n) :
    m.force i k ≤ m.force i' k :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h j) (m.contact_nonneg k j)) (m.size_pos j).le)
    m.transmission_mem.1.le

/-- With no infections there is no hazard. -/
private lemma force_zero (k : Fin n) : m.force 0 k = 0 := by
  simp [Parameters.force]

/-- The hazard at a constant vector is proportional to its value. -/
private lemma force_const (c : ℝ) (k : Fin n) :
    m.force (fun _ => c) k = c * m.force (fun _ => 1) k := by
  simp only [Parameters.force, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- With every class fully infected the hazard is transmission times the contact row sum. -/
private lemma force_size (k : Fin n) :
    m.force m.size k = m.transmission * ∑ j, m.contact k j := by
  simp only [Parameters.force]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_div_cancel_right₀ _ (m.size_pos j).ne'

section Solution

variable {m} {T : ℝ} {u : ℝ → Fin n → ℝ} {x : ℝ → State n}

/-- The field is integrable along a solution on `[0,T]`. -/
private lemma integrableOn_field (hT : 0 ≤ T) (hx : m.IsSolutionOn u x (Icc 0 T)) :
    IntegrableOn (fun r => m.field (x r) (u r)) (Icc 0 T) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hx T ⟨hT, le_rfl⟩).1

/-- A solution is continuous on `[0,T]`. -/
private lemma continuousOn_solution (hT : 0 ≤ T) (hx : m.IsSolutionOn u x (Icc 0 T)) :
    ContinuousOn x (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (hx T ⟨hT, le_rfl⟩).1
    (left_mem_uIcc (a := (0 : ℝ)) (b := T))
  rw [uIcc_of_le hT] at h
  exact (continuousOn_const.add h).congr fun t ht => (hx t ht).2

/-- A linear functional of a solution solves the integral equation for that functional of the
field. -/
private lemma functional_eq (hx : m.IsSolutionOn u x (Icc 0 T)) (L : State n →L[ℝ] ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    L (x t) = L (x 0) + ∫ r in (0 : ℝ)..t, L (m.field (x r) (u r)) := by
  obtain ⟨hi, he⟩ := hx t ht
  rw [L.intervalIntegral_comp_comm hi, ← map_add, ← he]

/-- Finitely many affine functionals of a solution that start nonnegative stay nonnegative on
`[0,T]` if the integrand of each one, wherever that one is negative, is at least a fixed multiple
of minus the sum of all the negative parts. -/
private lemma affine_nonneg (hT : 0 ≤ T) (hx : m.IsSolutionOn u x (Icc 0 T))
    (c : Fin n → ℝ) (L : Fin n → State n →L[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h₀ : ∀ k, 0 ≤ c k + L k (x 0))
    (hd : ∀ k, ∀ r ∈ Icc 0 T, c k + L k (x r) < 0 →
      -(K * ∑ j, max (-(c j + L j (x r))) 0) ≤ L k (m.field (x r) (u r)))
    (k : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ c k + L k (x t) :=
  MathlibExt.Analysis.ODE.nonneg_of_integral_eq (y := fun k r => c k + L k (x r)) hK
    (fun k => continuousOn_const.add
      ((L k).continuous.comp_continuousOn (continuousOn_solution hT hx))) h₀
    (fun k => (L k).integrable_comp (integrableOn_field hT hx))
    (fun k t ht => by rw [functional_eq hx (L k) ht, add_assoc]) hd k ht

/-- Affine functionals of a solution that start nonnegative stay nonnegative on `[0,T]` if each
integrand is nonnegative wherever the functional itself is negative. -/
private lemma affine_nonneg_of_inward (hT : 0 ≤ T) (hx : m.IsSolutionOn u x (Icc 0 T))
    (c : Fin n → ℝ) (L : Fin n → State n →L[ℝ] ℝ) (h₀ : ∀ k, 0 ≤ c k + L k (x 0))
    (hd : ∀ k, ∀ r ∈ Icc 0 T, c k + L k (x r) < 0 → 0 ≤ L k (m.field (x r) (u r)))
    (k : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ c k + L k (x t) :=
  affine_nonneg hT hx c L le_rfl h₀
    (fun k r hr h => by simpa using hd k r hr h) k ht

/-- Susceptible counts stay nonnegative: the hazard is bounded along the solution, and vaccination
pushes a negative count upwards. -/
private lemma susceptible_nonneg (hT : 0 ≤ T) (hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k)
    (h₀ : x 0 ∈ m.box) (hx : m.IsSolutionOn u x (Icc 0 T)) (k : Fin n) {t : ℝ}
    (ht : t ∈ Icc 0 T) : 0 ≤ (x t).1.1 k := by
  have hF : ContinuousOn (fun r => m.force (x r).1.2) (Icc 0 T) := by
    have hc : Continuous fun y : State n => m.force y.1.2 := by
      unfold Parameters.force
      fun_prop
    exact hc.comp_continuousOn (continuousOn_solution hT hx)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC t ht)
  have h := affine_nonneg hT hx (fun _ => 0) susceptible hC₀
    (fun k => by simpa [susceptible] using (h₀ k).1) (fun k r hr hneg => ?_) k ht
  · simpa [susceptible] using h
  replace hneg : (x r).1.1 k < 0 := by simpa [susceptible] using hneg
  have hsum : -(x r).1.1 k ≤ ∑ j, max (-(0 + susceptible j (x r))) 0 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => max (-(0 + susceptible j (x r))) 0)
      (fun j _ => le_max_right _ _) (Finset.mem_univ k))
    simp [susceptible]
  have hforce : -C ≤ m.force (x r).1.2 k :=
    (abs_le.mp ((norm_le_pi_norm (m.force (x r).1.2) k).trans (hC r hr))).1
  have hvac : 0 ≤ m.efficacy k * u r k := mul_nonneg (m.efficacy_mem k).1.le (hu r hr k)
  have hfield : susceptible k (m.field (x r) (u r)) =
      -((x r).1.1 k * m.force (x r).1.2 k) - m.efficacy k * u r k * (x r).1.1 k := rfl
  rw [hfield]
  nlinarith [mul_le_mul_of_nonneg_left hsum hC₀,
    mul_nonneg (neg_nonneg.mpr hneg.le) (neg_le_iff_add_nonneg.mp hforce),
    mul_nonneg hvac (neg_nonneg.mpr hneg.le)]

/-- Infected counts stay nonnegative: the hazard is at least a multiple of minus the total
negative part of the infected counts, and removal pushes a negative count upwards. -/
private lemma infected_nonneg (hT : 0 ≤ T) (hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k)
    (h₀ : x 0 ∈ m.box) (hx : m.IsSolutionOn u x (Icc 0 T)) (k : Fin n) {t : ℝ}
    (ht : t ∈ Icc 0 T) : 0 ≤ (x t).1.2 k := by
  have hS : ContinuousOn (fun r => (x r).1.1) (Icc 0 T) :=
    continuous_fst.fst.comp_continuousOn (continuousOn_solution hT hx)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hS
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC t ht)
  have hq (k : Fin n) : 0 ≤ m.force (fun _ => 1) k := by
    simpa [force_zero] using force_mono m (i := 0) (fun _ => zero_le_one) k
  have h := affine_nonneg hT hx (fun _ => 0) infected
    (K := C * ∑ k, m.force (fun _ => 1) k)
    (mul_nonneg hC₀ (Finset.sum_nonneg fun k _ => hq k))
    (fun k => by simpa [infected] using (h₀ k).2.1) (fun k r hr hneg => ?_) k ht
  · simpa [infected] using h
  replace hneg : (x r).1.2 k < 0 := by simpa [infected] using hneg
  set P : ℝ := ∑ j, max (-(0 + infected j (x r))) 0 with hP
  have hP₀ : 0 ≤ P := Finset.sum_nonneg fun j _ => le_max_right _ _
  have hlow : (fun _ => -P) ≤ (x r).1.2 := fun j => by
    have hj : -(x r).1.2 j ≤ P := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => max (-(0 + infected j (x r))) 0)
        (fun j _ => le_max_right _ _) (Finset.mem_univ j))
      simp [infected]
    exact neg_le.mp hj
  have hforce : -(P * ∑ j, m.force (fun _ => 1) j) ≤ m.force (x r).1.2 k := by
    refine le_trans ?_ (force_mono m hlow k)
    rw [force_const, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hq j) (Finset.mem_univ k)) hP₀)
  have hSk : 0 ≤ (x r).1.1 k := susceptible_nonneg hT hu h₀ hx k hr
  have hSC : (x r).1.1 k ≤ C :=
    (abs_le.mp ((norm_le_pi_norm (x r).1.1 k).trans (hC r hr))).2
  have hQ : 0 ≤ P * ∑ j, m.force (fun _ => 1) j :=
    mul_nonneg hP₀ (Finset.sum_nonneg fun j _ => hq j)
  have hfield : infected k (m.field (x r) (u r)) =
      (x r).1.1 k * m.force (x r).1.2 k - m.removal k * (x r).1.2 k := rfl
  rw [hfield]
  have hremoval : 0 ≤ m.removal k := (m.removal_pos k).le
  nlinarith [mul_le_mul_of_nonneg_left hforce hSk, mul_le_mul_of_nonneg_right hSC hQ,
    mul_nonneg hremoval (neg_nonneg.mpr hneg.le)]

/-- Infected counts never exceed the class size: recoveries and deaths stay nonnegative and the
total count of each class is conserved. -/
private lemma infected_le_size (hT : 0 ≤ T) (hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k)
    (h₀ : x 0 ∈ m.box) (hx : m.IsSolutionOn u x (Icc 0 T)) (k : Fin n) {t : ℝ}
    (ht : t ∈ Icc 0 T) : (x t).1.2 k ≤ m.size k := by
  have hS (k : Fin n) {r : ℝ} (hr : r ∈ Icc 0 T) := susceptible_nonneg hT hu h₀ hx k hr
  have hI (k : Fin n) {r : ℝ} (hr : r ∈ Icc 0 T) := infected_nonneg hT hu h₀ hx k hr
  have hR : 0 ≤ (x t).2.1 k := by
    have h := affine_nonneg_of_inward hT hx (fun _ => 0) recovered
      (fun k => by simpa [recovered] using (h₀ k).2.2.1) (fun k r hr _ => ?_) k ht
    · simpa [recovered] using h
    · exact add_nonneg (mul_nonneg (m.recovery_nonneg k) (hI k hr))
        (mul_nonneg (mul_nonneg (m.efficacy_mem k).1.le (hu r hr k)) (hS k hr))
  have hD : 0 ≤ (x t).2.2 k := by
    have h := affine_nonneg_of_inward hT hx (fun _ => 0) deceased
      (fun k => by simpa [deceased] using (h₀ k).2.2.2.1) (fun k r hr _ => ?_) k ht
    · simpa [deceased] using h
    · exact mul_nonneg (m.mortality_nonneg k) (hI k hr)
  have htotal := functional_eq hx (susceptible k + infected k + recovered k + deceased k) ht
  have hzero (r : ℝ) : (susceptible k + infected k + recovered k + deceased k)
      (m.field (x r) (u r)) = 0 := by
    simp only [add_apply, susceptible, infected, recovered, deceased,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, Parameters.field, Parameters.slope, Parameters.removal]
    ring
  simp only [hzero, intervalIntegral.integral_zero, add_zero] at htotal
  have hsum : (x t).1.1 k + (x t).1.2 k + (x t).2.1 k + (x t).2.2 k = m.size k :=
    htotal.trans (h₀ k).2.2.2.2
  linarith [hS k ht]

end Solution

set_option linter.unusedVariables false in
/-- Sonveaux, Prieur, Besançon and Winkin state that a smaller box is forward invariant.
For positive thresholds satisfying `λ (∑ⱼ Mₖⱼ) sₖ ≤ γₖ iₖ` in each class, including zero
contact rows, the initial bounds `S ≤ s`, `I ≤ i` on an admissible state persist throughout
`[0,T]` for any `T ≥ 0` and any integrable nonnegative input on that interval.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates the invariance lemma in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem sird_threshold_invariance (s i : Fin n → ℝ) (hs : ∀ k, 0 < s k)
    (hi : ∀ k, 0 < i k)
    (hb : ∀ k, m.transmission * (∑ j, m.contact k j) * s k ≤ m.removal k * i k)
    (T : ℝ) (hT : 0 ≤ T) (u : ℝ → Fin n → ℝ) (hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k)
    (hint : IntervalIntegrable u volume 0 T) (x : ℝ → State n) (h₀ : x 0 ∈ m.box)
    (hsub : (x 0).1.1 ≤ s ∧ (x 0).1.2 ≤ i) (hx : m.IsSolutionOn u x (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, (x t).1.1 ≤ s ∧ (x t).1.2 ≤ i := by
  have hS (k : Fin n) {r : ℝ} (hr : r ∈ Icc 0 T) := susceptible_nonneg hT hu h₀ hx k hr
  have hI (k : Fin n) {r : ℝ} (hr : r ∈ Icc 0 T) := infected_nonneg hT hu h₀ hx k hr
  have hforce (k : Fin n) {r : ℝ} (hr : r ∈ Icc 0 T) : 0 ≤ m.force (x r).1.2 k := by
    simpa [force_zero] using force_mono m (i := 0) (fun j => hI j hr) k
  have hSs (k : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) : (x t).1.1 k ≤ s k := by
    have h := affine_nonneg_of_inward hT hx s (fun k => -susceptible k)
      (fun k => by simpa [susceptible] using hsub.1 k) (fun k r hr _ => ?_) k ht
    · simpa [susceptible] using h
    have hfield : (-susceptible k) (m.field (x r) (u r)) =
        -(-((x r).1.1 k * m.force (x r).1.2 k) - m.efficacy k * u r k * (x r).1.1 k) := rfl
    rw [hfield]
    linarith [mul_nonneg (hS k hr) (hforce k hr),
      mul_nonneg (mul_nonneg (m.efficacy_mem k).1.le (hu r hr k)) (hS k hr)]
  refine fun t ht => ⟨fun k => hSs k ht, fun k => ?_⟩
  have h := affine_nonneg_of_inward hT hx i (fun k => -infected k)
    (fun k => by simpa [infected] using hsub.2 k) (fun k r hr hneg => ?_) k ht
  · simpa [infected] using h
  replace hneg : i k < (x r).1.2 k := by simpa [infected] using hneg
  have hfield : (-infected k) (m.field (x r) (u r)) =
      -((x r).1.1 k * m.force (x r).1.2 k - m.removal k * (x r).1.2 k) := rfl
  rw [hfield]
  have hmax : m.force (x r).1.2 k ≤ m.transmission * ∑ j, m.contact k j :=
    (force_mono m (fun j => infected_le_size hT hu h₀ hx j hr) k).trans_eq (force_size m k)
  have hnew : (x r).1.1 k * m.force (x r).1.2 k ≤ s k * (m.transmission * ∑ j, m.contact k j) :=
    mul_le_mul (hSs k hr) hmax (hforce k hr) (hs k).le
  have hout : m.removal k * i k ≤ m.removal k * (x r).1.2 k :=
    mul_le_mul_of_nonneg_left hneg.le (m.removal_pos k).le
  linarith [hb k]

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
