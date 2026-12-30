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
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.IntegralEquationComparison

/-!
# Gains for nonnegative vaccination in the age-structured SIRD model

The quotient feedback `Domains.Biology.Epidemiology.AgeStructuredSIRD.Parameters.law` is designed
to prescribe the acceleration of every infected count on regular states. Under the gain prescription
`Domains.Biology.Epidemiology.AgeStructuredSIRD.Parameters.GainCondition` this module shows that
the prescribed vaccination rates are nonnegative at the regular states of the population box, and
that the closed loop keeps the box invariant for as long as the solution stays regular.

## Main results

* `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_gain_invariance`: both statements,
  for a solution in the integral sense on `[0, T]` with `T ≥ 0`.

## Proof

Write `F` for the hazard of a class, `γ` for its removal rate, `Γ` for the largest removal rate and
`c` for the contact row sum of the class. Transmission is at most one, so `0 ≤ F ≤ c` as soon as
`0 ≤ I ≤ N` in every class. Each slope is at least `-Γ I`, so the hazard evaluated at the slopes is
at least `-Γ F`. With `α₁ > γ (Γ + c)` and `α₂ = γ + Γ + c` the numerator of the law is then at most
`-S F (c - F) ≤ 0`, over a denominator that is at most zero. This uses only `S ≥ 0` and
`0 ≤ I ≤ N` in every class.

Along a regular solution from the box, `S` and `F` are continuous, do not vanish and start
nonnegative, so they stay positive. The integral equation for `I` then has a nonnegative
integrand wherever `I < 0`, so `I ≥ 0` by `MathlibExt.Analysis.ODE.nonneg_of_integral_eq`, and
the deceased count `D` cannot decrease. The total of the four counts is constant in each class.
It remains to keep the recovered count `R` nonnegative. This is a closed condition. At a time
before `T` when it holds, `I < N` in every class because `S > 0`. By continuity `I ≤ N` for a
short time afterwards, during which the vaccination rates are nonnegative and `R` cannot
decrease. Continuous induction on `[0, T]` completes the proof.

## References

* The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
  locates nonnegativity in Section 4 of C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
  arXiv:2410.19481 (2024) (not read; unverified).
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open Filter MeasureTheory Set Topology

variable {n : ℕ} (m : Parameters n)

/-! ### Sign of the feedback -/

-- The hazard is nonnegative at nonnegative infected counts.
private theorem force_nonneg {i : Fin n → ℝ} (hi : ∀ j, 0 ≤ i j) (k : Fin n) : 0 ≤ m.force i k :=
  mul_nonneg m.transmission_mem.1.le <| Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (m.contact_nonneg k j) (hi j)) (m.size_pos j).le

-- The hazard is monotone in the infected counts, of either sign.
private theorem force_mono {i i' : Fin n → ℝ} (h : ∀ j, i j ≤ i' j) (k : Fin n) :
    m.force i k ≤ m.force i' k :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h j) (m.contact_nonneg k j)) (m.size_pos j).le)
    m.transmission_mem.1.le

-- Infected counts at most the class sizes give a hazard at most the contact row sum.
private theorem force_le {i : Fin n → ℝ} (hN : ∀ j, i j ≤ m.size j) (k : Fin n) :
    m.force i k ≤ ∑ j, m.contact k j := by
  refine (force_mono m hN k).trans ?_
  have h : m.force m.size k = m.transmission * ∑ j, m.contact k j := by
    simp only [Parameters.force]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_div_cancel_right₀ _ (m.size_pos j).ne'
  rw [h]
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun j _ => m.contact_nonneg k j)
    m.transmission_mem.2

-- If all removal rates are at most `Γ`, the hazard changes at a rate at least `-Γ` times itself.
private theorem neg_mul_force_le {Γ : ℝ} (hΓ : ∀ j, m.removal j ≤ Γ) {x : State n}
    (hS : ∀ j, 0 ≤ x.1.1 j) (hI : ∀ j, 0 ≤ x.1.2 j) (k : Fin n) :
    -(Γ * m.force x.1.2 k) ≤ m.force (m.slope x) k := by
  have h (j : Fin n) : -(Γ * x.1.2 j) ≤ m.slope x j := by
    have h₁ := mul_nonneg (hS j) (force_nonneg m hI j)
    have h₂ := mul_le_mul_of_nonneg_right (hΓ j) (hI j)
    simp only [Parameters.slope]
    linarith
  have e : -(Γ * m.force x.1.2 k) = m.force (fun j => -(Γ * x.1.2 j)) k := by
    simp only [Parameters.force, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  exact e.trans_le (force_mono m h k)

-- The feedback with the prescribed gains is nonnegative whenever `S ≥ 0` and `0 ≤ I ≤ N`.
private theorem law_nonneg {a : Gains n} (ha : m.GainCondition a) {x : State n}
    (hS : ∀ j, 0 ≤ x.1.1 j) (hI : ∀ j, 0 ≤ x.1.2 j) (hN : ∀ j, x.1.2 j ≤ m.size j) (k : Fin n) :
    0 ≤ m.law a x k := by
  obtain ⟨Γ, hΓ, hg⟩ : ∃ Γ, (∀ j, m.removal j ≤ Γ) ∧
      ∀ k, m.removal k * (Γ + ∑ j, m.contact k j) < a.α₁ k ∧
        a.α₂ k = m.removal k + (Γ + ∑ j, m.contact k j) :=
    ⟨_, fun j => Finset.le_sup' m.removal (Finset.mem_univ j), ha⟩
  obtain ⟨h₁, h₂⟩ := hg k
  have hF := force_nonneg m hI k
  refine div_nonneg_of_nonpos ?_ (neg_nonpos.mpr
    (mul_nonneg (mul_nonneg (m.efficacy_mem k).1.le (hS k)) hF))
  have p₁ := mul_le_mul_of_nonneg_left (neg_mul_force_le m hΓ hS hI k) (hS k)
  have p₂ := mul_le_mul_of_nonneg_left (force_le m hN k) (mul_nonneg (hS k) hF)
  have p₃ := mul_le_mul_of_nonneg_right h₁.le (hI k)
  have hs : m.slope x k = x.1.1 k * m.force x.1.2 k - m.removal k * x.1.2 k := rfl
  rw [h₂, Parameters.drift, hs]
  linarith

/-! ### Integral equations for the counts -/

-- Every linear functional of a solution satisfies the integral equation between any two times.
private theorem solution_functional {u : ℝ → Fin n → ℝ} {x : ℝ → State n} {T : ℝ}
    (hx : m.IsSolutionOn u x (Icc 0 T)) (L : State n →L[ℝ] ℝ) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun r => L (m.field (x r) (u r))) volume s t ∧
      L (x t) = L (x s) + ∫ r in s..t, L (m.field (x r) (u r)) := by
  obtain ⟨is, es⟩ := hx s hs
  obtain ⟨it, et⟩ := hx t ht
  have hst := is.symm.trans it
  refine ⟨⟨L.integrable_comp hst.1, L.integrable_comp hst.2⟩, ?_⟩
  rw [L.intervalIntegral_comp_comm hst, ← map_add,
    ← intervalIntegral.integral_interval_sub_left it is]
  congr 1
  rw [et, es]
  abel

private theorem solution_continuousOn {u : ℝ → Fin n → ℝ} {x : ℝ → State n} {T : ℝ} (hT : 0 ≤ T)
    (hx : m.IsSolutionOn u x (Icc 0 T)) : ContinuousOn x (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (hx T ⟨hT, le_rfl⟩).1 left_mem_uIcc
  rw [uIcc_of_le hT] at h
  exact (continuousOn_const.add h).congr fun t ht => (hx t ht).2

-- A continuous function that starts nonnegative and never vanishes stays positive.
private theorem pos_of_ne_zero {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) (h₀ : 0 ≤ f 0)
    (hne : ∀ t ∈ Icc 0 T, f t ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < f t := by
  by_contra h
  obtain ⟨s, hs, hs₀⟩ := isPreconnected_Icc.intermediate_value ht
    (left_mem_Icc.2 (ht.1.trans ht.2)) hf ⟨not_lt.1 h, h₀⟩
  exact hne s hs hs₀

/-! ### Invariance of the box -/

-- A regular solution from the box, for any input that is nonnegative whenever `S ≥ 0` and
-- `0 ≤ I ≤ N` in every class, stays in the box.
private theorem mem_box_of_regular {u : ℝ → Fin n → ℝ} {x : ℝ → State n} {T : ℝ} (hT : 0 ≤ T)
    (h₀ : x 0 ∈ m.box) (hx : m.IsSolutionOn u x (Icc 0 T)) (hd : ∀ t ∈ Icc 0 T, x t ∈ m.domain)
    (hu : ∀ t ∈ Icc 0 T, (∀ j, 0 ≤ (x t).1.1 j) → (∀ j, 0 ≤ (x t).1.2 j) →
      (∀ j, (x t).1.2 j ≤ m.size j) → ∀ k, 0 ≤ u t k) :
    ∀ t ∈ Icc 0 T, x t ∈ m.box := by
  have hc := solution_continuousOn m hT hx
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  -- The susceptible counts and the hazards stay positive.
  have hS (k : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < (x t).1.1 k :=
    pos_of_ne_zero (f := fun t => (x t).1.1 k) (by fun_prop) (h₀ k).1 (fun s hs => (hd s hs k).1) ht
  have hF (k : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < m.force (x t).1.2 k := by
    refine pos_of_ne_zero (f := fun t => m.force (x t).1.2 k) ?_
      (force_nonneg m (fun j => (h₀ j).2.1) k) (fun s hs => (hd s hs k).2) ht
    simp only [Parameters.force]
    fun_prop
  -- The infected counts stay nonnegative.
  have hI (k : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ (x t).1.2 k := by
    let L (j : Fin n) : State n →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
    refine MathlibExt.Analysis.ODE.nonneg_of_integral_eq
      (y := fun j s => (x s).1.2 j) (f := fun j s => m.slope (x s) j) le_rfl (fun j => by fun_prop)
      (fun j => (h₀ j).2.1) (fun j => ?_) (fun j s hs => (solution_functional m hx (L j) h0T hs).2)
      (fun j s hs hneg => ?_) k ht
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1
        (solution_functional m hx (L j) h0T ⟨hT, le_rfl⟩).1
    · have h₁ := mul_pos (hS j hs) (hF j hs)
      have h₂ := mul_nonneg (m.removal_pos j).le (neg_nonneg.2 hneg.le)
      simp only [Parameters.slope, Parameters.removal]
      linarith
  -- The deceased counts stay nonnegative.
  have hD (k : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ (x t).2.2 k := by
    let L : State n →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    have h : (x t).2.2 k = (x 0).2.2 k + ∫ s in (0 : ℝ)..t, m.mortality k * (x s).1.2 k :=
      (solution_functional m hx L h0T ht).2
    rw [h]
    exact add_nonneg (h₀ k).2.2.2.1 (intervalIntegral.integral_nonneg ht.1 fun s hs =>
      mul_nonneg (m.mortality_nonneg k) (hI k ⟨hs.1, hs.2.trans ht.2⟩))
  -- The class sizes are conserved.
  have hN (k : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) :
      (x t).1.1 k + (x t).1.2 k + (x t).2.1 k + (x t).2.2 k = m.size k := by
    let A : State n →L[ℝ] Fin n → ℝ :=
      (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _) +
        (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _) +
        (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) +
        (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    let L : State n →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp A
    have hL (y : State n) : L y = y.1.1 k + y.1.2 k + y.2.1 k + y.2.2 k := rfl
    have h := (solution_functional m hx L h0T ht).2
    have hz (s : ℝ) : L (m.field (x s) (u s)) = 0 := by
      simp only [hL, Parameters.field, Parameters.slope, Parameters.removal]
      ring
    simp only [hz, intervalIntegral.integral_zero, add_zero] at h
    rw [← hL, h, hL]
    exact (h₀ k).2.2.2.2
  -- The recovered counts stay nonnegative, by continuous induction.
  have hR : Icc 0 T ⊆ {t | ∀ k, 0 ≤ (x t).2.1 k} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (fun k => (h₀ k).2.2.1) ?_
    · have hcl : IsClosed {y : State n | ∀ k, 0 ≤ y.2.1 k} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
      rw [inter_comm]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc hcl
    · rintro t ⟨hRt, ht⟩
      have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
      have hlt (j : Fin n) : (x t).1.2 j < m.size j := by
        have := hN j ht'
        linarith [hS j ht', hRt j, hD j ht']
      have hev : ∀ᶠ s in 𝓝[≥] t, s ∈ Icc 0 T ∧ ∀ j, (x s).1.2 j ≤ m.size j := by
        have hmem : Icc 0 T ∈ 𝓝[≥] t := Icc_mem_nhdsGE_of_mem ht
        refine (eventually_mem_set.2 hmem).and (eventually_all.2 fun j => ?_)
        have hcj : ContinuousOn (fun s => (x s).1.2 j) (Icc 0 T) := by fun_prop
        exact (((hcj t ht').mono_left (nhdsWithin_le_of_mem hmem)).eventually_lt_const
          (hlt j)).mono fun _ h => h.le
      obtain ⟨v, hv, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
      refine mem_of_superset (Ioc_mem_nhdsGT hv) fun s hs k => ?_
      let L : State n →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      have h : (x s).2.1 k = (x t).2.1 k + ∫ r in t..s,
          (m.recovery k * (x r).1.2 k + m.efficacy k * u r k * (x r).1.1 k) :=
        (solution_functional m hx L ht' (hsub ⟨hs.1.le, hs.2⟩).1).2
      change 0 ≤ (x s).2.1 k
      rw [h]
      refine add_nonneg (hRt k) (intervalIntegral.integral_nonneg hs.1.le fun r hr => ?_)
      obtain ⟨hr', hrN⟩ := hsub ⟨hr.1, hr.2.trans hs.2⟩
      exact add_nonneg (mul_nonneg (m.recovery_nonneg k) (hI k hr'))
        (mul_nonneg (mul_nonneg (m.efficacy_mem k).1.le
          (hu r hr' (fun j => (hS j hr').le) (fun j => hI j hr') hrN k)) (hS k hr').le)
  exact fun t ht k => ⟨(hS k ht).le, hI k ht, hR ht k, hD k ht, hN k ht⟩

variable (a : Gains n)

/-- Sonveaux, Prieur, Besançon and Winkin state that the following gains ensure nonnegative
vaccination at every regular state in the box. In each class put `b = maxⱼ γⱼ + ∑ⱼ Mₖⱼ`,
where `γ` is the total removal rate, and take `α₁ > γₖ b` and `α₂ = γₖ + b`. Each solution
under the quotient law from the box stays in the box for as long as it stays in `𝒟`.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates nonnegativity in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem sird_gain_invariance (ha : m.GainCondition a) :
    (∀ y ∈ m.box ∩ m.domain, ∀ k, 0 ≤ m.law a y k) ∧
    ∀ (T : ℝ), 0 ≤ T → ∀ x : ℝ → State n, x 0 ∈ m.box →
      m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T) → (∀ t ∈ Icc 0 T, x t ∈ m.domain) →
      ∀ t ∈ Icc 0 T, x t ∈ m.box := by
  refine ⟨fun y hy k => law_nonneg m ha (fun j => (hy.1 j).1) (fun j => (hy.1 j).2.1)
    (fun j => ?_) k, fun T hT x h₀ hx hd => mem_box_of_regular m hT h₀ hx hd
      fun t _ hS hI hN k => law_nonneg m ha hS hI hN k⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hy.1 j
  linarith

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
