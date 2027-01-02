/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdCompartmentLimits
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for the limits of the counts under the linearizing vaccination law

* An explicit solution with two classes of different contacts, removal rates and gains. The first
  class has the infected count `(1 + t) exp (-t)` and the second one `exp (-2 t)`. The theorem
  `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_compartment_limits` applies, and its
  limits are computed. The susceptible count tends to `1` in the first class and to `0` in the
  second one. The law prescribes a negative rate at time zero.
* An explicit solution in which one class has no contact with itself, and all other hypotheses of
  the theorem hold. The susceptible count of that class is unbounded, so the hypothesis on contact
  within the classes cannot be dropped.
-/

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdCompartmentLimits

open Domains.Biology.Epidemiology.AgeStructuredSIRD Filter MeasureTheory Set Topology
open WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

noncomputable section

/-- At a regular state the field under the quotient law is the velocity `v` that keeps the class
totals, moves the infected and deceased counts by the model, and gives the slopes their linear
derivative. -/
private theorem field_law_eq {n : ℕ} {m : Parameters n} {a : Gains n} {x v : State n}
    (hd : x ∈ m.domain) (hI : ∀ k, v.1.2 k = m.slope x k)
    (hD : ∀ k, v.2.2 k = m.mortality k * x.1.2 k)
    (hR : ∀ k, v.2.1 k = -(v.1.1 k + v.1.2 k + v.2.2 k))
    (hS : ∀ k, v.1.1 k * m.force x.1.2 k + x.1.1 k * m.force (m.slope x) k -
      m.removal k * m.slope x k = -(a.α₂ k * m.slope x k) - a.α₁ k * x.1.2 k) :
    m.field x (m.law a x) = v := by
  have hv (k : Fin n) : -(x.1.1 k * m.force x.1.2 k) - m.efficacy k * m.law a x k * x.1.1 k =
      v.1.1 k := by
    have hu : m.law a x k * m.coefficient x k =
        -(a.α₂ k * m.slope x k) - a.α₁ k * x.1.2 k - m.drift x k :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero (m.efficacy_mem k).1.ne' (hd k).1) (hd k).2))
    rw [Parameters.coefficient, Parameters.drift] at hu
    refine mul_right_cancel₀ (hd k).2 ?_
    linear_combination hu - hS k
  refine Prod.ext (Prod.ext (funext hv) (funext fun k => (hI k).symm))
    (Prod.ext (funext fun k => ?_) (funext fun k => (hD k).symm))
  change m.recovery k * x.1.2 k + m.efficacy k * m.law a x k * x.1.1 k = v.2.1 k
  rw [hR k, ← hv k, hI k, hD k, Parameters.slope, Parameters.removal]
  ring

/-- A trajectory whose derivative is continuous on `[0, ∞)` and equals the field there is a
solution. -/
private theorem isSolutionOn_of_hasDerivAt {n : ℕ} {m : Parameters n} {a : Gains n}
    {x v : ℝ → State n} (hc : ContinuousOn v (Ici 0)) (hx : ∀ t ≥ 0, HasDerivAt x (v t) t)
    (hf : ∀ t ≥ 0, m.field (x t) (m.law a (x t)) = v t) :
    m.IsSolutionOn (m.law a ∘ x) x (Ici 0) := by
  intro t ht
  have hsub : uIcc 0 t ⊆ Ici 0 := by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  have heq : EqOn v (fun s => m.field (x s) ((m.law a ∘ x) s)) (uIcc 0 t) :=
    fun s hs => (hf s (hsub hs)).symm
  have hi : IntervalIntegrable v volume 0 t := (hc.mono hsub).intervalIntegrable
  refine ⟨hi.congr (heq.mono uIoc_subset_uIcc), ?_⟩
  rw [← intervalIntegral.integral_congr heq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hx s (hsub hs)) hi, add_sub_cancel]

private theorem hasDerivAt_exp_mul (r t : ℝ) :
    HasDerivAt (fun s => Real.exp (r * s)) (r * Real.exp (r * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul r).exp

private theorem tendsto_exp_mul {r : ℝ} (hr : r < 0) :
    Tendsto (fun s => Real.exp (r * s)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)

/-! ### Two classes with contact within each class -/

/-- Two classes of size `4`. Class `0` meets only itself, and class `1` meets both classes. -/
private def contacts : Parameters 2 where
  classes := two_pos
  size _ := 4
  contact := ![![4, 0], ![4, 4]]
  transmission := 1
  recovery := ![1, 2]
  mortality := ![1, 1]
  efficacy := ![1, 1 / 2]
  size_pos _ := four_pos
  contact_nonneg k j := by fin_cases k <;> fin_cases j <;> norm_num
  transmission_mem := ⟨zero_lt_one, le_rfl⟩
  recovery_nonneg k := by fin_cases k <;> norm_num
  mortality_nonneg k := by fin_cases k <;> norm_num
  removal_pos k := by fin_cases k <;> norm_num
  efficacy_mem k := by fin_cases k <;> norm_num

/-- The characteristic roots are `-1` twice in class `0`, and `-1` and `-2` in class `1`. -/
private def gains : Gains 2 where
  α₁ := ![1, 2]
  α₂ := ![2, 3]
  first_pos k := by fin_cases k <;> norm_num
  second_pos k := by fin_cases k <;> norm_num

/-- The common exponential of the explicit solution. -/
private def decay (t : ℝ) : ℝ := Real.exp (-1 * t)

/-- The susceptible counts. -/
private def susceptible (t : ℝ) : Fin 2 → ℝ :=
  ![(2 + t) / (1 + t), decay t / (1 + t + decay t)]

/-- The infected counts. -/
private def infected (t : ℝ) : Fin 2 → ℝ := ![(1 + t) * decay t, decay t ^ 2]

/-- The deceased counts. -/
private def deceased (t : ℝ) : Fin 2 → ℝ := ![2 - (2 + t) * decay t, (1 - decay t ^ 2) / 2]

/-- The explicit solution. The recovered counts complete the class sizes. -/
private def trajectory (t : ℝ) : State 2 :=
  ((susceptible t, infected t),
    (fun k => 4 - (susceptible t k + infected t k + deceased t k), deceased t))

/-- The derivatives of the susceptible counts. -/
private def susceptible' (t : ℝ) : Fin 2 → ℝ :=
  ![-1 / (1 + t) ^ 2, -(decay t * (2 + t)) / (1 + t + decay t) ^ 2]

/-- The derivatives of the infected counts. -/
private def infected' (t : ℝ) : Fin 2 → ℝ := ![-(t * decay t), -(2 * decay t ^ 2)]

/-- The derivatives of the deceased counts. -/
private def deceased' (t : ℝ) : Fin 2 → ℝ := ![(1 + t) * decay t, decay t ^ 2]

/-- The derivative of the explicit solution. -/
private def velocity (t : ℝ) : State 2 :=
  ((susceptible' t, infected' t),
    (fun k => -(susceptible' t k + infected' t k + deceased' t k), deceased' t))

private theorem decay_pos (t : ℝ) : 0 < decay t := Real.exp_pos _

private theorem hasDerivAt_decay (t : ℝ) : HasDerivAt decay (-decay t) t :=
  (hasDerivAt_exp_mul (-1) t).congr_deriv (neg_one_mul _)

private theorem hasDerivAt_trajectory {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt trajectory (velocity t) t := by
  have hE := hasDerivAt_decay t
  have hE₀ := decay_pos t
  have h₁ : 1 + t ≠ 0 := by positivity
  have h₂ : 1 + t + decay t ≠ 0 := by positivity
  have hS (k : Fin 2) : HasDerivAt (fun s => susceptible s k) (susceptible' t k) t := by
    fin_cases k
    · refine (((hasDerivAt_id' t).const_add 2).fun_div ((hasDerivAt_id' t).const_add 1)
        h₁).congr_deriv ?_
      change _ = -1 / (1 + t) ^ 2
      ring
    · refine (hE.fun_div (((hasDerivAt_id' t).const_add 1).fun_add hE) h₂).congr_deriv ?_
      change _ = -(decay t * (2 + t)) / (1 + t + decay t) ^ 2
      ring
  have hI (k : Fin 2) : HasDerivAt (fun s => infected s k) (infected' t k) t := by
    fin_cases k
    · refine (((hasDerivAt_id' t).const_add 1).fun_mul hE).congr_deriv ?_
      change _ = -(t * decay t)
      ring
    · refine (hE.fun_pow 2).congr_deriv ?_
      change _ = -(2 * decay t ^ 2)
      ring
  have hD (k : Fin 2) : HasDerivAt (fun s => deceased s k) (deceased' t k) t := by
    fin_cases k
    · refine ((((hasDerivAt_id' t).const_add 2).fun_mul hE).const_sub 2).congr_deriv ?_
      change _ = (1 + t) * decay t
      ring
    · refine (((hE.fun_pow 2).const_sub 1).div_const 2).congr_deriv ?_
      change _ = decay t ^ 2
      ring
  exact ((hasDerivAt_pi.mpr hS).prodMk (hasDerivAt_pi.mpr hI)).prodMk
    ((hasDerivAt_pi.mpr fun k => (((hS k).fun_add (hI k)).fun_add (hD k)).const_sub 4).prodMk
      (hasDerivAt_pi.mpr hD))

private theorem trajectory_mem_domain {t : ℝ} (ht : 0 ≤ t) : trajectory t ∈ contacts.domain := by
  have hE₀ := decay_pos t
  have hF : contacts.force (infected t) =
      ![(1 + t) * decay t, (1 + t) * decay t + decay t ^ 2] := by
    ext k
    fin_cases k <;> simp [infected, contacts, Parameters.force, Fin.sum_univ_two]
  intro k
  change susceptible t k ≠ 0 ∧ contacts.force (infected t) k ≠ 0
  rw [hF]
  fin_cases k
  · change (2 + t) / (1 + t) ≠ 0 ∧ (1 + t) * decay t ≠ 0
    constructor <;> positivity
  · change decay t / (1 + t + decay t) ≠ 0 ∧ (1 + t) * decay t + decay t ^ 2 ≠ 0
    constructor <;> positivity

private theorem slope_trajectory {t : ℝ} (ht : 0 ≤ t) :
    contacts.slope (trajectory t) = infected' t := by
  have hE₀ := decay_pos t
  have h₁ : 1 + t ≠ 0 := by positivity
  have h₂ : 1 + t + decay t ≠ 0 := by positivity
  ext k
  fin_cases k <;>
    simp [trajectory, susceptible, infected, infected', contacts, Parameters.slope,
      Parameters.force, Parameters.removal, Fin.sum_univ_two] <;>
    field_simp <;> ring

private theorem field_trajectory {t : ℝ} (ht : 0 ≤ t) :
    contacts.field (trajectory t) (contacts.law gains (trajectory t)) = velocity t := by
  have hE₀ := decay_pos t
  have h₁ : 1 + t ≠ 0 := by positivity
  have h₂ : 1 + t + decay t ≠ 0 := by positivity
  refine field_law_eq (trajectory_mem_domain ht) (fun k => ?_) (fun k => ?_) (fun k => rfl)
    fun k => ?_
  · rw [slope_trajectory ht]
    rfl
  · fin_cases k <;> simp [trajectory, velocity, infected, deceased', contacts]
  · rw [slope_trajectory ht]
    fin_cases k <;>
      simp [trajectory, velocity, susceptible, susceptible', infected, infected', contacts, gains,
        Parameters.force, Parameters.removal, Fin.sum_univ_two] <;>
      field_simp <;> ring

private theorem trajectory_isSolutionOn :
    contacts.IsSolutionOn (contacts.law gains ∘ trajectory) trajectory (Ici 0) := by
  refine isSolutionOn_of_hasDerivAt (v := velocity) ?_ (fun t ht => hasDerivAt_trajectory ht)
    fun t ht => field_trajectory ht
  have hE : Continuous decay := by
    unfold decay
    fun_prop
  have hS (k : Fin 2) : ContinuousOn (fun t => susceptible' t k) (Ici 0) := by
    fin_cases k
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
      have : 0 < 1 + t := by linarith [mem_Ici.mp ht]
      positivity
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
      have : 0 < 1 + t + decay t := by linarith [mem_Ici.mp ht, decay_pos t]
      positivity
  have hI (k : Fin 2) : Continuous fun t => infected' t k := by
    fin_cases k
    · exact (continuous_id.mul hE).neg
    · exact ((hE.pow 2).const_mul 2).neg
  have hD (k : Fin 2) : Continuous fun t => deceased' t k := by
    fin_cases k
    · exact (continuous_const.add continuous_id).mul hE
    · exact hE.pow 2
  exact ((continuousOn_pi.mpr hS).prodMk (continuous_pi hI).continuousOn).prodMk
    ((continuousOn_pi.mpr fun k => (((hS k).add (hI k).continuousOn).add
      (hD k).continuousOn).neg).prodMk (continuous_pi hD).continuousOn)

private theorem trajectory_zero_mem_box : trajectory 0 ∈ contacts.box := by
  intro k
  fin_cases k <;> norm_num [trajectory, susceptible, infected, deceased, contacts, decay]

/-- The theorem applies to the explicit solution. -/
private theorem trajectory_limits :
    ∃ s r d : Fin 2 → ℝ, Tendsto (fun t => (trajectory t).1.1) atTop (𝓝 s) ∧
      Tendsto (fun t => (trajectory t).2.1) atTop (𝓝 r) ∧
      Tendsto (fun t => (trajectory t).2.2) atTop (𝓝 d) :=
  sird_compartment_limits contacts gains (fun k => by fin_cases k <;> norm_num [contacts])
    trajectory trajectory_zero_mem_box trajectory_isSolutionOn fun _ ht => trajectory_mem_domain ht

private theorem tendsto_decay : Tendsto decay atTop (𝓝 0) := tendsto_exp_mul (by norm_num)

private theorem tendsto_mul_decay : Tendsto (fun t => t * decay t) atTop (𝓝 0) := by
  simpa [decay] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1

-- The three limits that the theorem provides are determined by the explicit formulas: the
-- susceptible counts tend to `1` in class `0` and to `0` in class `1`.
example : Tendsto (fun t => (trajectory t).1.1) atTop (𝓝 ![1, 0]) ∧
    Tendsto (fun t => (trajectory t).2.1) atTop (𝓝 ![1, 7 / 2]) ∧
    Tendsto (fun t => (trajectory t).2.2) atTop (𝓝 ![2, 1 / 2]) := by
  obtain ⟨s, r, d, hs, hr, hd⟩ := trajectory_limits
  have hsk (k : Fin 2) : Tendsto (fun t => susceptible t k) atTop (𝓝 (s k)) :=
    tendsto_pi_nhds.mp hs k
  have hrk (k : Fin 2) : Tendsto (fun t => 4 - (susceptible t k + infected t k + deceased t k))
      atTop (𝓝 (r k)) := tendsto_pi_nhds.mp hr k
  have hdk (k : Fin 2) : Tendsto (fun t => deceased t k) atTop (𝓝 (d k)) :=
    tendsto_pi_nhds.mp hd k
  have hinf (k : Fin 2) : Tendsto (fun t => infected t k) atTop (𝓝 0) := by
    fin_cases k
    · refine (((tendsto_decay.add tendsto_mul_decay).congr fun t => ?_).trans_eq (by simp))
      change decay t + t * decay t = (1 + t) * decay t
      ring
    · change Tendsto (fun t => decay t ^ 2) atTop (𝓝 0)
      simpa using tendsto_decay.pow 2
  have hlin : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hs0 : s 0 = 1 := by
    refine tendsto_nhds_unique (hsk 0) ?_
    have h := hlin.inv_tendsto_atTop.const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h₁ : 1 + t ≠ 0 := by positivity
    change 1 + (1 + t)⁻¹ = (2 + t) / (1 + t)
    field_simp
    ring
  have hs1 : s 1 = 0 :=
    tendsto_nhds_unique (hsk 1) (tendsto_decay.div_atTop (hlin.atTop_add tendsto_decay))
  have hd0 : d 0 = 2 := by
    refine tendsto_nhds_unique (hdk 0) ?_
    have h := ((tendsto_decay.const_mul 2).add tendsto_mul_decay).const_sub 2
    simp only [mul_zero, add_zero, sub_zero] at h
    refine h.congr fun t => ?_
    change 2 - (2 * decay t + t * decay t) = 2 - (2 + t) * decay t
    ring
  have hd1 : d 1 = 1 / 2 := by
    refine tendsto_nhds_unique (hdk 1) ?_
    change Tendsto (fun t => (1 - decay t ^ 2) / 2) atTop (𝓝 (1 / 2))
    simpa using ((tendsto_decay.pow 2).const_sub 1).div_const 2
  have hrsum (k : Fin 2) : r k = 4 - (s k + 0 + d k) :=
    tendsto_nhds_unique (hrk k) ((((hsk k).add (hinf k)).add (hdk k)).const_sub 4)
  have hs' : s = ![1, 0] := by ext k; fin_cases k; exacts [hs0, hs1]
  have hd' : d = ![2, 1 / 2] := by ext k; fin_cases k; exacts [hd0, hd1]
  have hr' : r = ![1, 7 / 2] := by
    ext k
    rw [hrsum k, hs', hd']
    fin_cases k <;> norm_num
  subst hs' hd' hr'
  exact ⟨hs, hr, hd⟩

-- The law is signed: at time zero it prescribes the rate `-1/2` in class `0`.
example : contacts.law gains (trajectory 0) 0 = -(1 / 2) := by
  rw [Parameters.law, Parameters.drift, slope_trajectory le_rfl]
  norm_num [Parameters.coefficient, Parameters.force, Parameters.removal, trajectory, susceptible,
    infected, infected', contacts, gains, decay, Fin.sum_univ_two]

/-! ### A class without contact with itself -/

/-- Two classes of size `4` that both meet only class `1`. -/
private def noSelfContact : Parameters 2 where
  classes := two_pos
  size _ := 4
  contact _ := ![0, 4]
  transmission := 1
  recovery _ := 1
  mortality _ := 1
  efficacy _ := 1
  size_pos _ := four_pos
  contact_nonneg _ j := by fin_cases j <;> norm_num
  transmission_mem := ⟨zero_lt_one, le_rfl⟩
  recovery_nonneg _ := zero_le_one
  mortality_nonneg _ := zero_le_one
  removal_pos _ := add_pos one_pos one_pos
  efficacy_mem _ := ⟨zero_lt_one, le_rfl⟩

/-- The characteristic roots are `-1/2` twice in class `0`, and `-1` twice in class `1`. -/
private def slowGains : Gains 2 where
  α₁ := ![1 / 4, 1]
  α₂ := ![1, 2]
  first_pos k := by fin_cases k <;> norm_num
  second_pos k := by fin_cases k <;> norm_num

/-- The slower mode, which is the infected count of class `0`. -/
private def slow (t : ℝ) : ℝ := Real.exp (-(1 / 2) * t)

/-- A solution whose susceptible count in class `0` is `(3 / 2) exp (t / 2)`. -/
private def growing (t : ℝ) : State 2 :=
  ((![3 / 2 * (slow t)⁻¹, 1], ![slow t, slow t ^ 2]),
    (![2 + slow t - 3 / 2 * (slow t)⁻¹, 2], ![2 - 2 * slow t, 1 - slow t ^ 2]))

/-- The derivative of the growing solution. -/
private def growing' (t : ℝ) : State 2 :=
  ((![3 / 4 * (slow t)⁻¹, 0], ![-(1 / 2 * slow t), -slow t ^ 2]),
    (![-(1 / 2 * slow t) - 3 / 4 * (slow t)⁻¹, 0], ![slow t, slow t ^ 2]))

private theorem slow_pos (t : ℝ) : 0 < slow t := Real.exp_pos _

private theorem continuous_slow : Continuous slow := by
  unfold slow
  fun_prop

private theorem hasDerivAt_growing (t : ℝ) : HasDerivAt growing (growing' t) t := by
  have hE : HasDerivAt slow (-(1 / 2) * slow t) t := hasDerivAt_exp_mul _ t
  have hE₀ := (slow_pos t).ne'
  have hS := (hE.fun_inv hE₀).const_mul (3 / 2)
  refine ((hasDerivAt_pi.mpr fun k => ?_).prodMk (hasDerivAt_pi.mpr fun k => ?_)).prodMk
    ((hasDerivAt_pi.mpr fun k => ?_).prodMk (hasDerivAt_pi.mpr fun k => ?_)) <;>
    fin_cases k
  · refine hS.congr_deriv ?_
    change _ = 3 / 4 * (slow t)⁻¹
    field_simp
    ring
  · exact hasDerivAt_const t 1
  · refine hE.congr_deriv ?_
    change _ = -(1 / 2 * slow t)
    ring
  · refine (hE.fun_pow 2).congr_deriv ?_
    change _ = -slow t ^ 2
    ring
  · refine ((hE.const_add 2).fun_sub hS).congr_deriv ?_
    change _ = -(1 / 2 * slow t) - 3 / 4 * (slow t)⁻¹
    field_simp
    ring
  · exact hasDerivAt_const t 2
  · refine ((hE.const_mul 2).const_sub 2).congr_deriv ?_
    change _ = slow t
    ring
  · refine ((hE.fun_pow 2).const_sub 1).congr_deriv ?_
    change _ = slow t ^ 2
    ring

private theorem growing_mem_domain (t : ℝ) : growing t ∈ noSelfContact.domain := by
  have hE₀ := (slow_pos t).ne'
  intro k
  fin_cases k <;>
    simp [growing, noSelfContact, Parameters.force, Fin.sum_univ_two, hE₀]

private theorem slope_growing (t : ℝ) :
    noSelfContact.slope (growing t) = ![-(1 / 2 * slow t), -slow t ^ 2] := by
  have hE₀ := (slow_pos t).ne'
  ext k
  fin_cases k <;>
    simp [growing, noSelfContact, Parameters.slope, Parameters.force, Parameters.removal,
      Fin.sum_univ_two] <;>
    field_simp <;> ring

private theorem growing_isSolutionOn :
    noSelfContact.IsSolutionOn (noSelfContact.law slowGains ∘ growing) growing (Ici 0) := by
  refine isSolutionOn_of_hasDerivAt (v := growing') (Continuous.continuousOn ?_)
    (fun t _ => hasDerivAt_growing t) fun t _ => ?_
  · have hE := continuous_slow
    have hE' : Continuous fun t => (slow t)⁻¹ := hE.inv₀ fun t => (slow_pos t).ne'
    unfold growing'
    fun_prop
  · have hE₀ := (slow_pos t).ne'
    refine field_law_eq (growing_mem_domain t) (fun k => ?_) (fun k => ?_) (fun k => ?_)
      fun k => ?_
    · rw [slope_growing]
      rfl
    · fin_cases k <;> simp [growing, growing', noSelfContact]
    · fin_cases k
      · change -(1 / 2 * slow t) - 3 / 4 * (slow t)⁻¹ =
          -(3 / 4 * (slow t)⁻¹ + -(1 / 2 * slow t) + slow t)
        ring
      · simp [growing']
    · rw [slope_growing]
      fin_cases k <;>
        simp [growing, growing', noSelfContact, slowGains, Parameters.force, Parameters.removal,
          Fin.sum_univ_two] <;>
        field_simp <;> ring

-- Without contact within class `0` the conclusion fails, although class `1` has such contact and
-- all other hypotheses hold.
example : growing 0 ∈ noSelfContact.box ∧
    noSelfContact.IsSolutionOn (noSelfContact.law slowGains ∘ growing) growing (Ici 0) ∧
    (∀ t ≥ 0, growing t ∈ noSelfContact.domain) ∧ 0 < noSelfContact.contact 1 1 ∧
    ¬ ∃ s : Fin 2 → ℝ, Tendsto (fun t => (growing t).1.1) atTop (𝓝 s) := by
  refine ⟨fun k => ?_, growing_isSolutionOn, fun t _ => growing_mem_domain t, four_pos, ?_⟩
  · fin_cases k <;> norm_num [growing, noSelfContact, slow]
  · rintro ⟨s, hs⟩
    have hslow : Tendsto slow atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_mul (by norm_num), .of_forall slow_pos⟩
    exact not_tendsto_nhds_of_tendsto_atTop
      (hslow.inv_tendsto_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 2)) _
      (tendsto_pi_nhds.mp hs 0)

end

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdCompartmentLimits
