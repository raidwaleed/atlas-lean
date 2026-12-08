/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Probability.Statistics.SequentialAnalysis
public import MathlibExt.Probability.Statistics.CountCusum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Poisson CUSUM with a likelihood-ratio reference value -/

@[expose] public section

namespace WantedExt.Biology.PoissonCusumWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma hittingAfter_Ioi_eq_coe {u : ℕ → (ℕ → ℕ) → ℝ} {h : ℝ} {y : ℕ → ℕ} {n : ℕ} :
    hittingAfter u (Set.Ioi h) 1 y = (n : WithTop ℕ) ↔
      1 ≤ n ∧ h < u n y ∧ ∀ j : ℕ, 1 ≤ j → j < n → u j y ≤ h := by
  constructor
  · intro heq
    have hne_top : hittingAfter u (Set.Ioi h) 1 y ≠ ⊤ := by rw [heq]; exact WithTop.coe_ne_top
    have hmem : u n y ∈ Set.Ioi h := by
      have hm := hittingAfter_mem_set_of_ne_top hne_top
      rw [heq] at hm
      exact hm
    have h1n : 1 ≤ n := by
      have hge : (1 : WithTop ℕ) ≤ hittingAfter u (Set.Ioi h) 1 y := le_hittingAfter y
      rw [heq] at hge
      exact WithTop.coe_le_coe.mp hge
    refine ⟨h1n, hmem, fun j hj1 hjn => ?_⟩
    by_contra hgt
    push Not at hgt
    have hjle : hittingAfter u (Set.Ioi h) 1 y ≤ (j : WithTop ℕ) :=
      hittingAfter_le_of_mem hj1 hgt
    rw [heq] at hjle
    exact not_lt_of_ge (WithTop.coe_le_coe.mp hjle) hjn
  · rintro ⟨h1n, hgt, hmin⟩
    apply le_antisymm
    · exact hittingAfter_le_of_mem h1n hgt
    · by_contra hlt
      push Not at hlt
      obtain ⟨j, ⟨hj1, hjn⟩, hjmem⟩ := hittingAfter_lt_iff.mp hlt
      have hjn' : j < n := by exact_mod_cast hjn
      exact not_lt_of_ge (hmin j hj1 hjn') hjmem

private lemma hittingAfter_Ioi_eq_top {u : ℕ → (ℕ → ℕ) → ℝ} {h : ℝ} {y : ℕ → ℕ} :
    hittingAfter u (Set.Ioi h) 1 y = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → u n y ≤ h := by
  rw [hittingAfter_eq_top_iff]
  simp only [Set.mem_Ioi, not_lt]

private lemma poissonMeasure_ac {r₁ r₂ : ℝ≥0} (hr₂ : 0 < r₂) :
    poissonMeasure r₁ ≪ poissonMeasure r₂ := by
  intro s hs
  have hempty : s = ∅ := by
    by_contra hne
    obtain ⟨m, hm⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hpos : 0 < (poissonMeasure r₂).real {m} := poissonMeasure_real_singleton_pos m hr₂
    have hzero : (poissonMeasure r₂) {m} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hm) hs
    simp [Measure.real, hzero] at hpos
  simp [hempty]

private lemma llr_poissonMeasure {r₁ r₂ : ℝ≥0} (hr₂ : 0 < r₂) (m : ℕ) :
    llr (poissonMeasure r₁) (poissonMeasure r₂) m =
      Real.log ((poissonMeasure r₁).real {m} / (poissonMeasure r₂).real {m}) := by
  have hac : poissonMeasure r₁ ≪ poissonMeasure r₂ := poissonMeasure_ac hr₂
  have hlint : ∫⁻ x in ({m} : Set ℕ),
      (poissonMeasure r₁).rnDeriv (poissonMeasure r₂) x ∂(poissonMeasure r₂) =
      poissonMeasure r₁ {m} :=
    Measure.setLIntegral_rnDeriv hac {m}
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    mul_comm] at hlint
  have h0_pos : 0 < (poissonMeasure r₂).real {m} := poissonMeasure_real_singleton_pos m hr₂
  have hreal : ((poissonMeasure r₁).rnDeriv (poissonMeasure r₂) m).toReal *
      (poissonMeasure r₂).real {m} = (poissonMeasure r₁).real {m} := by
    have := congrArg ENNReal.toReal hlint
    rwa [ENNReal.toReal_mul] at this
  have hdiv : ((poissonMeasure r₁).rnDeriv (poissonMeasure r₂) m).toReal =
      (poissonMeasure r₁).real {m} / (poissonMeasure r₂).real {m} := by
    rw [eq_div_iff h0_pos.ne']
    exact hreal
  simp only [llr, hdiv]

/-- For Poisson counts with positive means `μ₀ < μ₁`, write `a = log (μ₁ / μ₀)` and
`k = (μ₁ - μ₀) / (log μ₁ - log μ₀)`, and let `h > 0` and `0 < γ ≤ 1`. Then `0 < a`,
`μ₀ < k < μ₁`, and for every count `m` the log-ratio of the Poisson point masses at `m` is
`m * a - (μ₁ - μ₀)`. The Poisson laws are mutually absolutely continuous, `llr` of the `μ₁` law
against the `μ₀` law at `m` equals that log-ratio, Page's likelihood-ratio CUSUM `pageCusum` is
`a` times `countCusum k`, and its first time `n ≥ 1` strictly above `a * h` is the first time
`n ≥ 1` with `countCusum k` strictly above `h`. The count-CUSUM alarm time is the first `n ≥ 1`
with `countCusum k n y > h`, or `⊤` if there is none. The EWMA has the closed form
`ewma γ n y = ∑_{i < n} γ (1 - γ)^(n - 1 - i) y i`, and its alarm time is the first `n ≥ 1`
with `ewma γ n y > h`, or `⊤` if there is none.

Source: C. I. Siettos and L. Russo, "Mathematical modeling of infectious disease dynamics",
Virulence 4 (2013), 295–306, https://doi.org/10.4161/viru.24041, section "Statistical-Based
Methods for Epidemic Surveillance", subsection "Statistical process control methods including
cumulative sum (CUSUM) charts and exponentially weighted moving average (EWMA)-based methods":
the CUSUM recursion and alarm, the likelihood-ratio reference value and its Poisson form, and
the EWMA recursion and alarm. The source does not prove `μ₀ < k < μ₁`, the identity with Page's
CUSUM, the log-likelihood-ratio formula, mutual absolute continuity or the EWMA closed form. -/
public theorem poissonCusum_likelihoodRatio (μ₀ μ₁ : ℝ≥0)
    (hμ₀ : 0 < μ₀) (hμ₁ : μ₀ < μ₁) (h γ : ℝ) (hh : 0 < h)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    let a := Real.log ((μ₁ : ℝ) / (μ₀ : ℝ))
    let k := ((μ₁ : ℝ) - (μ₀ : ℝ)) / (Real.log (μ₁ : ℝ) - Real.log (μ₀ : ℝ))
    0 < a ∧
    (μ₀ : ℝ) < k ∧ k < (μ₁ : ℝ) ∧
    (∀ m : ℕ,
      Real.log ((poissonMeasure μ₁).real {m} / (poissonMeasure μ₀).real {m}) =
        (m : ℝ) * a - ((μ₁ : ℝ) - (μ₀ : ℝ))) ∧
    (∃ (h₁₀ : poissonMeasure μ₁ ≪ poissonMeasure μ₀)
        (h₀₁ : poissonMeasure μ₀ ≪ poissonMeasure μ₁),
      (∀ m : ℕ, llr (poissonMeasure μ₁) (poissonMeasure μ₀) m =
        Real.log ((poissonMeasure μ₁).real {m} / (poissonMeasure μ₀).real {m})) ∧
      (∀ (y : ℕ → ℕ) (n : ℕ),
        pageCusum (poissonMeasure μ₀) (poissonMeasure μ₁) h₁₀ h₀₁ n y =
          a * countCusum k n y) ∧
      (∀ y : ℕ → ℕ,
        hittingAfter (pageCusum (poissonMeasure μ₀) (poissonMeasure μ₁) h₁₀ h₀₁)
            (Set.Ioi (a * h)) 1 y =
          hittingAfter (countCusum k) (Set.Ioi h) 1 y)) ∧
    (∀ (y : ℕ → ℕ) (n : ℕ),
      hittingAfter (countCusum k) (Set.Ioi h) 1 y = (n : WithTop ℕ) ↔
        1 ≤ n ∧ h < countCusum k n y ∧
          ∀ j : ℕ, 1 ≤ j → j < n → countCusum k j y ≤ h) ∧
    (∀ y : ℕ → ℕ,
      hittingAfter (countCusum k) (Set.Ioi h) 1 y = ⊤ ↔
        ∀ n : ℕ, 1 ≤ n → countCusum k n y ≤ h) ∧
    (∀ (y : ℕ → ℕ) (n : ℕ),
      ewma γ n y =
        ∑ i ∈ Finset.range n, γ * (1 - γ) ^ (n - 1 - i) * (y i : ℝ)) ∧
    (∀ (y : ℕ → ℕ) (n : ℕ),
      hittingAfter (ewma γ) (Set.Ioi h) 1 y = (n : WithTop ℕ) ↔
        1 ≤ n ∧ h < ewma γ n y ∧
          ∀ j : ℕ, 1 ≤ j → j < n → ewma γ j y ≤ h) ∧
    (∀ y : ℕ → ℕ,
      hittingAfter (ewma γ) (Set.Ioi h) 1 y = ⊤ ↔
        ∀ n : ℕ, 1 ≤ n → ewma γ n y ≤ h) := by
  have _ : 0 < h ∧ 0 < γ ∧ γ ≤ 1 := ⟨hh, hγ₀, hγ₁⟩
  intro a k
  have hm0 : (0 : ℝ) < (μ₀ : ℝ) := NNReal.coe_pos.mpr hμ₀
  have hm01 : (μ₀ : ℝ) < (μ₁ : ℝ) := NNReal.coe_lt_coe.mpr hμ₁
  have hm1 : (0 : ℝ) < (μ₁ : ℝ) := hm0.trans hm01
  have hμ₁_pos : 0 < μ₁ := hμ₀.trans hμ₁
  have hr_gt : (1 : ℝ) < (μ₁ : ℝ) / (μ₀ : ℝ) := (one_lt_div hm0).mpr hm01
  have ha_pos : 0 < a := Real.log_pos hr_gt
  have ha_eq : Real.log (μ₁ : ℝ) - Real.log (μ₀ : ℝ) = a :=
    (Real.log_div hm1.ne' hm0.ne').symm
  have hak : a * k = (μ₁ : ℝ) - (μ₀ : ℝ) := by
    simp only [k, ha_eq]
    exact mul_div_cancel₀ _ ha_pos.ne'
  have hk_gt : (μ₀ : ℝ) < k := by
    simp only [k, ha_eq]
    rw [lt_div_iff₀ ha_pos]
    have hlog := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < (μ₁ : ℝ) / (μ₀ : ℝ))
      hr_gt.ne'
    have hmul := mul_lt_mul_of_pos_left hlog hm0
    have hsimp : (μ₀ : ℝ) * ((μ₁ : ℝ) / (μ₀ : ℝ) - 1) = (μ₁ : ℝ) - (μ₀ : ℝ) := by
      field_simp [hm0.ne']
    linarith
  have hk_lt : k < (μ₁ : ℝ) := by
    simp only [k, ha_eq]
    rw [div_lt_iff₀ ha_pos]
    have hinv_ne : (μ₀ : ℝ) / (μ₁ : ℝ) ≠ 1 := ne_of_lt ((div_lt_one hm1).mpr hm01)
    have hlog := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < (μ₀ : ℝ) / (μ₁ : ℝ))
      hinv_ne
    have hneg : Real.log ((μ₀ : ℝ) / (μ₁ : ℝ)) = -a := by
      simp only [a]
      rw [Real.log_div hm0.ne' hm1.ne', Real.log_div hm1.ne' hm0.ne']
      ring
    rw [hneg] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog hm1
    have hsimp : (μ₁ : ℝ) * ((μ₀ : ℝ) / (μ₁ : ℝ) - 1) = (μ₀ : ℝ) - (μ₁ : ℝ) := by
      field_simp [hm1.ne']
    linarith
  have hlog_ratio : ∀ m : ℕ,
      Real.log ((poissonMeasure μ₁).real {m} / (poissonMeasure μ₀).real {m}) =
        (m : ℝ) * a - ((μ₁ : ℝ) - (μ₀ : ℝ)) := by
    intro m
    rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrat : (Real.exp (-(μ₁ : ℝ)) * (μ₁ : ℝ) ^ m / (m.factorial : ℝ)) /
        (Real.exp (-(μ₀ : ℝ)) * (μ₀ : ℝ) ^ m / (m.factorial : ℝ)) =
        Real.exp (-((μ₁ : ℝ) - (μ₀ : ℝ))) * ((μ₁ : ℝ) / (μ₀ : ℝ)) ^ m := by
      rw [div_pow, show -((μ₁ : ℝ) - (μ₀ : ℝ)) = -(μ₁ : ℝ) - -(μ₀ : ℝ) by ring, Real.exp_sub]
      field_simp [hfac, hm0.ne', (Real.exp_pos _).ne']
    rw [hrat, Real.log_mul (Real.exp_pos _).ne' (pow_pos (by positivity) m).ne',
      Real.log_exp, Real.log_pow]
    ring
  have h₁₀ : poissonMeasure μ₁ ≪ poissonMeasure μ₀ := poissonMeasure_ac hμ₀
  have h₀₁ : poissonMeasure μ₀ ≪ poissonMeasure μ₁ := poissonMeasure_ac hμ₁_pos
  have hllr : ∀ m : ℕ, llr (poissonMeasure μ₁) (poissonMeasure μ₀) m =
      Real.log ((poissonMeasure μ₁).real {m} / (poissonMeasure μ₀).real {m}) :=
    fun m => llr_poissonMeasure hμ₀ m
  have hpage : ∀ (y : ℕ → ℕ) (n : ℕ),
      pageCusum (poissonMeasure μ₀) (poissonMeasure μ₁) h₁₀ h₀₁ n y =
        a * countCusum k n y := by
    intro y n
    induction n with
    | zero => simp [pageCusum, countCusum]
    | succ n ih =>
      simp only [pageCusum, countCusum, ih, hllr, hlog_ratio]
      rw [max_comm, mul_max_of_nonneg _ _ ha_pos.le, mul_zero]
      congr 1
      linear_combination hak
  have hhit_eq : ∀ y : ℕ → ℕ,
      hittingAfter (pageCusum (poissonMeasure μ₀) (poissonMeasure μ₁) h₁₀ h₀₁)
          (Set.Ioi (a * h)) 1 y =
        hittingAfter (countCusum k) (Set.Ioi h) 1 y := by
    intro y
    have hiff : ∀ j, pageCusum (poissonMeasure μ₀) (poissonMeasure μ₁) h₁₀ h₀₁ j y ∈
        Set.Ioi (a * h) ↔ countCusum k j y ∈ Set.Ioi h := fun j => by
      simp only [Set.mem_Ioi, hpage, mul_lt_mul_iff_right₀ ha_pos]
    unfold hittingAfter
    simp_rw [hiff]
    classical
    exact if_congr (exists_congr fun j => and_congr_right fun _ => hiff j) rfl rfl
  have hewma : ∀ (y : ℕ → ℕ) (n : ℕ),
      ewma γ n y =
        ∑ i ∈ Finset.range n, γ * (1 - γ) ^ (n - 1 - i) * (y i : ℝ) := by
    intro y n
    induction n with
    | zero => simp [ewma]
    | succ n ih =>
      simp only [ewma, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        mul_one, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i < n := Finset.mem_range.mp hi
      have hexp : n - i = (n - 1 - i) + 1 := by omega
      rw [hexp, pow_succ]
      ring
  refine ⟨ha_pos, hk_gt, hk_lt, hlog_ratio, ⟨h₁₀, h₀₁, hllr, hpage, hhit_eq⟩,
    fun _ _ => hittingAfter_Ioi_eq_coe, fun _ => hittingAfter_Ioi_eq_top,
    hewma, fun _ _ => hittingAfter_Ioi_eq_coe, fun _ => hittingAfter_Ioi_eq_top⟩

end WantedExt.Biology.PoissonCusumWanted
