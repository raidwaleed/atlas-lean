/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Basic
import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.DriftBounds
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import MathlibExt.InformationTheory.DobrushinContraction
import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.Probability.TotalVariationTestFunctions

/-!
# Exponential convergence from a drift and overlap on compact sets

A Markov kernel with a geometric drift, whose laws overlap on one sublevel of the drift function
`W`, contracts the oscillation of test functions measured against `2 + β (W x + W y)`. The drift
fixes the sublevel, the sublevel fixes the overlap time, and a multiple of the drift time beyond
it is the time of one step.
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathlibExt.InformationTheory.DobrushinContraction
open MathlibExt.InformationTheory.MeasurePinsker MathlibExt.Probability.TotalVariationDistance
open scoped NNReal ENNReal

section Tests

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

/- If the oscillation of `f` between two points of a set of full measure is at most
`2 b + V u + V v`, its two means differ by at most `b tvDist μ ν + ∫ V dμ + ∫ V dν`. -/
private theorem integral_sub_le {A : Set X} (hμ : ∀ᵐ u ∂μ, u ∈ A) (hν : ∀ᵐ u ∂ν, u ∈ A)
    {f V : X → ℝ} (hm : Measurable f) (hf : Integrable f μ) (hf' : Integrable f ν)
    (hV : Integrable V μ) (hV' : Integrable V ν) (h₀ : ∀ u, 0 ≤ V u) {b : ℝ} (hb : 0 < b)
    (h : ∀ u ∈ A, ∀ v ∈ A, f u - f v ≤ 2 * b + V u + V v) :
    (∫ u, f u ∂μ) - ∫ u, f u ∂ν ≤ b * tvDist μ ν + (∫ u, V u ∂μ) + ∫ u, V u ∂ν := by
  -- One constant `c` lies above all lower values and below all upper values.
  obtain ⟨c, hc₁, hc₂⟩ : ∃ c, (∀ u ∈ A, f u - b - V u ≤ c) ∧ ∀ v ∈ A, c ≤ f v + b + V v := by
    obtain ⟨v₀, hv₀⟩ := hμ.exists
    refine ⟨sSup ((fun u => f u - b - V u) '' A), fun u hu => le_csSup
      ⟨f v₀ + b + V v₀, ?_⟩ (mem_image_of_mem _ hu), fun v hv =>
      csSup_le (.image _ ⟨v₀, hv₀⟩) ?_⟩ <;>
    · rintro _ ⟨w, hw, rfl⟩
      first | linarith [h w hw v₀ hv₀] | linarith [h w hw v hv]
  -- Clamped to `[c - b, c + b]`, the function stays within `V` of `f`.
  let p (u : X) : ℝ := max (c - b) (min (c + b) (f u))
  have hp : Measurable p := by fun_prop
  have hp₁ (u : X) : |p u - c| ≤ b := by
    rw [abs_sub_le_iff]
    constructor
    · linarith [show p u ≤ c + b from max_le (by linarith) (min_le_left _ _)]
    · linarith [show c - b ≤ p u from le_max_left _ _]
  have hi (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable p ρ := by
    have : Integrable (fun u => p u - c + c) ρ :=
      (Integrable.of_bound (by fun_prop) b (.of_forall hp₁)).add (integrable_const c)
    simpa using this
  have h₁ : ∫ u, f u ∂μ ≤ (∫ u, p u ∂μ) + ∫ u, V u ∂μ := by
    rw [← integral_add (hi μ) hV]
    refine integral_mono_ae hf ((hi μ).add hV) (hμ.mono fun u hu => ?_)
    have h₂ : min (c + b) (f u) ≤ p u := le_max_right _ _
    change f u ≤ p u + V u
    rcases min_le_iff.mp h₂ with h | h <;> linarith [hc₁ u hu, h₀ u]
  have h₂ : (∫ u, p u ∂ν) - ∫ u, V u ∂ν ≤ ∫ u, f u ∂ν := by
    rw [← integral_sub (hi ν) hV']
    refine integral_mono_ae ((hi ν).sub hV') hf' (hν.mono fun u hu => ?_)
    have h₂ : p u ≤ max (c - b) (f u) := max_le_max_left _ (min_le_right _ _)
    change p u - V u ≤ f u
    rcases le_max_iff.mp h₂ with h | h <;> linarith [hc₂ u hu, h₀ u]
  have h₃ := integral_sub_integral_le_two_mul_totalVariationDist (μ := μ) (ν := ν)
    (g := fun u => (p u - c) / b) (by fun_prop) fun u => by
      rw [abs_div, abs_of_pos hb]; exact div_le_one_of_le₀ (hp₁ u) hb.le
  rw [← tvDist_eq_two_mul_totalVariationDist, integral_div, integral_div, ← sub_div,
    integral_sub (hi μ) (integrable_const c), integral_sub (hi ν) (integrable_const c),
    div_le_iff₀ hb] at h₃
  simp only [integral_const, probReal_univ, one_smul] at h₃
  linarith

/- Two probability laws are at variation distance at most two. -/
private theorem tvDist_le_two : tvDist μ ν ≤ 2 := by
  refine tvDist_le_add.trans_eq ?_
  rw [probReal_univ, probReal_univ]
  norm_num

/- The means of a test with values in `[-1, 1]` differ by at most the variation distance. -/
private theorem abs_sub_le_tvDist {f : X → ℝ} (hf : Measurable f) (hb : ∀ u, |f u| ≤ 1) :
    |(∫ u, f u ∂μ) - ∫ u, f u ∂ν| ≤ tvDist μ ν := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [tvDist_eq_two_mul_totalVariationDist]
    exact integral_sub_integral_le_two_mul_totalVariationDist hf hb
  · rw [tvDist_comm, tvDist_eq_two_mul_totalVariationDist]
    exact integral_sub_integral_le_two_mul_totalVariationDist hf hb

/- One step of a Markov kernel contracts oscillations measured against `2 + β (W x + W y)`, when
the kernel has a geometric drift on `A` and its laws overlap on one sublevel of `W`. -/
private theorem contraction {P : Kernel X X} [IsMarkovKernel P] {A : Set X}
    (hA : ∀ x ∈ A, ∀ᵐ u ∂P x, u ∈ A) {W : X → ℝ} (hW : ∀ u, 0 ≤ W u) {κ L a : ℝ} (hκ : 0 ≤ κ)
    (hκ₁ : κ < 1) (hL : 0 ≤ L) (ha : 0 < a)
    (hd : ∀ x ∈ A, Integrable W (P x) ∧ (∫ u, W u ∂P x) ≤ κ * W x + L)
    (ho : ∀ x ∈ A, ∀ y ∈ A, W x ≤ 4 * (L + 1) / (1 - κ) → W y ≤ 4 * (L + 1) / (1 - κ) →
      tvDist (P x) (P y) ≤ 2 * (1 - a)) :
    ∃ β γ : ℝ, 0 < β ∧ 0 < γ ∧ γ < 1 ∧ ∀ f : X → ℝ, Measurable f → (∀ u, |f u| ≤ 1) →
      ∀ b, 0 < b → (∀ u ∈ A, ∀ v ∈ A, f u - f v ≤ b * (2 + β * (W u + W v))) →
        ∀ x ∈ A, ∀ y ∈ A,
          (∫ u, f u ∂P x) - ∫ u, f u ∂P y ≤ γ * b * (2 + β * (W x + W y)) := by
  have hl : 0 < 2 * L + 1 := by linarith
  have hβ : 0 < a / (2 * L + 1) := div_pos ha hl
  have hβL : 2 * (a / (2 * L + 1)) * L ≤ a := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hl]
    nlinarith
  generalize a / (2 * L + 1) = β at hβ hβL
  let γ := max (1 - β) (max ((1 + κ) / 2) (1 - a / 2))
  have g₁ : 1 - β ≤ γ := le_max_left _ _
  have g₂ : (1 + κ) / 2 ≤ γ := (le_max_left _ _).trans (le_max_right _ _)
  have g₃ : 1 - a / 2 ≤ γ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨β, γ, hβ, by linarith, max_lt (by linarith) (max_lt (by linarith) (by linarith)),
    fun f hf hb b hb₀ h x hx y hy => ?_⟩
  have hi (z : X) : Integrable f (P z) := .of_bound hf.aestronglyMeasurable 1 (.of_forall hb)
  obtain ⟨ix, hx₁⟩ := hd x hx
  obtain ⟨iy, hy₁⟩ := hd y hy
  have key := integral_sub_le (hA x hx) (hA y hy) hf (hi x) (hi y) (ix.const_mul (b * β))
    (iy.const_mul (b * β)) (fun u => mul_nonneg (mul_nonneg hb₀.le hβ.le) (hW u)) hb₀
    fun u hu v hv => (h u hu v hv).trans_eq (by ring)
  rw [integral_const_mul, integral_const_mul] at key
  have hs : tvDist (P x) (P y) + β * (κ * (W x + W y) + 2 * L) ≤
      γ * (2 + β * (W x + W y)) := by
    have hWx := hW x
    have hWy := hW y
    have hs₀ : 0 ≤ β * (W x + W y) := by positivity
    by_cases hc : W x + W y ≤ 4 * (L + 1) / (1 - κ)
    · have := ho x hx y hy (by linarith) (by linarith)
      nlinarith
    · have h₂ := tvDist_le_two (μ := P x) (ν := P y)
      rw [not_le, div_lt_iff₀ (by linarith)] at hc
      have h₃ := mul_lt_mul_of_pos_left hc hβ
      nlinarith
  have h₄ := mul_le_mul_of_nonneg_left hs hb₀.le
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add hx₁ hy₁) (mul_nonneg hb₀.le hβ.le)
  linarith

end Tests

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}

/- Means of a bounded test at time `t` form a bounded test of the starting state, and they compose
along the semigroup. -/
private theorem mean_test (hK : Solves d K) {f : State n m → ℝ} (hf : Measurable f)
    (hb : ∀ u, |f u| ≤ 1) (t : ℝ≥0) : Measurable (fun z => ∫ u, f u ∂K t z) ∧
      (∀ z, |∫ u, f u ∂K t z| ≤ 1) ∧
        ∀ s z, ∫ u, f u ∂K (s + t) z = ∫ y, ∫ u, f u ∂K t y ∂K s z := by
  have := hK.markov
  refine ⟨hf.stronglyMeasurable.integral_kernel.measurable, fun z => ?_, fun s z => ?_⟩
  · simpa using norm_integral_le_of_norm_le_const (μ := K t z) (f := f) (C := 1) (.of_forall hb)
  · rw [hK.add]
    exact Kernel.integral_comp (.of_bound hf.aestronglyMeasurable 1 (.of_forall hb))

/- The variation distance is attained at a test with values in `[-1, 1]`. -/
private theorem exists_test (μ ν : Measure (State n m)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : ∃ f : State n m → ℝ, Measurable f ∧ (∀ u, |f u| ≤ 1) ∧
      tvDist μ ν = (∫ u, f u ∂μ) - ∫ u, f u ∂ν := by
  obtain ⟨f, hf, hb, e⟩ := (isGreatest_integral_sub_integral (μ := μ) (ν := ν)).1
  exact ⟨f, hf, hb, (tvDist_eq_two_mul_totalVariationDist μ ν).trans e⟩

/- Given an invariant probability carried by the interior that integrates the drift function, a
geometric drift and overlap on compact sets give exponential convergence to it in total variation,
with one rate for all interior starting states. -/
theorem harris (hK : Solves d K) (hI : ∀ t, ∀ z ∈ inner n m, K t z (inner n m)ᶜ = 0)
    {W : State n m → ℝ} {T : ℝ≥0} {κ L D : ℝ} (hW : Drift K W T κ L D) (ho : Overlap K)
    {π : Measure (State n m)} [IsProbabilityMeasure π] (hπ : ∀ t, (K t).Invariant π)
    (hπI : π (inner n m) = 1) (hπW : Integrable W π) :
    ∃ α : ℝ, 0 < α ∧ ∀ x ∈ inner n m, ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ≥0, tvDist (K t x) π ≤ C * Real.exp (-α * (t : ℝ)) := by
  have := hK.markov
  have h₁ : 0 < 1 - κ := sub_pos.mpr hW.rate_lt
  have hM : 0 ≤ L / (1 - κ) := div_nonneg hW.const_nonneg h₁.le
  obtain ⟨C, hC, hCi, hCm⟩ := hW.compact (4 * (L / (1 - κ) + 1) / (1 - κ))
  obtain ⟨S, a, ha, hS⟩ := ho C hC hCi
  -- A positive multiple `t₀` of the drift time, at least the overlap time `S`.
  obtain ⟨j, hj⟩ := Archimedean.arch S hW.time_pos
  obtain ⟨t₀, ht₀, hle, hd⟩ : ∃ t₀, 0 < t₀ ∧ S ≤ t₀ ∧ ∀ z ∈ inner n m, Integrable W (K t₀ z) ∧
      (∫ u, W u ∂K t₀ z) ≤ κ * W z + L / (1 - κ) := by
    refine ⟨(j + 1) • T, nsmul_pos hW.time_pos (Nat.succ_ne_zero j),
      hj.trans (by rw [succ_nsmul]; exact le_self_add), fun z hz => ?_⟩
    have h := hW.moment_nsmul hK hI hz (j + 1)
    have hi : Integrable W (K ((j + 1) • T) z) := by
      refine ⟨hW.measurable.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall hW.nonneg)]
      exact h.trans_lt ENNReal.ofReal_lt_top
    have hw := hW.nonneg z
    have hκ := hW.rate_nonneg
    rw [moment, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hW.nonneg),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact ⟨hi, h.trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one hκ hW.rate_lt.le (Nat.succ_ne_zero j)) hw) _)⟩
  -- Later than `S` the laws overlap at least as much.
  have hov : ∀ x ∈ inner n m, ∀ y ∈ inner n m, W x ≤ 4 * (L / (1 - κ) + 1) / (1 - κ) →
      W y ≤ 4 * (L / (1 - κ) + 1) / (1 - κ) → tvDist (K t₀ x) (K t₀ y) ≤ 2 * (1 - a) := by
    intro x hx y hy hWx hWy
    refine le_trans ?_ (hS x (hCm x hx hWx) y (hCm y hy hWy))
    rw [← add_tsub_cancel_of_le hle, hK.add, Kernel.comp_apply, Kernel.comp_apply,
      tvDist_eq_two_mul_totalVariationDist, tvDist_eq_two_mul_totalVariationDist]
    exact mul_le_mul_of_nonneg_left (totalVariationDist_comp_le_self _ _ _) zero_le_two
  obtain ⟨β, γ, hβ, hγ, hγ₁, hc⟩ := contraction (fun x hx => ae_iff.mpr (hI t₀ x hx))
    hW.nonneg hW.rate_nonneg hW.rate_lt hM ha hd hov
  have iter (k : ℕ) {f : State n m → ℝ} (hf : Measurable f) (hb : ∀ u, |f u| ≤ 1) :
      ∀ x ∈ inner n m, ∀ y ∈ inner n m,
        (∫ u, f u ∂K (k • t₀) x) - ∫ u, f u ∂K (k • t₀) y ≤ γ ^ k * (2 + β * (W x + W y)) := by
    induction k with
    | zero =>
      intro x _ y _
      have hx := hW.nonneg x
      have hy := hW.nonneg y
      have : 0 ≤ β * (W x + W y) := by positivity
      rw [zero_smul, hK.zero, Kernel.id_apply, Kernel.id_apply,
        integral_dirac' _ _ hf.stronglyMeasurable, integral_dirac' _ _ hf.stronglyMeasurable]
      linarith [(abs_le.mp (hb x)).2, (abs_le.mp (hb y)).1]
    | succ k ih =>
      intro x hx y hy
      obtain ⟨h₁, h₂, h₃⟩ := mean_test hK hf hb (k • t₀)
      rw [succ_nsmul', h₃, h₃, pow_succ']
      exact hc _ h₁ h₂ _ (pow_pos hγ k) ih x hx y hy
  have ht : (0 : ℝ) < t₀ := NNReal.coe_pos.mpr ht₀
  refine ⟨-Real.log γ / t₀, div_pos (neg_pos.mpr (Real.log_neg hγ hγ₁)) ht, fun x hx => ?_⟩
  have hw : 0 ≤ ∫ z, W z ∂π := integral_nonneg hW.nonneg
  have hx₀ := hW.nonneg x
  refine ⟨(2 + β * (W x + ∫ z, W z ∂π)) / γ, by positivity, fun t => ?_⟩
  let k := ⌊t / t₀⌋₊
  have hk : k • t₀ ≤ t := by
    rw [nsmul_eq_mul]
    exact (le_div_iff₀ ht₀).mp (Nat.floor_le bot_le)
  obtain ⟨f, hf, hb, e⟩ := exists_test (K t x) π
  obtain ⟨g₁, g₂, g₃⟩ := mean_test hK hf hb (t - k • t₀)
  obtain ⟨f₁, f₂, -⟩ := mean_test hK hf hb t
  have hi : Integrable (fun y => ∫ u, f u ∂K t y) π :=
    .of_bound f₁.aestronglyMeasurable 1 (.of_forall f₂)
  have hr : Integrable (fun y => W x + W y) π := (integrable_const _).add hπW
  have hs : Integrable (fun y => 2 + β * (W x + W y)) π :=
    (integrable_const 2).add (hr.const_mul β)
  have hae : ∀ᵐ y ∂π, y ∈ inner n m := (mem_ae_iff_prob_eq_one isOpen_inner.measurableSet).mpr hπI
  have h₂ : tvDist (K t x) π ≤ γ ^ k * (2 + β * (W x + ∫ z, W z ∂π)) := by
    calc tvDist (K t x) π = ∫ y, ((∫ u, f u ∂K t x) - ∫ u, f u ∂K t y) ∂π := by
          rw [e, integral_sub (integrable_const _) hi, integral_invariant (hπ t)
            (.of_bound hf.aestronglyMeasurable 1 (.of_forall hb))]
          simp
      _ ≤ ∫ y, γ ^ k * (2 + β * (W x + W y)) ∂π := by
          refine integral_mono_ae ((integrable_const _).sub hi) (hs.const_mul _)
            (hae.mono fun y hy => ?_)
          have h := iter k g₁ g₂ x hx y hy
          rwa [← g₃, ← g₃, add_tsub_cancel_of_le hk] at h
      _ = _ := by
          rw [integral_const_mul, integral_add (integrable_const 2) (hr.const_mul β),
            integral_const_mul, integral_add (integrable_const _) hπW]
          simp
  have h₃ : γ ^ k ≤ Real.exp (-(-Real.log γ / t₀) * t) / γ := by
    rw [le_div_iff₀ hγ, ← pow_succ, ← Real.exp_log (pow_pos hγ _), Real.log_pow]
    refine Real.exp_le_exp.mpr ?_
    have h₄ : (t : ℝ) / t₀ ≤ (k + 1 : ℕ) := by
      have := (Nat.lt_floor_add_one (t / t₀)).le
      exact_mod_cast this
    have h₅ := mul_le_mul_of_nonpos_right h₄ (Real.log_neg hγ hγ₁).le
    exact h₅.trans_eq (by ring)
  refine h₂.trans ((mul_le_mul_of_nonneg_right h₃ (by positivity)).trans_eq (by ring))

/- If the transition laws from all interior states have a common limit in total variation, then
every invariant law of the interior equals that limit. -/
theorem unique_of_convergence (hK : Solves d K) {π ν : Measure (State n m)}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (hc : ∀ x ∈ inner n m, Tendsto (fun t => tvDist (K t x) π) atTop (𝓝 0))
    (hν : ν (inner n m) = 1) (hi : ∀ t, (K t).Invariant ν) : ν = π := by
  have := hK.markov
  obtain ⟨f, hf, hb, e⟩ := exists_test ν π
  have hae : ∀ᵐ x ∂ν, x ∈ inner n m := (mem_ae_iff_prob_eq_one isOpen_inner.measurableSet).mpr hν
  have hj (t : ℝ≥0) : Integrable (fun x => ∫ u, f u ∂K t x) ν :=
    have h := mean_test hK hf hb t
    .of_bound h.1.aestronglyMeasurable 1 (.of_forall h.2.1)
  have hl : Tendsto (fun t => ∫ x, ((∫ u, f u ∂K t x) - ∫ u, f u ∂π) ∂ν) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
      (.of_forall fun t => ((hj t).sub (integrable_const _)).aestronglyMeasurable)
      (.of_forall fun t => .of_forall fun x => (abs_sub_le_tvDist hf hb).trans tvDist_le_two)
      (integrable_const _)
      (hae.mono fun x hx => squeeze_zero_norm (fun t => abs_sub_le_tvDist hf hb) (hc x hx))
  have h (t : ℝ≥0) : ∫ x, ((∫ u, f u ∂K t x) - ∫ u, f u ∂π) ∂ν = tvDist ν π := by
    rw [integral_sub (hj t) (integrable_const _), integral_invariant (hi t)
      (.of_bound hf.aestronglyMeasurable 1 (.of_forall hb)), e]
    simp
  simp only [h, integral_zero] at hl
  exact tvDist_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hl)

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
