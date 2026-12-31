/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.SkeletonDrift.Time
public import Mathlib.Probability.Kernel.Invariance
import MathlibExt.MeasureTheory.OptimalTransport.WassersteinContraction
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Limits of time averages, with possible loss of mass at infinity
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal CompactlySupported

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}

/- The average over the times up to `T` of the expectation of `φ`, from the start `z`. -/
noncomputable def average (K : ℝ≥0 → Kernel (State n m) (State n m)) (z : State n m) (T : ℝ≥0)
    (φ : State n m → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(T : ℝ), ∫ y, φ y ∂K s.toNNReal z

private theorem abs_expect_le (hK : Solves d K) {φ : State n m → ℝ} {C : ℝ} (hC : ∀ y, |φ y| ≤ C)
    (t : ℝ≥0) (z : State n m) : |∫ y, φ y ∂K t z| ≤ C := by
  have := hK.markov t
  have h := norm_integral_le_of_norm_le_const (μ := K t z) (f := φ) (C := C) (.of_forall hC)
  simpa using h

theorem integrable_bounded (hK : Solves d K) {φ : State n m → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ y, |φ y| ≤ C) (t : ℝ≥0) (z : State n m) : Integrable φ (K t z) := by
  have := hK.markov t
  exact .of_bound hφ.aestronglyMeasurable C (.of_forall hC)

theorem intervalIntegrable_bounded (hd : Regular d) (hK : Solves d K) {φ : State n m → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) (z : State n m) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => ∫ y, φ y ∂K s.toNNReal z) volume a b :=
  intervalIntegrable_time hd hK z hφ fun _ _ => abs_expect_le hK hC _ z

theorem average_mono (hd : Regular d) (hK : Solves d K) {φ ψ : State n m → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) {C D : ℝ} (hC : ∀ y, |φ y| ≤ C) (hD : ∀ y, |ψ y| ≤ D)
    (h : ∀ y, φ y ≤ ψ y) (z : State n m) (T : ℝ≥0) : average K z T φ ≤ average K z T ψ :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono T.coe_nonneg
    (intervalIntegrable_bounded hd hK hφ hC z _ _) (intervalIntegrable_bounded hd hK hψ hD z _ _)
    fun _ => integral_mono (integrable_bounded hK hφ hC _ z) (integrable_bounded hK hψ hD _ z) h)
    (inv_nonneg.mpr T.coe_nonneg)

theorem average_add (hd : Regular d) (hK : Solves d K) {φ ψ : State n m → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) {C D : ℝ} (hC : ∀ y, |φ y| ≤ C) (hD : ∀ y, |ψ y| ≤ D)
    (z : State n m) (T : ℝ≥0) :
    average K z T (fun y => φ y + ψ y) = average K z T φ + average K z T ψ := by
  unfold average
  simp only [integral_add (integrable_bounded hK hφ hC _ z) (integrable_bounded hK hψ hD _ z)]
  rw [intervalIntegral.integral_add (intervalIntegrable_bounded hd hK hφ hC z _ _)
    (intervalIntegrable_bounded hd hK hψ hD z _ _), mul_add]

private theorem average_const_mul (φ : State n m → ℝ) (a : ℝ) (z : State n m) (T : ℝ≥0) :
    average K z T (fun y => a * φ y) = a * average K z T φ := by
  unfold average
  simp only [integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem average_const (hK : Solves d K) (a : ℝ) (z : State n m) {T : ℝ≥0} (hT : 0 < T) :
    average K z T (fun _ => a) = a := by
  have hT' : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  have h (s : ℝ) : (∫ _, a ∂K s.toNNReal z) = a := by
    have := hK.markov s.toNNReal
    simp
  simp only [average, h, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

theorem abs_average_le_of_forall {φ : State n m → ℝ} {C : ℝ} (hC₀ : 0 ≤ C) (z : State n m)
    {T : ℝ≥0} (hC : ∀ s ≤ T, |∫ y, φ y ∂K s z| ≤ C) : |average K z T φ| ≤ C := by
  have h : |∫ s in (0 : ℝ)..(T : ℝ), ∫ y, φ y ∂K s.toNNReal z| ≤ C * T := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (T : ℝ)) (C := C)
      (f := fun s : ℝ => ∫ y, φ y ∂K s.toNNReal z) fun s hs => hC _ (by
        rw [uIoc_of_le T.coe_nonneg] at hs
        exact Real.toNNReal_le_iff_le_coe.mpr hs.2)
    simpa using this
  rw [average, abs_mul, abs_of_nonneg (inv_nonneg.mpr T.coe_nonneg)]
  rcases eq_or_lt_of_le T.coe_nonneg with hT | hT
  · simpa [← hT] using hC₀
  · rwa [inv_mul_le_iff₀ hT, mul_comm]

private theorem abs_average_le (hK : Solves d K) {φ : State n m → ℝ} {C : ℝ} (hC : ∀ y, |φ y| ≤ C)
    (z : State n m) (T : ℝ≥0) : |average K z T φ| ≤ C :=
  abs_average_le_of_forall ((abs_nonneg _).trans (hC z)) z fun s _ => abs_expect_le hK hC s z

/- Applying the semigroup moves a long time average only a little. -/
private theorem average_shift (hd : Regular d) (hK : Solves d K) {φ : State n m → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) (z : State n m) {T : ℝ≥0} (hT : 0 < T)
    (t : ℝ≥0) :
    |average K z T (fun y => ∫ w, φ w ∂K t y) - average K z T φ| ≤ 2 * t * C / T := by
  have hT' : (0 : ℝ) < T := hT
  let F (s : ℝ) : ℝ := ∫ y, φ y ∂K s.toNNReal z
  have hF (a b : ℝ) : IntervalIntegrable F volume a b :=
    intervalIntegrable_bounded hd hK hφ hC z a b
  have hb (a b : ℝ) : |∫ s in a..b, F s| ≤ C * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (f := F) fun s _ => abs_expect_le hK hC _ z
  have h₁ : (∫ s in (0 : ℝ)..(T : ℝ), ∫ y, ∫ w, φ w ∂K t y ∂K s.toNNReal z) =
      ∫ s in (0 : ℝ)..(T : ℝ), F (s + t) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le T.coe_nonneg] at hs
    have h₂ : (s + t).toNNReal = s.toNNReal + t := by
      rw [Real.toNNReal_add hs.1 t.coe_nonneg, Real.toNNReal_coe]
    have h₃ := integrable_bounded hK hφ hC (s.toNNReal + t) z
    change _ = ∫ y, φ y ∂K (s + t).toNNReal z
    rw [h₂]
    rw [hK.add] at h₃ ⊢
    exact (Kernel.integral_comp h₃).symm
  have h₂ : (∫ s in (0 : ℝ)..(T : ℝ), F (s + t)) - ∫ s in (0 : ℝ)..(T : ℝ), F s =
      (∫ s in (T : ℝ)..(T + t : ℝ), F s) - ∫ s in (0 : ℝ)..(t : ℝ), F s := by
    rw [intervalIntegral.integral_comp_add_right (fun s => F s) (t : ℝ),
      intervalIntegral.integral_interval_sub_interval_comm (hF _ _) (hF _ _) (hF _ _), zero_add,
      intervalIntegral.integral_symm, intervalIntegral.integral_symm (T : ℝ)]
    ring
  have h₃ : average K z T (fun y => ∫ w, φ w ∂K t y) - average K z T φ =
      (T : ℝ)⁻¹ * ((∫ s in (T : ℝ)..(T + t : ℝ), F s) - ∫ s in (0 : ℝ)..(t : ℝ), F s) := by
    rw [← h₂, mul_sub, average, average, h₁]
  have h₄ := hb T (T + t)
  have h₅ := hb 0 t
  rw [add_sub_cancel_left, abs_of_nonneg t.coe_nonneg] at h₄
  rw [sub_zero, abs_of_nonneg t.coe_nonneg] at h₅
  rw [h₃, abs_mul, abs_of_pos (inv_pos.mpr hT'), inv_mul_le_iff₀ hT', mul_div_cancel₀ _ hT'.ne']
  refine (abs_sub _ _).trans ?_
  linarith

/- Along an ultrafilter, the averages of compactly supported functions converge to the integrals
of a measure of mass at most one. -/
theorem exists_limit_measure (hd : Regular d) (hK : Solves d K) (z : ℕ → State n m)
    (T : ℕ → ℝ≥0) (l : Ultrafilter ℕ) :
    ∃ ν : Measure (State n m), ν.Regular ∧ ν univ ≤ 1 ∧
      ∀ φ : State n m → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun j => average K (z j) (T j) φ) l (𝓝 (∫ y, φ y ∂ν)) := by
  have hb (φ : C_c(State n m, ℝ)) : ∃ C, ∀ y, |φ y| ≤ C :=
    φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hlim (φ : C_c(State n m, ℝ)) :
      ∃ L, Tendsto (fun j => average K (z j) (T j) φ) l (𝓝 L) := by
    obtain ⟨C, hC⟩ := hb φ
    obtain ⟨L, _, hL⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
      (l.map fun j => average K (z j) (T j) φ) (le_principal_iff.mpr
        (mem_map.mpr (univ_mem' fun j => abs_le.mp (abs_average_le hK hC (z j) (T j)))))
    exact ⟨L, hL⟩
  choose Λ hΛ using hlim
  let Λ' : C_c(State n m, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := Λ
      map_add' := fun φ ψ => by
        obtain ⟨C, hC⟩ := hb φ
        obtain ⟨D, hD⟩ := hb ψ
        exact tendsto_nhds_unique (hΛ (φ + ψ)) (((hΛ φ).add (hΛ ψ)).congr fun j =>
          (average_add hd hK φ.continuous.measurable ψ.continuous.measurable hC hD _ _).symm)
      map_smul' := fun a φ => tendsto_nhds_unique (hΛ (a • φ))
        (((hΛ φ).const_mul a).congr fun j => (average_const_mul φ a _ _).symm) }
    fun φ hφ => ge_of_tendsto' (hΛ φ) fun j => mul_nonneg (inv_nonneg.mpr (T j).coe_nonneg)
      (intervalIntegral.integral_nonneg (T j).coe_nonneg fun s _ => integral_nonneg hφ)
  refine ⟨RealRMK.rieszMeasure Λ', inferInstance, ?_, fun φ hφ hc => ?_⟩
  · rw [isOpen_univ.measure_eq_iSup_isCompact]
    refine iSup₂_le fun A _ => iSup_le fun hA => ?_
    obtain ⟨f, h₁, h₂, _, h₄⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hA isOpen_univ (subset_univ A)
    let φ : C_c(State n m, ℝ) := ⟨f, h₂⟩
    refine (RealRMK.rieszMeasure_le_of_eq_one Λ' (f := φ) (fun y => (h₄ y).1) hA h₁).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (le_of_tendsto' (hΛ φ) fun j => ?_)
    refine (abs_le.mp (abs_average_le hK (C := 1) (fun y => ?_) _ _)).2
    exact abs_le.mpr ⟨neg_one_lt_zero.le.trans (h₄ y).1, (h₄ y).2⟩
  · let ψ : C_c(State n m, ℝ) := ⟨⟨φ, hφ⟩, hc⟩
    have h : (∫ y, φ y ∂RealRMK.rieszMeasure Λ') = Λ ψ := RealRMK.integral_rieszMeasure Λ' ψ
    rw [h]
    exact hΛ ψ

/- Cutoffs that equal one on a given compact set and, eventually, at every point. -/
private theorem exists_cutoff {A : Set (State n m)} (hA : IsCompact A) :
    ∃ χ : ℕ → State n m → ℝ, (∀ k, Continuous (χ k) ∧ HasCompactSupport (χ k)) ∧
      (∀ k y, χ k y ∈ Icc (0 : ℝ) 1) ∧ (∀ k, ∀ y ∈ A, χ k y = 1) ∧
        ∀ y, ∀ᶠ k in atTop, χ k y = 1 := by
  choose f h₁ h₂ h₃ h₄ using fun k => exists_continuousMap_one_of_isCompact_subset_isOpen
    (hA.union (isCompact_compactCovering (State n m) k)) isOpen_univ (subset_univ _)
  refine ⟨fun k => f k, fun k => ⟨(f k).continuous, h₂ k⟩, h₄,
    fun k y hy => h₁ k (mem_union_left _ hy), fun y => ?_⟩
  obtain ⟨j, hj⟩ := exists_mem_compactCovering y
  filter_upwards [eventually_ge_atTop j] with k hk
  exact h₁ k (mem_union_right _ (compactCovering_subset _ hk hj))

/- The limit is invariant, although mass may be lost. -/
theorem invariant_limit (hd : Regular d) (hK : Solves d K) (hF : Feller K) {z : ℕ → State n m}
    {T : ℕ → ℝ≥0} (hT₀ : ∀ j, 0 < T j) (hT : Tendsto (fun j => (T j : ℝ)) atTop atTop)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {ν : Measure (State n m)} [IsFiniteMeasure ν]
    [ν.Regular] (hν : ∀ φ : State n m → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun j => average K (z j) (T j) φ) l (𝓝 (∫ y, φ y ∂ν))) (t : ℝ≥0) :
    (K t).Invariant ν := by
  have hKt := hK.markov t
  let P (φ : State n m → ℝ) (y : State n m) : ℝ := ∫ w, φ w ∂K t y
  have hb {φ : State n m → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
      ∃ C, 0 ≤ C ∧ ∀ y, |φ y| ≤ C := by
    obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
    exact ⟨|C|, abs_nonneg C, fun y => (hC y).trans (le_abs_self C)⟩
  have hPc {φ : State n m → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
      Continuous (P φ) := by
    obtain ⟨C, _, hC⟩ := hb hφ hc
    exact hF t (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ C hC)
  have hPb {φ : State n m → ℝ} {C : ℝ} (hC : ∀ y, |φ y| ≤ C) (y : State n m) : |P φ y| ≤ C :=
    abs_expect_le hK hC t y
  have hone {χ : State n m → ℝ} (h : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (y : State n m) : |χ y| ≤ 1 :=
    abs_le.mpr ⟨neg_one_lt_zero.le.trans (h y).1, (h y).2⟩
  /- Nonnegative tests can only lose mass. -/
  have key {φ : State n m → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
      (h₀ : ∀ y, 0 ≤ φ y) : (∫ y, P φ y ∂ν) ≤ ∫ y, φ y ∂ν := by
    obtain ⟨C, hC₀, hC⟩ := hb hφ hc
    obtain ⟨χ, h₁, h₂, _, h₄⟩ := exists_cutoff (n := n) (m := m) isCompact_empty
    have h₅ (k : ℕ) (y : State n m) : |χ k y * P φ y| ≤ C := by
      rw [abs_mul]
      exact (mul_le_mul (hone (h₂ k) y) (hPb hC y) (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
    have hcont (k : ℕ) : Continuous fun y => χ k y * P φ y := (h₁ k).1.mul (hPc hφ hc)
    have hk (k : ℕ) : (∫ y, χ k y * P φ y ∂ν) ≤ ∫ y, φ y ∂ν := by
      have l₁ := hν _ (hcont k) ((h₁ k).2.mul_right)
      have l₂ : Tendsto (fun j => average K (z j) (T j) φ + 2 * t * C / T j) l
          (𝓝 ((∫ y, φ y ∂ν) + 0)) :=
        (hν φ hφ hc).add ((tendsto_const_nhds.div_atTop hT).mono_left hl)
      rw [add_zero] at l₂
      refine le_of_tendsto_of_tendsto' l₁ l₂ fun j => ?_
      have h₆ := (abs_le.mp (average_shift hd hK hφ.measurable hC (z j) (hT₀ j) t)).2
      refine (average_mono hd hK (hcont k).measurable (hPc hφ hc).measurable (h₅ k) (hPb hC)
        (fun y => mul_le_of_le_one_left (integral_nonneg h₀) (h₂ k y).2) _ _).trans ?_
      linarith
    have l₃ : Tendsto (fun k => ∫ y, χ k y * P φ y ∂ν) atTop (𝓝 (∫ y, P φ y ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun k => (hcont k).aestronglyMeasurable) (integrable_const C)
        (fun k => .of_forall (h₅ k)) (.of_forall fun y => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h₄ y] with k hk
      rw [hk, one_mul]
    exact le_of_tendsto' l₃ hk
  /- Since the total masses agree, no test loses mass. -/
  have key₂ {φ : State n m → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
      (∫ y, P φ y ∂ν) ≤ ∫ y, φ y ∂ν := by
    obtain ⟨C, hC₀, hC⟩ := hb hφ hc
    obtain ⟨χ, h₁, h₂, h₃, h₄⟩ := exists_cutoff hc
    have hiφ : Integrable φ ν := hφ.integrable_of_hasCompactSupport hc
    have hiχ (k : ℕ) : Integrable (χ k) ν := (h₁ k).1.integrable_of_hasCompactSupport (h₁ k).2
    have hiP : Integrable (P φ) ν :=
      .of_bound (hPc hφ hc).aestronglyMeasurable C (.of_forall (hPb hC))
    have hiPχ (k : ℕ) : Integrable (P (χ k)) ν :=
      .of_bound (hPc (h₁ k).1 (h₁ k).2).aestronglyMeasurable 1 (.of_forall (hPb (hone (h₂ k))))
    have hk (k : ℕ) : (∫ y, P φ y ∂ν) - (∫ y, φ y ∂ν) ≤
        C * ((∫ y, χ k y ∂ν) - ∫ y, P (χ k) y ∂ν) := by
      have h₅ := key (φ := fun y => φ y + C * χ k y)
        (hφ.add (continuous_const.mul (h₁ k).1)) (hc.add (h₁ k).2.mul_left) fun y => by
          by_cases hy : y ∈ tsupport φ
          · rw [h₃ k y hy]
            linarith [(abs_le.mp (hC y)).1]
          · rw [image_eq_zero_of_notMem_tsupport hy, zero_add]
            exact mul_nonneg hC₀ (h₂ k y).1
      have h₆ (y : State n m) : P (fun y => φ y + C * χ k y) y = P φ y + C * P (χ k) y := by
        change (∫ w, (φ w + C * χ k w) ∂K t y) = _
        rw [integral_add (integrable_bounded hK hφ.measurable hC t y)
          ((integrable_bounded hK (h₁ k).1.measurable (hone (h₂ k)) t y).const_mul C),
          integral_const_mul]
      simp only [h₆] at h₅
      rw [integral_add hiP ((hiPχ k).const_mul C), integral_add hiφ ((hiχ k).const_mul C),
        integral_const_mul, integral_const_mul] at h₅
      linarith
    have l₁ : Tendsto (fun k => ∫ y, χ k y ∂ν) atTop (𝓝 (∫ _, 1 ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun k => (h₁ k).1.aestronglyMeasurable) (integrable_const 1)
        (fun k => .of_forall (hone (h₂ k))) (.of_forall fun y => ?_)
      exact tendsto_const_nhds.congr' ((h₄ y).mono fun k hk => hk.symm)
    have l₂ : Tendsto (fun k => ∫ y, P (χ k) y ∂ν) atTop (𝓝 (∫ _, 1 ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun k => (hPc (h₁ k).1 (h₁ k).2).aestronglyMeasurable) (integrable_const 1)
        (fun k => .of_forall (hPb (hone (h₂ k)))) (.of_forall fun y => ?_)
      have h₅ : Tendsto (fun k => ∫ w, χ k w ∂K t y) atTop (𝓝 (∫ _, 1 ∂K t y)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => 1)
          (fun k => (h₁ k).1.aestronglyMeasurable) (integrable_const 1)
          (fun k => .of_forall (hone (h₂ k))) (.of_forall fun y => ?_)
        exact tendsto_const_nhds.congr' ((h₄ y).mono fun k hk => hk.symm)
      simpa using h₅
    have l₃ := (l₁.sub l₂).const_mul C
    rw [sub_self, mul_zero] at l₃
    linarith [ge_of_tendsto' l₃ hk]
  have heq {φ : State n m → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
      (∫ y, P φ y ∂ν) = ∫ y, φ y ∂ν := by
    refine le_antisymm (key₂ hφ hc) ?_
    have h := key₂ (φ := fun y => -φ y) hφ.neg hc.neg
    have h₁ (y : State n m) : P (fun y => -φ y) y = -P φ y := integral_neg φ
    simp only [h₁, integral_neg] at h
    linarith
  change ν.bind (K t) = ν
  exact Measure.ext_of_integral_eq_on_compactlySupported fun φ =>
    (Measure.integral_bind ν (K t) φ.integrable).trans (heq φ.continuous φ.hasCompactSupport)

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
