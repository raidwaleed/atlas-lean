/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import MathlibExt.Probability.ProbabilityGeneratingFunction

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Moments from generating functions and Laplace–Stieltjes transforms

The probability generating function is `MathlibExt.Probability.pgf`. Its values at zero
and one and its independent-sum rule are already available through `pgf_zero`, `pgf_one`,
and `pgf_add_of_indepFun`. The Laplace–Stieltjes transform is the moment-generating function
at the negated argument. Its normalization at zero is `ProbabilityTheory.mgf_zero`, and its
sum and convex-mixture rules use `IndepFun.mgf_add`, `mgf_add_measure`, and `mgf_smul_measure`.
-/

namespace WantedExt.Probability.QueueingTransformMomentsWanted

open Filter MathlibExt.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section Helpers

private lemma descFactorial_mul_pow_bounded (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ((m.descFactorial k : ℝ) * q ^ (m - k)) ≤ C := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine ⟨(k : ℝ) ^ k, by positivity, fun m => ?_⟩
    by_cases hmk : m ≤ k
    · have h0 : m - k = 0 := Nat.sub_eq_zero_of_le hmk
      rw [h0, pow_zero, mul_one]
      calc (m.descFactorial k : ℝ)
          ≤ (m : ℝ) ^ k := by exact_mod_cast Nat.descFactorial_le_pow m k
        _ ≤ (k : ℝ) ^ k := by gcongr
    · have hpos : m - k ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.lt_of_not_ge hmk)
      rw [zero_pow hpos, mul_zero]
      positivity
  · have hqinv : 1 < q⁻¹ := one_lt_inv₀ hq_pos |>.mpr hq1
    have htend : Tendsto (fun m : ℕ => (m : ℝ) ^ k / q⁻¹ ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt k hqinv
    have hmul_tend : Tendsto (fun m : ℕ => (m : ℝ) ^ k * q ^ m) atTop (𝓝 0) := by
      refine htend.congr fun m => ?_
      rw [div_eq_mul_inv, inv_pow, inv_inv]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmul_tend 1 one_pos)
    refine ⟨max 1 ((N : ℝ) ^ k) / q ^ k, by positivity, fun m => ?_⟩
    have hdf : (m.descFactorial k : ℝ) ≤ (m : ℝ) ^ k := by
      exact_mod_cast Nat.descFactorial_le_pow m k
    by_cases hmk : m < k
    · have h0 : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hmk
      rw [h0, Nat.cast_zero, zero_mul]
      positivity
    · have hkm : k ≤ m := Nat.le_of_not_lt hmk
      have hpow_eq : q ^ (m - k) = q ^ m / q ^ k := by
        rw [eq_div_iff (pow_ne_zero k hq_pos.ne'), ← pow_add, Nat.sub_add_cancel hkm]
      rw [hpow_eq, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hq_pos.le k)
      by_cases hmN : N ≤ m
      · have h1 := hN m hmN
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        calc (m.descFactorial k : ℝ) * q ^ m
            ≤ (m : ℝ) ^ k * q ^ m := mul_le_mul_of_nonneg_right hdf (by positivity)
          _ ≤ 1 := h1.le
          _ ≤ max 1 ((N : ℝ) ^ k) := le_max_left _ _
      · have hm_lt : m ≤ N := (Nat.lt_of_not_ge hmN).le
        have hqm_le : q ^ m ≤ 1 := pow_le_one₀ hq_pos.le hq1.le
        calc (m.descFactorial k : ℝ) * q ^ m
            ≤ (m : ℝ) ^ k * 1 :=
              mul_le_mul hdf hqm_le (by positivity) (by positivity)
          _ = (m : ℝ) ^ k := mul_one _
          _ ≤ (N : ℝ) ^ k := by gcongr
          _ ≤ max 1 ((N : ℝ) ^ k) := le_max_right _ _

private lemma hasDerivAt_descFactorial_pow (m k : ℕ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => (m.descFactorial k : ℝ) * u ^ (m - k))
      ((m.descFactorial (k + 1) : ℝ) * s ^ (m - (k + 1))) s := by
  by_cases hmk : m < k + 1
  · have h0 : m.descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hmk
    rw [h0, Nat.cast_zero, zero_mul]
    by_cases hmk' : m < k
    · have h0' : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hmk'
      simp only [h0', Nat.cast_zero, zero_mul]
      exact hasDerivAt_const s 0
    · have heq : m = k := by omega
      subst heq
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact hasDerivAt_const s _
  · have hkm : k + 1 ≤ m := Nat.le_of_not_lt hmk
    have hpow := (hasDerivAt_pow (m - k) s).const_mul (m.descFactorial k : ℝ)
    convert hpow using 1
    have hsub : m - k - 1 = m - (k + 1) := by omega
    rw [hsub, Nat.descFactorial_succ]
    push_cast [Nat.cast_sub (by omega : k ≤ m)]
    ring

private lemma hasDerivAt_iteratedDeriv_pgf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ) (hX : Measurable X) :
    ∀ k : ℕ, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      iteratedDeriv k (pgf X μ) s =
        ∫ ω, ((X ω).descFactorial k : ℝ) * s ^ (X ω - k) ∂μ ∧
      HasDerivAt (iteratedDeriv k (pgf X μ))
        (∫ ω, ((X ω).descFactorial (k + 1) : ℝ) * s ^ (X ω - (k + 1)) ∂μ) s := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have h0 : iteratedDeriv 0 (pgf X μ) s =
        ∫ ω, ((X ω).descFactorial 0 : ℝ) * s ^ (X ω - 0) ∂μ := by
      simp [iteratedDeriv_zero, pgf]
    refine ⟨h0, ?_⟩
    have heq : iteratedDeriv 0 (pgf X μ) =
        fun u => ∫ ω, ((X ω).descFactorial 0 : ℝ) * u ^ (X ω - 0) ∂μ := by
      ext u; simp [iteratedDeriv_zero, pgf]
    rw [heq]
    let q : ℝ := (1 + s) / 2
    have hq0 : 0 ≤ q := by dsimp only [q]; linarith [hs.1]
    have hq1 : q < 1 := by dsimp only [q]; linarith [hs.2]
    let ε : ℝ := min s ((1 - s) / 2)
    have hε : 0 < ε := lt_min hs.1 (by linarith [hs.2])
    obtain ⟨C, hC0, hC⟩ := descFactorial_mul_pow_bounded 1 hq0 hq1
    have hF_meas : ∀ᶠ u in 𝓝 s, AEStronglyMeasurable
        (fun ω => ((X ω).descFactorial 0 : ℝ) * u ^ (X ω - 0)) μ :=
      Eventually.of_forall fun u =>
        ((measurable_from_nat (f := fun m : ℕ => (m.descFactorial 0 : ℝ) * u ^ (m - 0))).comp
          hX).aestronglyMeasurable
    have hF_int : Integrable (fun ω => ((X ω).descFactorial 0 : ℝ) * s ^ (X ω - 0)) μ := by
      simpa using integrable_pow_of_abs_le_one hX (by rw [abs_of_pos hs.1]; exact hs.2.le)
    have hF'_meas : AEStronglyMeasurable
        (fun ω => ((X ω).descFactorial 1 : ℝ) * s ^ (X ω - 1)) μ :=
      ((measurable_from_nat (f := fun m : ℕ => (m.descFactorial 1 : ℝ) * s ^ (m - 1))).comp
        hX).aestronglyMeasurable
    have hbound : ∀ᵐ ω ∂μ, ∀ u ∈ Metric.ball s ε,
        ‖((X ω).descFactorial 1 : ℝ) * u ^ (X ω - 1)‖ ≤ C :=
      Eventually.of_forall fun ω u hu => by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
        have hu0 : 0 ≤ u := by
          have : ε ≤ s := min_le_left _ _
          linarith
        have huq : u ≤ q := by
          have : ε ≤ (1 - s) / 2 := min_le_right _ _
          dsimp only [q]; linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc ((X ω).descFactorial 1 : ℝ) * u ^ (X ω - 1)
            ≤ ((X ω).descFactorial 1 : ℝ) * q ^ (X ω - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 huq _) (Nat.cast_nonneg _)
          _ ≤ C := hC (X ω)
    have hderiv : ∀ᵐ ω ∂μ, ∀ u ∈ Metric.ball s ε,
        HasDerivAt (fun v => ((X ω).descFactorial 0 : ℝ) * v ^ (X ω - 0))
          (((X ω).descFactorial 1 : ℝ) * u ^ (X ω - 1)) u :=
      Eventually.of_forall fun ω u _ => hasDerivAt_descFactorial_pow (X ω) 0 u
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hε)
      hF_meas hF_int hF'_meas hbound (integrable_const C) hderiv).2
  | succ k ih =>
    intro s hs
    have hev : iteratedDeriv (k + 1) (pgf X μ) =ᶠ[𝓝 s]
        fun u => ∫ ω, ((X ω).descFactorial (k + 1) : ℝ) * u ^ (X ω - (k + 1)) ∂μ := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      rw [iteratedDeriv_succ, (ih u hu).2.deriv]
    refine ⟨hev.self_of_nhds, ?_⟩
    rw [EventuallyEq.hasDerivAt_iff hev]
    let q : ℝ := (1 + s) / 2
    have hq0 : 0 ≤ q := by dsimp only [q]; linarith [hs.1]
    have hq1 : q < 1 := by dsimp only [q]; linarith [hs.2]
    let ε : ℝ := min s ((1 - s) / 2)
    have hε : 0 < ε := lt_min hs.1 (by linarith [hs.2])
    obtain ⟨C, _, hC⟩ := descFactorial_mul_pow_bounded (k + 2) hq0 hq1
    obtain ⟨C₀, _, hC₀⟩ := descFactorial_mul_pow_bounded (k + 1) hs.1.le hs.2
    have hF_meas : ∀ᶠ u in 𝓝 s, AEStronglyMeasurable
        (fun ω => ((X ω).descFactorial (k + 1) : ℝ) * u ^ (X ω - (k + 1))) μ :=
      Eventually.of_forall fun u =>
        ((measurable_from_nat
          (f := fun m : ℕ => (m.descFactorial (k + 1) : ℝ) * u ^ (m - (k + 1)))).comp
          hX).aestronglyMeasurable
    have hF_int : Integrable
        (fun ω => ((X ω).descFactorial (k + 1) : ℝ) * s ^ (X ω - (k + 1))) μ :=
      Integrable.of_bound (hF_meas.self_of_nhds) C₀ <| Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le _))]
        exact hC₀ (X ω)
    have hF'_meas : AEStronglyMeasurable
        (fun ω => ((X ω).descFactorial (k + 2) : ℝ) * s ^ (X ω - (k + 2))) μ :=
      ((measurable_from_nat
        (f := fun m : ℕ => (m.descFactorial (k + 2) : ℝ) * s ^ (m - (k + 2)))).comp
        hX).aestronglyMeasurable
    have hbound : ∀ᵐ ω ∂μ, ∀ u ∈ Metric.ball s ε,
        ‖((X ω).descFactorial (k + 2) : ℝ) * u ^ (X ω - (k + 2))‖ ≤ C :=
      Eventually.of_forall fun ω u hu => by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
        have hu0 : 0 ≤ u := by
          have : ε ≤ s := min_le_left _ _
          linarith
        have huq : u ≤ q := by
          have : ε ≤ (1 - s) / 2 := min_le_right _ _
          dsimp only [q]; linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc ((X ω).descFactorial (k + 2) : ℝ) * u ^ (X ω - (k + 2))
            ≤ ((X ω).descFactorial (k + 2) : ℝ) * q ^ (X ω - (k + 2)) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 huq _) (Nat.cast_nonneg _)
          _ ≤ C := hC (X ω)
    have hderiv : ∀ᵐ ω ∂μ, ∀ u ∈ Metric.ball s ε,
        HasDerivAt (fun v => ((X ω).descFactorial (k + 1) : ℝ) * v ^ (X ω - (k + 1)))
          (((X ω).descFactorial (k + 2) : ℝ) * u ^ (X ω - (k + 2))) u :=
      Eventually.of_forall fun ω u _ => hasDerivAt_descFactorial_pow (X ω) (k + 1) u
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hε)
      hF_meas hF_int hF'_meas hbound (integrable_const C) hderiv).2

private lemma tendsto_nhdsLT_one_of_monotone_seq {F : ℝ → ℝ≥0∞} {L : ℝ≥0∞}
    (hmono : ∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → F s ≤ F t)
    (hle : ∀ s : ℝ, 0 < s → s < 1 → F s ≤ L)
    (hseq : Tendsto (fun n : ℕ => F (1 - 1 / (n + 2 : ℝ))) atTop (𝓝 L)) :
    Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨N, hN⟩ := (tendsto_order.mp hseq).1 a ha |>.exists_forall_of_atTop
    have hlt : 1 - 1 / (N + 2 : ℝ) < 1 := by
      have : (0 : ℝ) < 1 / (N + 2 : ℝ) := by positivity
      linarith
    have hpos : 0 < 1 - 1 / (N + 2 : ℝ) := by
      have : (1 : ℝ) / (N + 2 : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hmem : Set.Ioo (1 - 1 / (N + 2 : ℝ)) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Ioo_mem_nhdsLT hlt
    filter_upwards [hmem] with s hs
    exact lt_of_lt_of_le (hN N le_rfl) (hmono _ _ hpos hs.1.le hs.2)
  · intro b hb
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
    exact lt_of_le_of_lt (hle s hs.1 hs.2) hb

private lemma tendsto_nhdsGT_zero_of_antitone_seq {F : ℝ → ℝ≥0∞} {L : ℝ≥0∞}
    (hanti : ∀ s t : ℝ, 0 < s → s ≤ t → F t ≤ F s)
    (hle : ∀ s : ℝ, 0 < s → F s ≤ L)
    (hseq : Tendsto (fun n : ℕ => F (1 / (n + 1 : ℝ))) atTop (𝓝 L)) :
    Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨N, hN⟩ := (tendsto_order.mp hseq).1 a ha |>.exists_forall_of_atTop
    have hpos : (0 : ℝ) < 1 / (N + 1 : ℝ) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
    exact lt_of_lt_of_le (hN N le_rfl) (hanti s _ hs.1 hs.2.le)
  · intro b hb
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
    exact lt_of_le_of_lt (hle s hs.1) hb

private lemma real_integral_coe_ereal_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} (hg_int : Integrable g μ) (hg_nn : 0 ≤ᵐ[μ] g) :
    ((∫ ω, g ω ∂μ : ℝ) : EReal) = ((∫⁻ ω, ENNReal.ofReal (g ω) ∂μ : ℝ≥0∞) : EReal) := by
  rw [integral_eq_lintegral_of_nonneg_ae hg_nn hg_int.aestronglyMeasurable]
  have hfin : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≠ ⊤ := by
    have hle : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ∫⁻ ω, ‖g ω‖ₑ ∂μ := by
      refine lintegral_mono fun ω => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_abs_self (g ω))
    exact ne_top_of_le_ne_top hg_int.2.ne hle
  exact EReal.coe_ennreal_toReal hfin

private lemma iteratedDeriv_comp_neg (f : ℝ → ℝ) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun u : ℝ => f (-u)) s = (-1 : ℝ) ^ k * iteratedDeriv k f (-s) := by
  induction k generalizing s with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun u : ℝ => f (-u)) =
        fun u => (-1 : ℝ) ^ k * iteratedDeriv k f (-u) := funext ih
    rw [hfun, deriv_const_mul_field']
    dsimp only
    rw [deriv_comp_neg (iteratedDeriv k f) s]
    ring

end Helpers

/-- For a measurable natural-valued random variable, the $k$th interior derivative of its
probability generating function tends from the left at one to the $k$th falling-factorial
moment. For a nonnegative measurable real random variable, the $k$th interior derivative
of its Laplace–Stieltjes transform, multiplied by $(-1)^k$, tends from the right at zero
to its $k$th raw moment. Interior differentiability at every order is included. The limits
are in the extended reals, using the actual real derivatives rather than clipping negative
values. The moments are nonnegative integrals embedded in the extended reals, so an infinite
moment is not assigned a finite derivative at an endpoint.

On the convergence domain $|z| \le 1$, the generating function under a convex mixture of
probability measures is the same convex mixture of the two generating functions. This
models mixture of laws, not selection that can depend on the sampled value.

Source: I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf),
March 26, 2015, §§2.2–2.3, pp. 11–12. The one-sided limits make explicit the endpoint
interpretation, including infinite moments, rather than asserting finite derivatives at
the endpoints. This declaration states the remaining assertions without proving them. -/
public theorem queueing_transform_moment_limits {Ω : Type*} [MeasurableSpace Ω] :
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ), Measurable X → ∀ k : ℕ,
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (iteratedDeriv k (pgf X μ)) s) ∧
      Tendsto (fun s => ((iteratedDeriv k (pgf X μ) s : ℝ) : EReal))
        (𝓝[<] (1 : ℝ)) (𝓝 ((∫⁻ ω, ((X ω).descFactorial k : ℝ≥0∞) ∂μ) : EReal))) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ),
      Measurable X → (∀ᵐ ω ∂μ, 0 ≤ X ω) → ∀ k : ℕ,
      let lst := fun s : ℝ => mgf X μ (-s)
      (∀ s > 0, DifferentiableAt ℝ (iteratedDeriv k lst) s) ∧
      Tendsto (fun s => (((-1 : ℝ) ^ k * iteratedDeriv k lst s : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((∫⁻ ω, (ENNReal.ofReal (X ω)) ^ k ∂μ) : EReal))) ∧
    (∀ (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (X : Ω → ℕ), Measurable X → ∀ (q : ℝ≥0) (z : ℝ), q ≤ 1 → |z| ≤ 1 →
      let r : ℝ≥0 := 1 - q
      pgf X ((q : ℝ≥0∞) • μ + (r : ℝ≥0∞) • ν) z =
        (q : ℝ) * pgf X μ z + (r : ℝ) * pgf X ν z) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: PGF interior differentiability and left limit at `1` to falling-factorial moment
    intro μ _ X hX k
    refine ⟨fun s hs => (hasDerivAt_iteratedDeriv_pgf μ X hX k s hs).2.differentiableAt, ?_⟩
    let F : ℝ → ℝ≥0∞ := fun s =>
      ∫⁻ ω, ENNReal.ofReal (((X ω).descFactorial k : ℝ) * s ^ (X ω - k)) ∂μ
    let L : ℝ≥0∞ := ∫⁻ ω, ((X ω).descFactorial k : ℝ≥0∞) ∂μ
    have hev : (fun s => ((iteratedDeriv k (pgf X μ) s : ℝ) : EReal)) =ᶠ[𝓝[<] (1 : ℝ)]
        fun s => (F s : EReal) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
      rw [(hasDerivAt_iteratedDeriv_pgf μ X hX k s hs).1]
      obtain ⟨C, _, hC⟩ := descFactorial_mul_pow_bounded k hs.1.le hs.2
      have hmeas : AEStronglyMeasurable
          (fun ω => ((X ω).descFactorial k : ℝ) * s ^ (X ω - k)) μ :=
        ((measurable_from_nat
          (f := fun m : ℕ => (m.descFactorial k : ℝ) * s ^ (m - k))).comp
          hX).aestronglyMeasurable
      have hint : Integrable (fun ω => ((X ω).descFactorial k : ℝ) * s ^ (X ω - k)) μ :=
        Integrable.of_bound hmeas C <| Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le _))]
          exact hC (X ω)
      exact real_integral_coe_ereal_eq_lintegral hint <|
        Eventually.of_forall fun ω => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le _)
    rw [tendsto_congr' hev]
    have hF_tend : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 L) := by
      refine tendsto_nhdsLT_one_of_monotone_seq ?_ ?_ ?_
      · intro s t hs0 hst _
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hst _) (Nat.cast_nonneg _)
      · intro s hs0 hs1
        refine lintegral_mono fun ω => ?_
        have hle1 : ((X ω).descFactorial k : ℝ) * s ^ (X ω - k) ≤ ((X ω).descFactorial k : ℝ) := by
          calc ((X ω).descFactorial k : ℝ) * s ^ (X ω - k)
              ≤ ((X ω).descFactorial k : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ hs0.le hs1.le) (Nat.cast_nonneg _)
            _ = ((X ω).descFactorial k : ℝ) := mul_one _
        calc ENNReal.ofReal (((X ω).descFactorial k : ℝ) * s ^ (X ω - k))
            ≤ ENNReal.ofReal ((X ω).descFactorial k : ℝ) := ENNReal.ofReal_le_ofReal hle1
          _ = ((X ω).descFactorial k : ℝ≥0∞) := ENNReal.ofReal_natCast _
      · refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
        · intro n
          exact (ENNReal.measurable_ofReal.comp
            ((measurable_from_nat
              (f := fun m : ℕ => (m.descFactorial k : ℝ) * (1 - 1 / (n + 2 : ℝ)) ^ (m - k))).comp
              hX)).aemeasurable
        · refine Eventually.of_forall fun ω m n hmn => ENNReal.ofReal_le_ofReal ?_
          have hm0 : 0 ≤ 1 - 1 / (m + 2 : ℝ) := by
            have : (1 : ℝ) / (m + 2 : ℝ) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          have hle : 1 - 1 / (m + 2 : ℝ) ≤ 1 - 1 / (n + 2 : ℝ) := by
            have : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / (m + 2 : ℝ) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hmn 2)
            linarith
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hle _) (Nat.cast_nonneg _)
        · refine Eventually.of_forall fun ω => ?_
          have hseq : Tendsto (fun n : ℕ => 1 - 1 / (n + 2 : ℝ)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub
              (tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [sub_zero] at hseq
          have hreal : Tendsto
              (fun n : ℕ => ((X ω).descFactorial k : ℝ) * (1 - 1 / (n + 2 : ℝ)) ^ (X ω - k))
              atTop (𝓝 ((X ω).descFactorial k : ℝ)) := by
            simpa using (tendsto_const_nhds.mul (hseq.pow (X ω - k)))
          have h1 := (ENNReal.continuous_ofReal.tendsto _).comp hreal
          rw [ENNReal.ofReal_natCast] at h1
          exact h1
    exact (continuous_coe_ennreal_ereal.tendsto L).comp hF_tend
  · -- Part 2: Laplace–Stieltjes transform interior differentiability and right limit at `0`
    intro μ _ X hX hX_nn k
    dsimp only
    have hIio_sub : Set.Iio (0 : ℝ) ⊆ interior (integrableExpSet X μ) := by
      refine interior_maximal ?_ isOpen_Iio
      intro t ht
      change Integrable (fun ω => Real.exp (t * X ω)) μ
      refine Integrable.of_bound
        (Real.measurable_exp.comp (hX.const_mul t)).aestronglyMeasurable 1 ?_
      filter_upwards [hX_nn] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht.le hω)
    have hneg_mem : ∀ s > 0, -s ∈ interior (integrableExpSet X μ) := fun s hs =>
      hIio_sub (neg_lt_zero.mpr hs)
    refine ⟨?_, ?_⟩
    · intro s hs
      have hfun : iteratedDeriv k (fun u : ℝ => mgf X μ (-u)) =
          fun u => (-1 : ℝ) ^ k * iteratedDeriv k (mgf X μ) (-u) :=
        funext (iteratedDeriv_comp_neg (mgf X μ) k)
      rw [hfun]
      exact ((differentiableAt_iteratedDeriv_mgf (hneg_mem s hs) k).comp s
        differentiableAt_id.neg).const_mul _
    · let F : ℝ → ℝ≥0∞ := fun s =>
        ∫⁻ ω, ENNReal.ofReal (X ω ^ k * Real.exp (-s * X ω)) ∂μ
      let L : ℝ≥0∞ := ∫⁻ ω, (ENNReal.ofReal (X ω)) ^ k ∂μ
      have hev : (fun s => (((-1 : ℝ) ^ k * iteratedDeriv k (fun u => mgf X μ (-u)) s : ℝ) : EReal))
          =ᶠ[𝓝[>] (0 : ℝ)] fun s => (F s : EReal) := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        rw [iteratedDeriv_comp_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
          iteratedDeriv_mgf (hneg_mem s hs) k]
        have hint : Integrable (fun ω => X ω ^ k * Real.exp (-s * X ω)) μ :=
          integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hneg_mem s hs) k
        have hnn : 0 ≤ᵐ[μ] fun ω => X ω ^ k * Real.exp (-s * X ω) := by
          filter_upwards [hX_nn] with ω hω
          exact mul_nonneg (pow_nonneg hω k) (Real.exp_pos _).le
        exact real_integral_coe_ereal_eq_lintegral hint hnn
      rw [tendsto_congr' hev]
      have hF_tend : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 L) := by
        refine tendsto_nhdsGT_zero_of_antitone_seq ?_ ?_ ?_
        · intro s t _ hst
          refine lintegral_mono_ae ?_
          filter_upwards [hX_nn] with ω hω
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hω k))
          exact Real.exp_le_exp.mpr (by nlinarith)
        · intro s hs
          refine lintegral_mono_ae ?_
          filter_upwards [hX_nn] with ω hω
          rw [← ENNReal.ofReal_pow hω]
          refine ENNReal.ofReal_le_ofReal ?_
          calc X ω ^ k * Real.exp (-s * X ω)
              ≤ X ω ^ k * 1 :=
                mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) (pow_nonneg hω k)
            _ = X ω ^ k := mul_one _
        · refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
          · intro n
            exact (ENNReal.measurable_ofReal.comp
              ((hX.pow_const k).mul (Real.measurable_exp.comp
                (hX.const_mul (-(1 / (n + 1 : ℝ))))))).aemeasurable
          · filter_upwards [hX_nn] with ω hω m n hmn
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hω k))
            have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hmn 1)
            exact Real.exp_le_exp.mpr (by nlinarith)
          · filter_upwards [hX_nn] with ω hω
            have hseq : Tendsto (fun n : ℕ => -(1 / (n + 1 : ℝ)) * X ω) atTop (𝓝 (-0 * X ω)) :=
              ((tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).neg).mul_const (X ω)
            rw [neg_zero, zero_mul] at hseq
            have hreal : Tendsto
                (fun n : ℕ => X ω ^ k * Real.exp (-(1 / (n + 1 : ℝ)) * X ω))
                atTop (𝓝 (X ω ^ k)) := by
              simpa using tendsto_const_nhds.mul ((Real.continuous_exp.tendsto 0).comp hseq)
            rw [← ENNReal.ofReal_pow hω]
            exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
      exact (continuous_coe_ennreal_ereal.tendsto L).comp hF_tend
  · -- Part 3: PGF convex mixture rule on `|z| ≤ 1`
    intro μ ν _ _ X hX q z _ hz
    dsimp only
    have hμ : Integrable (fun ω => z ^ X ω) ((q : ℝ≥0∞) • μ) :=
      (integrable_pow_of_abs_le_one hX hz).smul_measure ENNReal.coe_ne_top
    have hν : Integrable (fun ω => z ^ X ω) (((1 - q : ℝ≥0) : ℝ≥0∞) • ν) :=
      (integrable_pow_of_abs_le_one hX hz).smul_measure ENNReal.coe_ne_top
    rw [pgf_def, integral_add_measure hμ hν, integral_smul_measure, integral_smul_measure,
      ENNReal.coe_toReal, ENNReal.coe_toReal, smul_eq_mul, smul_eq_mul, pgf_def, pgf_def]

end WantedExt.Probability.QueueingTransformMomentsWanted
