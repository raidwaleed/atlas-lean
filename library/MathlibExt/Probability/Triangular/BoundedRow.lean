/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.Martingale.RealizedQV
import MathlibExt.Probability.PairwiseIndepSLLN
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strong law for bounded row-independent triangular arrays

`bounded_row_fourth_moment_strong_law` bounds the fourth moment of each row sum and
proves almost sure convergence of the row averages to zero.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace MathlibExt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- In the fourth power of U + X, the two odd mixed terms have zero mean.
-- Bound the even mixed term by 6c²U² before taking expectations.
private lemma fourth_moment_add_bounded {U X : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hU : MemLp U ∞ μ) (hX : MemLp X ∞ μ) (hind : IndepFun U X μ)
    (hU₀ : ∫ ω, U ω ∂μ = 0) (hX₀ : ∫ ω, X ω ∂μ = 0) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ c) :
    (∫ ω, (U ω + X ω) ^ 4 ∂μ) ≤
      (∫ ω, U ω ^ 4 ∂μ) + 6 * c ^ 2 * (∫ ω, U ω ^ 2 ∂μ) + c ^ 4 := by
  have hp {f : Ω → ℝ} (hf : MemLp f ∞ μ) (p : ℕ) : Integrable (fun ω => f ω ^ p) μ := by
    apply (integrable_norm_iff (hf.aestronglyMeasurable.pow p)).mp
    simpa only [Pi.pow_apply, norm_pow] using
      (hf.mono_exponent (show (p : ℝ≥0∞) ≤ ∞ from le_top)).integrable_norm_pow'
  have h31 : IndepFun (fun ω => U ω ^ 3) X μ :=
    hind.comp (measurable_id'.pow_const 3) measurable_id'
  have h13 : IndepFun U (fun ω => X ω ^ 3) μ :=
    hind.comp measurable_id' (measurable_id'.pow_const 3)
  have hi31 : Integrable (fun ω => U ω ^ 3 * X ω) μ :=
    h31.integrable_mul (hp hU 3) (hX.integrable le_top)
  have hi13 : Integrable (fun ω => U ω * X ω ^ 3) μ :=
    h13.integrable_mul (hU.integrable le_top) (hp hX 3)
  have hmain := (hp hU 4).fun_add ((hp hU 2).const_mul (6 * c ^ 2))
  have heven := hmain.fun_add (integrable_const (c ^ 4))
  have hodd := (hi31.fun_add hi13).const_mul 4
  calc
    _ ≤ ∫ ω, U ω ^ 4 + 6 * c ^ 2 * U ω ^ 2 + c ^ 4 +
          4 * (U ω ^ 3 * X ω + U ω * X ω ^ 3) ∂μ := by
      apply integral_mono_ae (hp (hU.add hX) 4) (heven.fun_add hodd)
      filter_upwards [hb] with ω hω
      have h2 := sq_le_sq.mpr (hω.trans_eq (abs_of_nonneg hc).symm)
      change (U ω + X ω) ^ 4 ≤ _
      linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (U ω)),
        pow_le_pow_left₀ (sq_nonneg _) h2 2]
    _ = _ := by
      rw [integral_add heven hodd, integral_add hmain (integrable_const _),
        integral_add (hp hU 4) ((hp hU 2).const_mul _), integral_const_mul, integral_const_mul,
        integral_add hi31 hi13,
        h31.integral_fun_mul_eq_mul_integral (hp hU 3).aestronglyMeasurable hX.aestronglyMeasurable,
        h13.integral_fun_mul_eq_mul_integral hU.aestronglyMeasurable (hp hX 3).aestronglyMeasurable]
      simp [hX₀, hU₀]

/-- **Strong law for bounded row-independent triangular arrays.** On a probability space,
let `c ≥ 0` be a common bound. For every `n ≥ 1`, suppose the `n` entries `Y n i`, `i : Fin n`,
are independent measurable real random variables with mean zero and `|Y n i| ≤ c` almost surely.
No independence between rows is required. The sum `S n` of row `n` has fourth moment at most
`3 c⁴ n²` for each positive `n`, and `S n / n` converges almost surely to zero. -/
public theorem bounded_row_fourth_moment_strong_law :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ)
      (Y : (n : ℕ) → Fin n → Ω → ℝ), 0 ≤ c →
      (∀ n : ℕ, 1 ≤ n → iIndepFun (Y n) μ ∧ ∀ i, Measurable (Y n i) ∧ (∫ ω, Y n i ω ∂μ) = 0 ∧
        ∀ᵐ ω ∂μ, |Y n i ω| ≤ c) →
      let S := fun n ω => ∑ i, Y n i ω
      (∀ n : ℕ, 1 ≤ n → (∫ ω, S n ω ^ 4 ∂μ) ≤ 3 * c ^ 4 * (n : ℝ) ^ 2) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n => S n ω / n) atTop (𝓝 0)) := by
  intro Ω _ μ _ c Y hc hY S
  have hrow (n : ℕ) (hn : 1 ≤ n) : Integrable (fun ω => S n ω ^ 4) μ ∧
      (∫ ω, S n ω ^ 4 ∂μ) ≤ 3 * c ^ 4 * (n : ℝ) ^ 2 := by
    obtain ⟨hind, h⟩ := hY n hn
    have hLp (i : Fin n) : MemLp (Y n i) ∞ μ :=
      MemLp.of_bound (h i).1.aestronglyMeasurable c (h i).2.2
    constructor
    · have hS : MemLp (S n) ((4 : ℕ) : ℝ≥0∞) μ :=
        memLp_finsetSum _ fun i _ => (hLp i).mono_exponent le_top
      simpa only [Real.norm_eq_abs, (show Even 4 by decide).pow_abs] using
        hS.integrable_norm_pow'
    have hsum (s : Finset (Fin n)) :
        (∫ ω, (∑ i ∈ s, Y n i) ω ^ 4 ∂μ) ≤ 3 * c ^ 4 * (s.card : ℝ) ^ 2 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        let U := ∑ j ∈ s, Y n j
        have hU : MemLp U ∞ μ := memLp_finsetSum' s fun j _ => hLp j
        have hU₀ : ∫ ω, U ω ∂μ = 0 := by
          simp only [U, Finset.sum_apply,
            integral_finsetSum s (fun j _ => (hLp j).integrable le_top)]
          exact Finset.sum_eq_zero fun j _ => (h j).2.1
        have hU₂ : (∫ ω, U ω ^ 2 ∂μ) ≤ s.card * c ^ 2 := by
          rw [← variance_of_integral_eq_zero hU.aemeasurable hU₀,
            IndepFun.variance_sum (s := s) (X := Y n) (fun j _ => (hLp j).mono_exponent le_top)
              (fun _ _ _ _ hjk => hind.indepFun hjk), ← nsmul_eq_mul]
          refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
          have hb : ∀ᵐ ω ∂μ, Y n j ω ∈ Set.Icc (-c) c :=
            (h j).2.2.mono fun _ hw => abs_le.mp hw
          simpa only [sub_neg_eq_add, add_self_div_two] using
            variance_le_sq_of_bounded hb (h j).1.aemeasurable
        have hu := hind.indepFun_finsetSum_of_notMem (fun j => (h j).1) hi
        rw [Finset.sum_insert hi, add_comm (Y n i), Finset.card_insert_of_notMem hi,
          Nat.cast_add, Nat.cast_one]
        refine (fourth_moment_add_bounded hc hU (hLp i) hu hU₀ (h i).2.1 (h i).2.2).trans ?_
        change (∫ ω, U ω ^ 4 ∂μ) ≤ _ at ih
        linarith only [ih, mul_le_mul_of_nonneg_left hU₂ (sq_nonneg c),
          show 0 ≤ c ^ 4 by positivity]
    simpa only [S, Finset.sum_apply, Finset.card_univ, Fintype.card_fin] using hsum Finset.univ
  refine ⟨fun n hn => (hrow n hn).2, ?_⟩
  apply ae_tendsto_of_ae_eventually_abs_sub_lt (f := fun n ω => S n ω / n)
  intro m
  let ε := 1 / ((m : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  let A := fun n : ℕ => {ω | ε ≤ |S n ω / n|}
  have hfinite : (∑' n, μ (A n)) ≠ ∞ := by
    have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
      (3 * c ^ 4 / ε ^ 4)
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [A, hε.not_ge]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsub : A n ⊆ {ω | (ε * n) ^ 4 ≤ S n ω ^ 4} := by
      intro ω hω
      change ε ≤ |S n ω / n| at hω
      rw [abs_div, abs_of_pos hn', le_div_iff₀ hn'] at hω
      exact (pow_le_pow_left₀ (by positivity) hω 4).trans_eq ((show Even 4 by decide).pow_abs _)
    obtain ⟨hi, h₄⟩ := hrow n hn
    refine (measure_mono hsub).trans ?_
    refine (Probability.Martingale.measure_ge_le_ofReal_integral_div
      (ae_of_all _ fun ω => by positivity) hi (by positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine (div_le_div_of_nonneg_right h₄ (by positivity)).trans_eq ?_
    field_simp
  simpa only [A, Set.mem_ofPred_eq, not_le, sub_zero, ε] using
    ae_eventually_notMem (s := A) (μ := μ) hfinite

end MathlibExt
