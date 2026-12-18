/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.DigitSumDirichletConvolution
public import MathlibExt.NumberTheory.Digits.DigitSumPartialSum
public import MathlibExt.NumberTheory.Digits.TrollopeDelange
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Exact formulas for reciprocal digit sums

This module proves `MetaMathlibExt.digitSum_reciprocal_sums_eq`, giving the exact Abel-summation
identities for $\sum_{n \le x} s_q(n)/n$ and $\sum_{n \le x} (s_q(n) \log n)/n$ in terms of the
Trollope–Delange fluctuation, remainder, and their iterated logarithmic integrals.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Asymptotics Real

section Helpers

open MeasureTheory intervalIntegral

private lemma abel_summation_nat (a : ℕ → ℝ) (φ φ' : ℝ → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) (m : ℝ), HasDerivAt φ (φ' u) u)
    (hφ' : IntervalIntegrable φ' volume 1 (m : ℝ)) :
    IntervalIntegrable (fun u => (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * φ' u) volume 1 (m : ℝ) ∧
      ∫ u in (1 : ℝ)..(m : ℝ), (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * φ' u =
        (∑ n ∈ Finset.Icc 1 m, a n) * φ m - ∑ n ∈ Finset.Icc 1 m, a n * φ n := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hsub1 : Set.uIcc (1 : ℝ) (k : ℝ) ⊆ Set.uIcc (1 : ℝ) ((k + 1 : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le hk1, Set.uIcc_of_le (hk1.trans hkk)]
      exact Set.Icc_subset_Icc_right hkk
    have hsub2 : Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.uIcc (1 : ℝ) ((k + 1 : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le hkk, Set.uIcc_of_le (hk1.trans hkk)]
      exact Set.Icc_subset_Icc_left hk1
    have hφ'1 : IntervalIntegrable φ' volume 1 (k : ℝ) := hφ'.mono_set hsub1
    have hφ'2 : IntervalIntegrable φ' volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := hφ'.mono_set hsub2
    obtain ⟨hint1, heq1⟩ := ih (fun u hu => hderiv u (hsub1 hu)) hφ'1
    let c : ℝ := ∑ n ∈ Finset.Icc 1 k, a n
    have hne_ae : ∀ᵐ u ∂volume, u ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [ae_iff]
      simp
    have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
        (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * φ' u = c * φ' u := by
      filter_upwards [hne_ae] with u hne hu
      rw [Set.uIoc_of_le hkk] at hu
      have hlt : u < (k : ℝ) + 1 := by
        have hle : u ≤ (k : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using hu.2
        have hne' : u ≠ (k : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using hne
        exact lt_of_le_of_ne hle hne'
      have hfl : ⌊u⌋₊ = k := (Nat.floor_eq_iff (by linarith [hu.1, hk1])).2 ⟨hu.1.le, hlt⟩
      simp [c, hfl]
    have hint2 : IntervalIntegrable (fun u => (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * φ' u)
        volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      (hφ'2.const_mul c).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
        (hae.mono fun _ hu h => (hu h).symm))
    have heq2 : ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * φ' u =
        c * (φ ((k + 1 : ℕ) : ℝ) - φ k) := by
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hderiv u (hsub2 hu)) hφ'2]
    refine ⟨hint1.trans hint2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, heq1, heq2]
    have hsum1 : ∑ n ∈ Finset.Icc 1 (k + 1), a n = c + a (k + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hsum2 : ∑ n ∈ Finset.Icc 1 (k + 1), a n * φ n =
        (∑ n ∈ Finset.Icc 1 k, a n * φ n) + a (k + 1) * φ ((k + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hsum1, hsum2]
    ring

private lemma abel_summation (a : ℕ → ℝ) (φ φ' : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x)
    (hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) x, HasDerivAt φ (φ' u) u)
    (hφ' : IntervalIntegrable φ' volume 1 x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * φ n =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * φ x -
        ∫ u in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * φ' u := by
  set N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).2 hx
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hsub1 : Set.uIcc (1 : ℝ) (N : ℝ) ⊆ Set.uIcc (1 : ℝ) x := by
    rw [Set.uIcc_of_le hN1R, Set.uIcc_of_le hx]
    exact Set.Icc_subset_Icc_right hNx
  have hsub2 : Set.uIcc (N : ℝ) x ⊆ Set.uIcc (1 : ℝ) x := by
    rw [Set.uIcc_of_le hNx, Set.uIcc_of_le hx]
    exact Set.Icc_subset_Icc_left hN1R
  have hφ'1 : IntervalIntegrable φ' volume 1 (N : ℝ) := hφ'.mono_set hsub1
  have hφ'2 : IntervalIntegrable φ' volume (N : ℝ) x := hφ'.mono_set hsub2
  obtain ⟨hint1, heq1⟩ := abel_summation_nat a φ φ' N hN1 (fun u hu => hderiv u (hsub1 hu)) hφ'1
  let c : ℝ := ∑ n ∈ Finset.Icc 1 N, a n
  have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (N : ℝ) x →
      (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * φ' u = c * φ' u := by
    filter_upwards with u hu
    rw [Set.uIoc_of_le hNx] at hu
    have hfl : ⌊u⌋₊ = N :=
      (Nat.floor_eq_iff (by linarith [hu.1, hN1R])).2 ⟨hu.1.le, hu.2.trans_lt hxN1⟩
    simp [c, hfl]
  have hint2 : IntervalIntegrable (fun u => (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * φ' u)
      volume (N : ℝ) x :=
    (hφ'2.const_mul c).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
      (hae.mono fun _ hu h => (hu h).symm))
  have heq2 : ∫ u in (N : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * φ' u = c * (φ x - φ N) := by
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hderiv u (hsub2 hu)) hφ'2]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, heq1, heq2]
  change ∑ n ∈ Finset.Icc 1 N, a n * φ n = c * φ x - (c * φ N - _ + c * (φ x - φ N))
  ring

private lemma double_integral_div_eq {f : ℝ → ℝ} {x : ℝ} (hx : 1 ≤ x)
    (hf : IntervalIntegrable f volume 1 x) :
    ∫ u in (1 : ℝ)..x, (∫ v in (1 : ℝ)..u, f v) / u =
      log x * (∫ v in (1 : ℝ)..x, f v) - ∫ v in (1 : ℝ)..x, log v * f v := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (1 : ℝ) x)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hf_int : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 hf
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := isClosed_le continuous_snd continuous_fst |>.measurableSet
  let G : ℝ → ℝ → ℝ := fun u v => S.indicator (fun p => f p.2 / p.1) (u, v)
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (μ.prod μ) :=
      hf_int.aestronglyMeasurable.comp_snd
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => (p.1)⁻¹) (μ.prod μ) :=
      (continuous_fst.measurable.inv).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2 / p.1) (μ.prod μ) := by
      simpa [Pi.mul_def, div_eq_mul_inv] using h1.mul h2
    exact h3.indicator hS_meas
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    refine Integrable.mono' (hf_int.norm.comp_snd μ) hG_meas ?_
    have hμ_ae : ∀ᵐ u ∂μ, (1 : ℝ) < u := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun u hu => hu.1
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ_ae] with p hp
    change ‖S.indicator (fun q : ℝ × ℝ => f q.2 / q.1) p‖ ≤ ‖f p.2‖
    by_cases hmem : p ∈ S
    · rw [Set.indicator_of_mem hmem, norm_div, Real.norm_of_nonneg (show 0 ≤ p.1 by linarith)]
      exact div_le_self (norm_nonneg _) (le_of_lt hp)
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact norm_nonneg _
  have hL : ∫ u in (1 : ℝ)..x, (∫ v in (1 : ℝ)..u, f v) / u = ∫ u, (∫ v, G u v ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hu1 : (1 : ℝ) ≤ u := le_of_lt hu.1
    rw [intervalIntegral.integral_of_le hu1, ← MeasureTheory.integral_div]
    symm
    have hsub : Set.Ioc (1 : ℝ) u ⊆ Set.Ioc (1 : ℝ) x := Set.Ioc_subset_Ioc_right hu.2
    calc ∫ v, G u v ∂μ
        = ∫ v in Set.Ioc (1 : ℝ) x, (Set.Ioc (1 : ℝ) u).indicator (fun v => f v / u) v := by
            refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
            by_cases hvu : v ≤ u
            · have hv' : v ∈ Set.Ioc (1 : ℝ) u := ⟨hv.1, hvu⟩
              simp [G, S, hvu, hv']
            · have hv' : v ∉ Set.Ioc (1 : ℝ) u := fun h => hvu h.2
              simp [G, S, hvu, hv']
      _ = ∫ v in Set.Ioc (1 : ℝ) u, f v / u :=
            setIntegral_indicator measurableSet_Ioc |>.trans (by
              rw [Set.inter_eq_right.2 hsub])
  have hR : ∫ v, (∫ u, G u v ∂μ) ∂μ = ∫ v in (1 : ℝ)..x, (log x - log v) * f v := by
    rw [intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have hv0 : (0 : ℝ) < v := by linarith [hv.1]
    have hx0 : (0 : ℝ) < x := by linarith [hv.2]
    have hsub : Set.Icc v x ⊆ Set.Ioc (1 : ℝ) x := fun u hu => ⟨hv.1.trans_le hu.1, hu.2⟩
    have hinner : ∫ u, G u v ∂μ = ∫ u in Set.Ioc v x, f v / u := by
      calc ∫ u, G u v ∂μ
          = ∫ u in Set.Ioc (1 : ℝ) x, (Set.Icc v x).indicator (fun u => f v / u) u := by
              refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
              by_cases hvu : v ≤ u
              · have hu' : u ∈ Set.Icc v x := ⟨hvu, hu.2⟩
                simp [G, S, hvu, hu']
              · have hu' : u ∉ Set.Icc v x := fun h => hvu h.1
                simp [G, S, hvu, hu']
        _ = ∫ u in Set.Icc v x, f v / u :=
              setIntegral_indicator measurableSet_Icc |>.trans (by
                rw [Set.inter_eq_right.2 hsub])
        _ = ∫ u in Set.Ioc v x, f v / u := integral_Icc_eq_integral_Ioc
    rw [hinner, ← intervalIntegral.integral_of_le hv.2]
    have hdiv : (∫ u in v..x, f v / u) = f v * ∫ u in v..x, u⁻¹ := by
      simp_rw [div_eq_mul_inv]
      exact intervalIntegral.integral_const_mul (f v) _
    rw [hdiv, integral_inv_of_pos hv0 hx0, Real.log_div hx0.ne' hv0.ne', mul_comm]
  rw [hL, MeasureTheory.integral_integral_swap hG_int, hR]
  have hlog_cont : ContinuousOn (fun v : ℝ => log v) (Set.uIcc 1 x) :=
    continuousOn_log.mono fun v hv => by
      rw [Set.uIcc_of_le hx] at hv
      exact ne_of_gt (by linarith [hv.1])
  have hf1 : IntervalIntegrable (fun v => log x * f v) volume 1 x := hf.const_mul (log x)
  have hf2 : IntervalIntegrable (fun v => log v * f v) volume 1 x := hf.continuousOn_mul hlog_cont
  have hsplit : (∫ v in (1 : ℝ)..x, (log x - log v) * f v) =
      ∫ v in (1 : ℝ)..x, (log x * f v - log v * f v) := by
    refine intervalIntegral.integral_congr fun v _ => by ring
  rw [hsplit, intervalIntegral.integral_sub hf1 hf2, intervalIntegral.integral_const_mul]

private lemma trollopeDelangeIntegral_continuous (q : ℕ) :
    Continuous (trollopeDelangeIntegral q) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun t : ℝ => ((⌊(q : ℝ) * t⌋ : ℝ) - q * ⌊t⌋ - ((q : ℝ) - 1) / 2)) volume a b := by
    intro a b
    have hf : Monotone (fun t : ℝ => (⌊t⌋ : ℝ)) := fun _ _ h =>
      Int.cast_le.mpr (Int.floor_le_floor h)
    have hqf : Monotone (fun t : ℝ => (⌊(q : ℝ) * t⌋ : ℝ)) :=
      hf.comp (fun _ _ h => mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q))
    exact ((hqf.intervalIntegrable).sub (hf.intervalIntegrable.const_mul _)).sub
      intervalIntegrable_const
  exact intervalIntegral.continuous_primitive hint 0

private lemma trollopeDelangeSeries_continuousOn_nonneg {q : ℕ} (hq : 2 ≤ q) :
    ContinuousOn (trollopeDelangeSeries q) (Set.Ici 0) := by
  have hbigO := (isBigO_one_iff ℝ).1 (trollopeDelangeIntegral_isBigO_one q hq)
  obtain ⟨C₁, hC₁⟩ := hbigO
  rw [Filter.eventually_map, Filter.eventually_atTop] at hC₁
  obtain ⟨M, hM⟩ := hC₁
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (max 0 M)) := isCompact_Icc
  obtain ⟨C₂, hC₂⟩ := (hcomp.image (trollopeDelangeIntegral_continuous q)).isBounded
    |>.exists_norm_le
  set C : ℝ := max (max C₁ C₂) 0
  have hbound : ∀ y : ℝ, 0 ≤ y → |trollopeDelangeIntegral q y| ≤ C := by
    intro y hy
    by_cases hyM : M ≤ y
    · exact (hM y hyM).trans ((le_max_left C₁ C₂).trans (le_max_left _ _))
    · have hmem : y ∈ Set.Icc (0 : ℝ) (max 0 M) := ⟨hy, le_max_of_le_right (le_of_not_ge hyM)⟩
      have hle : |trollopeDelangeIntegral q y| ≤ C₂ := by
        simpa [Real.norm_eq_abs] using hC₂ _ ⟨y, hmem, rfl⟩
      exact hle.trans ((le_max_right C₁ C₂).trans (le_max_left _ _))
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hsumm : Summable (fun r : ℕ => C / (q : ℝ) ^ r) := by
    have hgeom : Summable (fun r : ℕ => ((q : ℝ)⁻¹) ^ r) :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq1)
    simpa [div_eq_mul_inv, inv_pow] using hgeom.mul_left C
  refine continuousOn_tsum (u := fun r : ℕ => C / (q : ℝ) ^ r) ?_ hsumm ?_
  · intro r
    exact ((trollopeDelangeIntegral_continuous q).comp (continuous_const.mul continuous_id)
      |>.div_const _).continuousOn
  · intro r y hy
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hq0 r)]
    exact div_le_div_of_nonneg_right (hbound _ (mul_nonneg (pow_nonneg hq0.le r) hy))
      (pow_nonneg hq0.le r)

private lemma trollopeDelangeSeries_measurable_comp {q : ℕ} (hq : 2 ≤ q) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ u, 0 ≤ g u) :
    Measurable (fun u => trollopeDelangeSeries q (g u)) := by
  let h : ℝ → ℝ := fun y => trollopeDelangeSeries q (max y 0)
  have hh_cont : Continuous h := by
    refine (trollopeDelangeSeries_continuousOn_nonneg hq).comp_continuous
      (continuous_id.max continuous_const) (fun y => le_max_right y 0)
  have heq : (fun u => trollopeDelangeSeries q (g u)) = fun u => h (g u) := by
    funext u
    simp [h, max_eq_left (hg_nonneg u)]
  rw [heq]
  exact hh_cont.measurable.comp hg_meas

private lemma fluctuation_div_intervalIntegrable {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun u => trollopeDelangeFluctuation q (log u / log q) / u) volume 1 x := by
  have hmeas_t : Measurable (fun u : ℝ => log u / log q) :=
    Real.measurable_log.div_const (log q)
  have hmeas_fl : Measurable (fun u : ℝ => (⌊log u / log q⌋ : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_floor.comp hmeas_t)
  have hmeas_exp1 : Measurable (fun u : ℝ => 1 + (⌊log u / log q⌋ : ℝ) - log u / log q) :=
    (measurable_const.add hmeas_fl).sub hmeas_t
  have hmeas_exp2 : Measurable (fun u : ℝ => log u / log q - (⌊log u / log q⌋ : ℝ) - 1) :=
    (hmeas_t.sub hmeas_fl).sub measurable_const
  have hmeas_rpow2 : Measurable (fun u : ℝ => (q : ℝ) ^ (log u / log q - ⌊log u / log q⌋ - 1)) :=
    measurable_const.pow hmeas_exp2
  have hmeas_ser : Measurable
      (fun u : ℝ => trollopeDelangeSeries q ((q : ℝ) ^ (log u / log q - ⌊log u / log q⌋ - 1))) :=
    trollopeDelangeSeries_measurable_comp hq hmeas_rpow2
      (fun u => Real.rpow_nonneg (Nat.cast_nonneg q) _)
  have hmeas_F : Measurable (fun u : ℝ => trollopeDelangeFluctuation q (log u / log q)) := by
    unfold trollopeDelangeFluctuation
    exact (measurable_const.mul hmeas_exp1).add ((measurable_const.pow hmeas_exp1).mul hmeas_ser)
  have hmeas : Measurable (fun u : ℝ => trollopeDelangeFluctuation q (log u / log q) / u) :=
    hmeas_F.div measurable_id
  obtain ⟨C, hC⟩ := digitSum_reciprocal_fluctuation_sum_le.fluctuation_bddAbove hq
  refine IntervalIntegrable.mono_fun' (g := fun _ => max C 0) intervalIntegrable_const
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with u hu
  rw [Set.uIoc_of_le hx] at hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < u by linarith [hu.1])]
  have hle : |trollopeDelangeFluctuation q (log u / log q)| ≤ max C 0 :=
    (hC ⟨log u / log q, rfl⟩).trans (le_max_left C 0)
  exact (div_le_self (abs_nonneg _) hu.1.le).trans hle

private lemma remainder_div_sq_intervalIntegrable {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun u => digitSumRemainder q u / u ^ 2) volume 1 x := by
  have hmeas_dig : Measurable (fun u : ℝ => ((Nat.digits q ⌊u⌋₊).sum : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℕ => ((Nat.digits q n).sum : ℝ))).comp
      Nat.measurable_floor
  have hmeas_fl : Measurable (fun u : ℝ => (⌊u⌋₊ : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor
  have hmeas_ser : Measurable (fun u : ℝ => trollopeDelangeSeries q (max u 0)) :=
    trollopeDelangeSeries_measurable_comp hq (measurable_id.max measurable_const)
      (fun u => le_max_right u 0)
  have hmeas_rem : Measurable
      (fun u : ℝ => ((1 + (⌊u⌋₊ : ℝ) - u) * ((Nat.digits q ⌊u⌋₊).sum : ℝ) -
        trollopeDelangeSeries q (max u 0)) / u ^ 2) :=
    (((measurable_const.add hmeas_fl).sub measurable_id).mul hmeas_dig |>.sub hmeas_ser).div
      (measurable_id.pow_const 2)
  obtain ⟨C, hC⟩ := digitSum_reciprocal_fluctuation_sum_le.series_bounded hq
  have hint_max : IntervalIntegrable
      (fun u : ℝ => ((1 + (⌊u⌋₊ : ℝ) - u) * ((Nat.digits q ⌊u⌋₊).sum : ℝ) -
        trollopeDelangeSeries q (max u 0)) / u ^ 2) volume 1 x := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => x + max C 0) intervalIntegrable_const
      hmeas_rem.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le hx] at hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    have hu2 : 1 ≤ u ^ 2 := by nlinarith [hu.1]
    have h0 : 0 ≤ 1 + (⌊u⌋₊ : ℝ) - u := by linarith [Nat.lt_floor_add_one u]
    have h1 : 1 + (⌊u⌋₊ : ℝ) - u ≤ 1 := by linarith [Nat.floor_le hu0]
    have hdig0 : 0 ≤ ((Nat.digits q ⌊u⌋₊).sum : ℝ) := by positivity
    have hdig : ((Nat.digits q ⌊u⌋₊).sum : ℝ) ≤ x := by
      have hle1 : ((Nat.digits q ⌊u⌋₊).sum : ℝ) ≤ (⌊u⌋₊ : ℝ) := by
        exact_mod_cast Nat.digit_sum_le q ⌊u⌋₊
      exact hle1.trans ((Nat.floor_le hu0).trans hu.2)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < u ^ 2)]
    refine (div_le_self (abs_nonneg _) hu2).trans ?_
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg hdig0]
    exact add_le_add ((mul_le_of_le_one_left hdig0 h1).trans hdig)
      ((hC _).trans (le_max_left C 0))
  refine hint_max.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 ?_)
  filter_upwards with u hu
  rw [Set.uIoc_of_le hx] at hu
  simp [digitSumRemainder, max_eq_left (by linarith [hu.1] : (0 : ℝ) ≤ u)]

private lemma integral_log_div_self {x : ℝ} (hx : 1 ≤ x) :
    ∫ u in (1 : ℝ)..x, log u / u = log x ^ 2 / 2 := by
  have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun t : ℝ => log t ^ 2 / 2) (log u / u) u := by
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have h1 := ((Real.hasDerivAt_log hu0).pow 2).div_const 2
    convert h1 using 1
    simp [div_eq_mul_inv]
    ring
  have hcont : ContinuousOn (fun u : ℝ => log u / u) (Set.uIcc 1 x) := by
    refine ContinuousOn.div (continuousOn_log.mono fun u hu => ?_) continuousOn_id (fun u hu => ?_)
    · rw [Set.uIcc_of_le hx] at hu; exact ne_of_gt (by linarith [hu.1])
    · rw [Set.uIcc_of_le hx] at hu; exact ne_of_gt (by linarith [hu.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp

private lemma integral_log_sq_div_self {x : ℝ} (hx : 1 ≤ x) :
    ∫ u in (1 : ℝ)..x, log u ^ 2 / u = log x ^ 3 / 3 := by
  have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun t : ℝ => log t ^ 3 / 3) (log u ^ 2 / u) u := by
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have h1 := ((Real.hasDerivAt_log hu0).pow 3).div_const 3
    convert h1 using 1
    simp [div_eq_mul_inv]
    ring
  have hcont : ContinuousOn (fun u : ℝ => log u ^ 2 / u) (Set.uIcc 1 x) := by
    refine ContinuousOn.div ((continuousOn_log.mono fun u hu => ?_).pow 2)
      continuousOn_id (fun u hu => ?_)
    · rw [Set.uIcc_of_le hx] at hu; exact ne_of_gt (by linarith [hu.1])
    · rw [Set.uIcc_of_le hx] at hu; exact ne_of_gt (by linarith [hu.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp

end Helpers

/-- **Exact formulas for the reciprocal digit sums.** Let $q \ge 2$ be an integer and let $s_q(n)$
denote the sum of the base-$q$ digits of $n$. Let $F$ be the Trollope–Delange fluctuation and $J$
the remainder of the Trollope–Delange formula in base $q$, and for real $x$ put
$G(x) = \int_1^x F(\log u / \log q) \, du / u$, $H(x) = \int_1^x G(u) \, du / u$,
$K(x) = \int_1^x J(u) \, du / u^2$ and $L(x) = \int_1^x K(u) \, du / u$. Then for every real
number $x \ge 1$,
$$\sum_{n=1}^{\lfloor x \rfloor} \frac{s_q(n)}{n} = \frac{(q - 1) \log^2 x}{4 \log q} +
\frac{(q - 1) \log x}{2 \log q} + F\left(\frac{\log x}{\log q}\right) + G(x) + \frac{J(x)}{x} +
K(x)$$
and
$$\sum_{n=1}^{\lfloor x \rfloor} \frac{s_q(n) \log n}{n} = \frac{(q - 1) \log^3 x}{6 \log q} +
\frac{(q - 1) \log^2 x}{4 \log q} + \log x \cdot F\left(\frac{\log x}{\log q}\right) +
(\log x - 1) \, G(x) - H(x) + \frac{J(x) \log x}{x} + (\log x - 1) \, K(x) - L(x).$$

Source: Ka Lun Wong and Erdenebileg Erdenebat, *Asymptotics of Partial Sums of Dirichlet
Convolutions of Digital Sum Functions in Arbitrary Bases*, INTEGERS 26 (2026), Article A43,
Lemma 1 (`integers-2026-A43-lem-1`), equations (4) and (5). -/
public theorem digitSum_reciprocal_sums_eq (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ) / n =
        ((q : ℝ) - 1) * log x ^ 2 / (4 * log q) + ((q : ℝ) - 1) * log x / (2 * log q) +
          trollopeDelangeFluctuation q (log x / log q) + digitSumFluctuationIntegral q x +
          digitSumRemainder q x / x + digitSumRemainderIntegral q x ∧
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ) * log n / n =
        ((q : ℝ) - 1) * log x ^ 3 / (6 * log q) + ((q : ℝ) - 1) * log x ^ 2 / (4 * log q) +
          log x * trollopeDelangeFluctuation q (log x / log q) +
          (log x - 1) * digitSumFluctuationIntegral q x -
          digitSumFluctuationDoubleIntegral q x + digitSumRemainder q x * log x / x +
          (log x - 1) * digitSumRemainderIntegral q x - digitSumRemainderDoubleIntegral q x := by
  have hx0 : x ≠ 0 := by linarith
  let a : ℕ → ℝ := fun n => ((Nat.digits q n).sum : ℝ)
  let c : ℝ := ((q : ℝ) - 1) / (2 * log q)
  have hS : ∀ u : ℝ, 1 ≤ u →
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n =
        c * u * log u + u * trollopeDelangeFluctuation q (log u / log q) +
          digitSumRemainder q u := by
    intro u hu
    have h := digitSum_partialSum_trollopeDelange q hq u hu
    simp only [a, c, digitSumRemainder]
    linarith
  have hintF := fluctuation_div_intervalIntegrable hq hx
  have hintJ := remainder_div_sq_intervalIntegrable hq hx
  have hlog_cont : ContinuousOn (fun u : ℝ => log u) (Set.uIcc 1 x) :=
    continuousOn_log.mono fun u hu => by
      rw [Set.uIcc_of_le hx] at hu; exact ne_of_gt (by linarith [hu.1])
  have hinv_cont : ContinuousOn (fun u : ℝ => u⁻¹) (Set.uIcc 1 x) :=
    continuousOn_inv₀.mono fun u hu => by
      rw [Set.uIcc_of_le hx] at hu; exact ne_of_gt (by linarith [hu.1])
  have hint_log_div : IntervalIntegrable (fun u : ℝ => log u / u) MeasureTheory.volume 1 x := by
    simpa [Pi.mul_def, div_eq_mul_inv] using (hlog_cont.mul hinv_cont).intervalIntegrable
  have hint_log2_div :
      IntervalIntegrable (fun u : ℝ => log u ^ 2 / u) MeasureTheory.volume 1 x := by
    simpa [Pi.mul_def, Pi.pow_def, div_eq_mul_inv] using
      ((hlog_cont.pow 2).mul hinv_cont).intervalIntegrable
  constructor
  · have hderiv1 : ∀ u ∈ Set.uIcc (1 : ℝ) x, HasDerivAt (fun t : ℝ => t⁻¹) (-(u ^ 2)⁻¹) u := by
      intro u hu
      rw [Set.uIcc_of_le hx] at hu
      exact hasDerivAt_inv (by linarith [hu.1])
    have hφ'1 : IntervalIntegrable (fun u : ℝ => -(u ^ 2)⁻¹) MeasureTheory.volume 1 x :=
      ((hinv_cont.pow 2).neg).congr (fun u _ => by simp [inv_pow]) |>.intervalIntegrable
    have habel1 := abel_summation a (fun t : ℝ => t⁻¹) (fun u : ℝ => -(u ^ 2)⁻¹) hx hderiv1 hφ'1
    have hcongr1 :
        ∫ u in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * -(u ^ 2)⁻¹ =
          -(∫ u in (1 : ℝ)..x,
            (c * (log u / u) + trollopeDelangeFluctuation q (log u / log q) / u +
              digitSumRemainder q u / u ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hx] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      rw [hS u hu.1]
      field_simp
    have hsplit1 :
        ∫ u in (1 : ℝ)..x,
            (c * (log u / u) + trollopeDelangeFluctuation q (log u / log q) / u +
              digitSumRemainder q u / u ^ 2) =
          c * (log x ^ 2 / 2) + digitSumFluctuationIntegral q x +
            digitSumRemainderIntegral q x := by
      rw [intervalIntegral.integral_add ((hint_log_div.const_mul c).add hintF) hintJ,
        intervalIntegral.integral_add (hint_log_div.const_mul c) hintF,
        intervalIntegral.integral_const_mul, integral_log_div_self hx]
      rfl
    have hlhs : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ) / n =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (n : ℝ)⁻¹ := by
      simp [a, div_eq_mul_inv]
    rw [hlhs, habel1, hcongr1, hsplit1, hS x hx]
    have hqlog : log (q : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < q by omega))).ne'
    dsimp only [c]
    field_simp
    ring
  · have hderiv2 : ∀ u ∈ Set.uIcc (1 : ℝ) x,
        HasDerivAt (fun t : ℝ => log t / t) ((1 - log u) / u ^ 2) u := by
      intro u hu
      rw [Set.uIcc_of_le hx] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have h1 : HasDerivAt (fun t : ℝ => log t / t) ((u⁻¹ * u - log u * 1) / u ^ 2) u :=
        (Real.hasDerivAt_log hu0).div (hasDerivAt_id u) hu0
      convert h1 using 1
      field_simp
    have hφ'2 : IntervalIntegrable (fun u : ℝ => (1 - log u) / u ^ 2) MeasureTheory.volume 1 x := by
      have hcont : ContinuousOn (fun u : ℝ => (1 - log u) / u ^ 2) (Set.uIcc 1 x) :=
        (continuousOn_const.sub hlog_cont).div (continuousOn_id.pow 2) fun u hu => by
          rw [Set.uIcc_of_le hx] at hu
          have hu_pos : (0 : ℝ) < u := by linarith [hu.1]
          positivity
      exact hcont.intervalIntegrable
    have habel2 := abel_summation a (fun t : ℝ => log t / t)
      (fun u : ℝ => (1 - log u) / u ^ 2) hx hderiv2 hφ'2
    have hcongr2 :
        ∫ u in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * ((1 - log u) / u ^ 2) =
          ∫ u in (1 : ℝ)..x,
            ((c * (log u / u) - c * (log u ^ 2 / u)) +
              (trollopeDelangeFluctuation q (log u / log q) / u -
                log u * (trollopeDelangeFluctuation q (log u / log q) / u)) +
              (digitSumRemainder q u / u ^ 2 - log u * (digitSumRemainder q u / u ^ 2))) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hx] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      rw [hS u hu.1]
      field_simp
    have hint_logF : IntervalIntegrable
        (fun u => log u * (trollopeDelangeFluctuation q (log u / log q) / u))
        MeasureTheory.volume 1 x := hintF.continuousOn_mul hlog_cont
    have hint_logJ : IntervalIntegrable
        (fun u => log u * (digitSumRemainder q u / u ^ 2))
        MeasureTheory.volume 1 x := hintJ.continuousOn_mul hlog_cont
    have hsplit2 :
        ∫ u in (1 : ℝ)..x,
            ((c * (log u / u) - c * (log u ^ 2 / u)) +
              (trollopeDelangeFluctuation q (log u / log q) / u -
                log u * (trollopeDelangeFluctuation q (log u / log q) / u)) +
              (digitSumRemainder q u / u ^ 2 - log u * (digitSumRemainder q u / u ^ 2))) =
          (c * (log x ^ 2 / 2) - c * (log x ^ 3 / 3)) +
            (digitSumFluctuationIntegral q x -
              ∫ u in (1 : ℝ)..x, log u * (trollopeDelangeFluctuation q (log u / log q) / u)) +
            (digitSumRemainderIntegral q x -
              ∫ u in (1 : ℝ)..x, log u * (digitSumRemainder q u / u ^ 2)) := by
      have h1 := (hint_log_div.const_mul c).sub (hint_log2_div.const_mul c)
      have h2 := hintF.sub hint_logF
      have h3 := hintJ.sub hint_logJ
      rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_sub (hint_log_div.const_mul c) (hint_log2_div.const_mul c),
        intervalIntegral.integral_sub hintF hint_logF,
        intervalIntegral.integral_sub hintJ hint_logJ,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_log_div_self hx, integral_log_sq_div_self hx]
      rfl
    have hfubF : digitSumFluctuationDoubleIntegral q x =
        log x * digitSumFluctuationIntegral q x -
          ∫ u in (1 : ℝ)..x, log u * (trollopeDelangeFluctuation q (log u / log q) / u) :=
      double_integral_div_eq hx hintF
    have hfubJ : digitSumRemainderDoubleIntegral q x =
        log x * digitSumRemainderIntegral q x -
          ∫ u in (1 : ℝ)..x, log u * (digitSumRemainder q u / u ^ 2) :=
      double_integral_div_eq hx hintJ
    have hlhs : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits q n).sum : ℝ) * log n / n =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (log n / n) := by
      simp [a, mul_div_assoc]
    rw [hlhs, habel2, hcongr2, hsplit2, hS x hx]
    have hqlog : log (q : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < q by omega))).ne'
    have hlogF_eq :
        ∫ u in (1 : ℝ)..x, log u * (trollopeDelangeFluctuation q (log u / log q) / u) =
          log x * digitSumFluctuationIntegral q x - digitSumFluctuationDoubleIntegral q x := by
      linarith
    have hlogJ_eq :
        ∫ u in (1 : ℝ)..x, log u * (digitSumRemainder q u / u ^ 2) =
          log x * digitSumRemainderIntegral q x - digitSumRemainderDoubleIntegral q x := by
      linarith
    rw [hlogF_eq, hlogJ_eq]
    dsimp only [c]
    field_simp
    ring

end

end MetaMathlibExt
