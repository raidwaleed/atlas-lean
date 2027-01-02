/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spherical Hausdorff nullity for local integrals

Lebesgue differentiation gives a volume-null exceptional set. For each positive threshold,
cover the corresponding level set inside an open set of small mass for the measure with
density `|f|`.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace MathlibExt

variable {n : ℕ} {s : ℝ}

private lemma scaled_ball_ae_zero (hsn : s < n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hi : LocallyIntegrable (fun y ↦ |f y|) volume) :
    ∀ᵐ x ∂volume, Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal ((∫ y in ball x r, |f y|) / r ^ s)) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hi 0] with x hx
  have havg := hx (l := 𝓝[>] (0 : ℝ)) (fun _ ↦ x) id tendsto_id (by simp)
  have hp : Tendsto (fun r : ℝ ↦ r ^ ((n : ℝ) - s)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (sub_pos.mpr hsn)
  let C := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have ht := (hp.mul_const C).mul havg
  rw [zero_mul, zero_mul] at ht
  rw [← ENNReal.ofReal_zero]
  apply ENNReal.tendsto_ofReal
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (Real.rpow_nonneg hr.le _)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have h := hi.integrableOn_isCompact (isCompact_closedBall x r)
    refine (div_le_div_of_nonneg_right (setIntegral_mono_set h (Eventually.of_forall fun _ ↦
      abs_nonneg _) (Eventually.of_forall fun _ hy ↦ ball_subset_closedBall hy))
      (Real.rpow_nonneg hr.le s)).trans_eq ?_
    rw [← measure_smul_setAverage _ measure_closedBall_lt_top.ne, smul_eq_mul,
      Measure.addHaar_real_closedBall volume x hr.le, finrank_euclideanSpace_fin,
      Real.rpow_sub hr, Real.rpow_natCast]
    dsimp only [id, C]
    ring

-- An injection avoids repeating any ball, even when the family is finite or empty.
private lemma enumerate_balls {V ι : Type*} [MetricSpace V] [Zero V] [Countable ι]
    (hs : 0 < s) {ε δ : ℝ} (hδ : 0 < δ) {E : Set V} (c : ι → V) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ δ) (hc : E ⊆ ⋃ i, ball (c i) (r i))
    (hcst : (∑' i, ENNReal.ofReal ((r i) ^ s)) < ENNReal.ofReal ε) :
    ∃ (c : ℕ → V) (r : ℕ → ℝ), (∀ j, 0 ≤ r j ∧ r j ≤ δ) ∧
      E ⊆ ⋃ j, ball (c j) (r j) ∧ (∑' j, ENNReal.ofReal ((r j) ^ s)) < ENNReal.ofReal ε := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  refine ⟨Function.extend e c 0, Function.extend e r 0, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [he.extend_apply]
      exact hr i
    · rw [Function.extend_apply' _ _ _ hj]
      exact ⟨le_rfl, hδ.le⟩
  · refine hc.trans (iUnion_subset fun i ↦ subset_iUnion_of_subset (e i) ?_)
    rw [he.extend_apply, he.extend_apply]
  · refine lt_of_eq_of_lt (Eq.trans ?_
      (tsum_extend_zero he (fun i ↦ ENNReal.ofReal (r i ^ s)))) hcst
    refine tsum_congr fun j ↦ ?_
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [he.extend_apply, he.extend_apply]
    · simp only [Function.extend_apply' _ _ _ hj, Pi.zero_apply, Real.zero_rpow hs.ne',
        ENNReal.ofReal_zero]

-- The original balls are disjoint; only the enlarged balls need to cover the level set.
private lemma spherical_level_cover {V : Type*} [MetricSpace V] [MeasurableSpace V]
    [BorelSpace V] [TopologicalSpace.SeparableSpace V] {μ : Measure V} [μ.OuterRegular]
    {A : Set V} (hA : μ A = 0) {δ a : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ A, ∃ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (r ^ s) ≤ ENNReal.ofReal a * μ (ball x r))
    {b : ℝ≥0∞} (hb : 0 < b) :
    ∃ (u : Set V) (r : V → ℝ), u.Countable ∧ (∀ x ∈ u, 0 < r x ∧ r x ≤ δ) ∧
      A ⊆ ⋃ x ∈ u, ball x (r x) ∧
      (∑' x : u, ENNReal.ofReal (r x ^ s)) ≤ ENNReal.ofReal (5 ^ s * a) * b := by
  classical
  obtain ⟨U, hAU, hU, hμ⟩ := A.exists_isOpen_lt_of_lt (μ := μ) b (hA ▸ hb)
  have ex (x) (hx : x ∈ A) : ∃ r, 0 < r ∧ r ≤ δ / 5 ∧ ball x r ⊆ U ∧
      ENNReal.ofReal (r ^ s) ≤ ENNReal.ofReal a * μ (ball x r) := by
    obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hAU hx))
    obtain ⟨r, hr, hr'⟩ := ((h x hx).and_eventually
      (Ioo_mem_nhdsGT (lt_min (by positivity : 0 < δ / 5) hd))).exists
    exact ⟨r, hr'.1, (hr'.2.trans_le (min_le_left _ _)).le,
      (ball_subset_ball (hr'.2.trans_le (min_le_right _ _)).le).trans hdU, hr⟩
  choose! r hr using ex
  obtain ⟨u, hu, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    A id r (δ / 5) (fun x hx ↦ (hr x hx).2.1) 5 (by norm_num)
  have hcount := hd.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun x hx ↦ ⟨x, mem_ball_self (hr x (hu hx)).1⟩)
  refine ⟨u, fun x ↦ 5 * r x, hcount, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨mul_pos (by norm_num) (hr x (hu hx)).1, by linarith [(hr x (hu hx)).2.1]⟩
  · intro x hx
    obtain ⟨y, hy, hsub⟩ := hc x hx
    exact mem_iUnion₂.mpr ⟨y, hy, hsub (mem_ball_self (hr x hx).1)⟩
  · have hmass : (∑' x : u, μ (ball x (r x))) ≤ b := by
      rw [← measure_biUnion (f := fun x ↦ ball x (r x)) hcount hd (fun _ _ ↦ measurableSet_ball)]
      exact (measure_mono (iUnion₂_subset fun x hx ↦ (hr x (hu hx)).2.2.1)).trans hμ.le
    refine le_trans ?_ (mul_le_mul_right hmass (ENNReal.ofReal (5 ^ s * a)))
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x ↦ ?_
    rw [Real.mul_rpow (by norm_num) (hr x (hu x.property)).1.le,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact mul_le_mul_right (hr x (hu x.property)).2.2.2 _

/-- Let `0 < s < n` and let `f : ℝⁿ → ℝ` be Lebesgue measurable with finite integral of
`|f|` on every compact set. The points where the upper limit of the integral of `|f|` over
`B(x,r)` divided by `r ^ s` is positive as `r` decreases to zero form a spherical Hausdorff
null set of exponent `s`. For any positive `ε` and `δ`, countably many open Euclidean balls
of radii at most `δ` cover this set with sum of the `s`-powers of their radii below `ε`.
Radius zero represents an unused index and contributes neither points nor cost. -/
public theorem spherical_exceptional_null (n : ℕ) (s : ℝ) (hs : 0 < s) (hsn : s < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : AEMeasurable f volume)
    (hK : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      (∫⁻ y in K, ENNReal.ofReal |f y|) < ⊤) :
    let E := {x | 0 < limsup (fun r : ℝ ↦
      ENNReal.ofReal ((∫ y in ball x r, |f y|) / r ^ s)) (𝓝[>] 0)}
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ (c : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ), (∀ j, 0 ≤ r j ∧ r j ≤ δ) ∧
        E ⊆ ⋃ j, ball (c j) (r j) ∧ (∑' j, ENNReal.ofReal ((r j) ^ s)) < ENNReal.ofReal ε := by
  classical
  intro E ε δ hε hδ
  let V := EuclideanSpace ℝ (Fin n)
  let L (x : V) := limsup (fun r : ℝ ↦ ENNReal.ofReal ((∫ y in ball x r, |f y|) / r ^ s))
    (𝓝[>] 0)
  have hi : LocallyIntegrable (fun y ↦ |f y|) volume := by
    refine locallyIntegrable_iff.mpr fun K h ↦ ⟨?_, ?_⟩
    · simpa only [Real.norm_eq_abs] using hf.norm.aestronglyMeasurable.restrict (s := K)
    · exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ abs_nonneg _)).mpr (hK K h)
  have hE : volume E = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [scaled_ball_ae_zero (f := f) hsn hi] with x hx
    exact not_lt.mpr hx.limsup_eq.le
  -- Finiteness on compacts gives outer regularity without a global integrability assumption.
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal |f x|)
  have : IsFiniteMeasureOnCompacts μ := by
    refine ⟨fun K h ↦ ?_⟩
    rw [show μ K = _ from withDensity_apply _ h.measurableSet]
    exact hK K h
  have hμ : μ E = 0 := withDensity_absolutelyContinuous _ _ hE
  let A (i : ℕ) := {x | ENNReal.ofReal (1 / ((i : ℝ) + 1)) < L x}
  have levels : E = ⋃ i, A i := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨a, ha, hal⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (show 0 < L x from hx)
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp ha))
      refine ⟨i, lt_trans ?_ hal⟩
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hi
    · rintro ⟨i, hi⟩
      exact lt_trans (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / ((i : ℝ) + 1))) hi
  -- Each threshold contributes the reciprocal threshold times the dilation factor.
  let w (i : ℕ) := ENNReal.ofReal (5 ^ s * ((i : ℝ) + 1))
  obtain ⟨b, hb, hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable
    (ENNReal.ofReal_pos.mpr hε).ne' w (fun _ ↦ ENNReal.ofReal_ne_top)
  have cover (i : ℕ) : ∃ (u : Set V) (r : V → ℝ), u.Countable ∧
      (∀ x ∈ u, 0 < r x ∧ r x ≤ δ) ∧ A i ⊆ ⋃ x ∈ u, ball x (r x) ∧
      (∑' x : u, ENNReal.ofReal (r x ^ s)) ≤ w i * b i := by
    have hA : μ (A i) = 0 := measure_mono_null (levels ▸ subset_iUnion A i) hμ
    refine spherical_level_cover (s := s) hA hδ (a := (i : ℝ) + 1) ?_ (ENNReal.coe_pos.mpr (hb i))
    intro x hx
    change ENNReal.ofReal (1 / ((i : ℝ) + 1)) < L x at hx
    refine ((frequently_lt_of_lt_limsup (h := hx)).and_eventually self_mem_nhdsWithin).mono ?_
    rintro r ⟨hr, hr0 : 0 < r⟩
    have hlt := (lt_div_iff₀ (Real.rpow_pos_of_pos hr0 s)).mp
      (ENNReal.ofReal_lt_ofReal_iff'.mp hr).1
    rw [one_div_mul_eq_div, div_lt_iff₀' (by positivity : 0 < (i : ℝ) + 1)] at hlt
    have hint := (hi.integrableOn_isCompact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
    refine (ENNReal.ofReal_mono hlt.le).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact congrArg (_ * ·) (withDensity_apply _ measurableSet_ball).symm
  choose u r hu hr hc hcst using cover
  have : ∀ i, Countable (u i) := fun i ↦ (hu i).to_subtype
  refine enumerate_balls hs hδ (fun p : Σ i, u i ↦ p.2.val) (fun p ↦ r p.1 p.2) ?_ ?_ ?_
  · exact fun ⟨i, x⟩ ↦ ⟨(hr i x x.property).1.le, (hr i x x.property).2⟩
  · rw [levels]
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc i hi)
    exact mem_iUnion.mpr ⟨⟨i, y, hy⟩, hxy⟩
  · rw [tsum_sigma']
    exact lt_of_le_of_lt (tsum_le_tsum hcst) hsum

end MathlibExt
