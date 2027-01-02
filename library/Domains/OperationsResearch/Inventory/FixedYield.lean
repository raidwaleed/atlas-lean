/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.OperationsResearch.Inventory.SetupCostInventoryModel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Bernoulli
import CSLibExt.MachineLearning.HedgeTuning
import MathlibExt.Analysis.Calculus.SaturatingArgmin
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order quantities under a deterministic yield

An order of `r` raw units delivers `y * r` usable units. The economic order quantity model
requires a positive delivery. The newsvendor may also choose to order nothing.
-/

@[expose] public noncomputable section

namespace Domains.OperationsResearch.Inventory.FixedYield

open Set Filter ProbabilityTheory
open scoped Topology

/-- Average ordering and holding cost at delivered quantity `q > 0`, with demand rate `d`,
setup cost `K` and holding rate `h`. The formula uses real division, including at zero,
but zero is not an admissible order in this model. -/
def averageCost (d K h q : ℝ) : ℝ := K * d / q + h * q / 2

private lemma scaling {y : ℝ} (hy : 0 < y) (C : ℝ → ℝ) (q : ℝ) :
    IsMinOn C (Ici 0) q ↔ IsMinOn (fun r ↦ C (y * r)) (Ici 0) (q / y) := by
  constructor
  · intro h
    exact h.comp_of_mapsTo (g := fun r ↦ y * r) (fun _ hr ↦ mul_nonneg hy.le hr)
      (mul_div_cancel₀ _ hy.ne')
  · intro h
    refine isMinOn_iff.mpr fun x hx ↦ ?_
    simpa only [mul_div_cancel₀ _ hy.ne'] using
      isMinOn_iff.mp h (x / y) (div_nonneg hx hy.le)

open Cslib.MachineLearning.Hedge in
private lemma economicOrder {d K h : ℝ} (hd : 0 < d) (hK : 0 < K) (hh : 0 < h) :
    IsMinOn (averageCost d K h) (Ioi 0) (√(2 * K * d / h)) := by
  -- The sharp bound for L / q + q * T / 8 applies with L = K * d and T = 4 * h.
  have cost (q : ℝ) : averageCost d K h q = hoeffdingBound (K * d) q (4 * h) := by
    unfold averageCost hoeffdingBound
    ring
  have ht : 0 < 4 * h := by positivity
  refine isMinOn_iff.mpr fun q hq ↦ ?_
  rw [cost, cost, show 2 * K * d / h = 8 * (K * d) / (4 * h) by ring,
    hoeffdingBound_tuned ht (mul_pos hK hd)]
  exact sqrt_le_hoeffdingBound hq ht (mul_pos hK hd).le

private lemma zero_infimum {f : ℝ → ℝ} {l : Filter ℝ} [l.NeBot]
    (hpos : ∀ q > 0, 0 < f q) (hl : ∀ᶠ q in l, 0 < q) (ht : Tendsto f l (𝓝 0)) :
    IsGLB (f '' Ioi 0) 0 ∧ (¬ ∃ q ∈ Ioi (0 : ℝ), IsMinOn f (Ioi 0) q) ∧
      Tendsto f l (𝓝 0) := by
  have hglb : IsGLB (f '' Ioi 0) 0 := by
    constructor
    · rintro _ ⟨q, hq, rfl⟩
      exact (hpos q hq).le
    · intro b hb
      exact ge_of_tendsto ht (hl.mono fun q hq ↦ hb (mem_image_of_mem f hq))
  refine ⟨hglb, ?_, ht⟩
  rintro ⟨q, hq, hm⟩
  exact (hpos q hq).ne (hglb.unique (hm.isGLB hq))

private lemma newsvendor {d u o q : ℝ} (hd : 0 < d) (p : unitInterval)
    (hu : 0 < u) (ho : 0 < o) (hq : 0 ≤ q) :
    let μ := bernoulliMeasure d 0 p
    let C := expectedCost μ (periodCost u o)
    (IsMinOn C (Ici 0) q ↔
      (p.val < o / (u + o) ∧ q = 0) ∨ (o / (u + o) < p.val ∧ q = d) ∨
      (p.val = o / (u + o) ∧ q ≤ d)) ∧
    (IsMinOn C (Ici 0) q ↔
      μ.real (Iio q) ≤ u / (u + o) ∧ u / (u + o) ≤ μ.real (Iic q)) := by
  intro μ C
  let s := o - p.val * (u + o)
  have left {x : ℝ} (hx : 0 ≤ x) (hxd : x ≤ d) : C x = p.val * u * d + s * x := by
    dsimp only [C, μ, expectedCost, s]
    rw [integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul, sub_zero,
      periodCost_of_nonneg _ _ hx, periodCost_of_nonpos _ _ (sub_nonpos.mpr hxd)]
    ring
  have right {x : ℝ} (hx : d ≤ x) : C x = C d + o * (x - d) := by
    rw [left hd.le le_rfl]
    dsimp only [C, μ, expectedCost, s]
    rw [integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul, sub_zero,
      periodCost_of_nonneg _ _ (hd.le.trans hx), periodCost_of_nonneg _ _ (sub_nonneg.mpr hx)]
    ring
  have cut : IsMinOn C (Ici 0) q ↔ q ≤ d ∧ IsMinOn (fun x ↦ s * x) (Icc 0 d) q := by
    rw [isMinOn_iff, isMinOn_iff]
    constructor
    · intro h
      have hqd : q ≤ d := by
        by_contra! hgt
        have hle := h d hd.le
        rw [right hgt.le] at hle
        exact (not_lt_of_ge hle) (lt_add_of_pos_right _ (mul_pos ho (sub_pos.mpr hgt)))
      refine ⟨hqd, fun x hx ↦ ?_⟩
      simpa only [left hq hqd, left hx.1 hx.2, add_le_add_iff_left] using h x hx.1
    · rintro ⟨hqd, hm⟩ x hx
      have hle {z : ℝ} (hz : z ∈ Icc 0 d) : C q ≤ C z := by
        rw [left hq hqd, left hz.1 hz.2, add_le_add_iff_left]
        exact hm z hz
      rcases le_total x d with hxd | hdx
      · exact hle ⟨hx, hxd⟩
      · rw [right hdx]
        exact (hle ⟨hd.le, le_rfl⟩).trans (le_add_of_nonneg_right
          (mul_nonneg ho.le (sub_nonneg.mpr hdx)))
  have threshold : IsMinOn C (Ici 0) q ↔
      q ≤ d ∧ (p.val < o / (u + o) → q = 0) ∧ (o / (u + o) < p.val → q = d) := by
    rw [cut]
    refine and_congr_right fun hqd ↦ ?_
    rw [Real.isMinOn_const_mul_Icc_iff ⟨hq, hqd⟩]
    simp only [s, sub_pos, sub_neg, lt_div_iff₀ (add_pos hu ho), div_lt_iff₀ (add_pos hu ho)]
  constructor
  · rw [threshold]
    grind
  · have ht : 0 < o / (u + o) := by positivity
    have lt : o / (u + o) < 1 := (div_lt_one (add_pos hu ho)).mpr (lt_add_of_pos_left _ hu)
    have he : u / (u + o) = 1 - o / (u + o) := by field_simp; ring
    rw [threshold, he]
    simp only [μ, bernoulliMeasure_real_apply _ measurableSet_Iio,
      bernoulliMeasure_real_apply _ measurableSet_Iic, mem_Iio, mem_Iic,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    grind

/-- **Order quantities under a deterministic yield.** If each raw unit gives `0 < y ≤ 1`
usable units, delivering `q ≥ 0` requires `q / y ≥ q` raw units. This change of variables
preserves minimizers of every cost on the nonnegative ray.

* For demand rate `d > 0` and positive setup and holding costs `K, h`, the economic order
  quantity `√(2 * K * d / h)` minimizes average cost on the positive ray. Dividing by `y`
  gives the optimal raw order. When only setup cost vanishes, the unattained infimum zero
  is approached from the right at zero. When only holding cost vanishes, it is approached
  at infinity. If both vanish, every positive quantity minimizes the zero cost.
* For demand `d > 0` with probability `p ∈ [0,1]` and zero otherwise, let `u, o > 0` be
  the shortage and overage costs per unit. The expected cost has unique minimizer zero
  below `p = o / (u + o)` and `d` above it. At equality all and only quantities in `[0,d]`
  minimize cost. Equivalently, the probabilities of demand strictly below and at most `q`
  bracket `u / (u + o)`. The corresponding raw minimizers are `q / y`.

Derived here. References for the inventory models only: F. W. Harris, *How many parts to
make at once*, Factory, The Magazine of Management 10 (1913), pp. 135–136 (not read; unverified).
K. J. Arrow, T. Harris and J. Marschak, *Optimal inventory policy*, Econometrica 19 (1951),
pp. 250–272 (not read; unverified). -/
theorem order_scaling_and_minima {y : ℝ} (hy : 0 < y) (hy₁ : y ≤ 1) :
    (∀ q ≥ 0, q ≤ q / y ∧ y * (q / y) = q) ∧
    (∀ (C : ℝ → ℝ) (q : ℝ), IsMinOn C (Ici 0) q ↔
      IsMinOn (fun r ↦ C (y * r)) (Ici 0) (q / y)) ∧
    ∀ d : ℝ, 0 < d →
    (∀ K h : ℝ, 0 < K → 0 < h →
      let q := √(2 * K * d / h)
      0 < q ∧ 0 < q / y ∧ IsMinOn (averageCost d K h) (Ioi 0) q ∧
        IsMinOn (fun r ↦ averageCost d K h (y * r)) (Ioi 0) (q / y)) ∧
    (∀ h : ℝ, 0 < h → IsGLB (averageCost d 0 h '' Ioi 0) 0 ∧
      (¬ ∃ q ∈ Ioi (0 : ℝ), IsMinOn (averageCost d 0 h) (Ioi 0) q) ∧
      Tendsto (averageCost d 0 h) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ K : ℝ, 0 < K → IsGLB (averageCost d K 0 '' Ioi 0) 0 ∧
      (¬ ∃ q ∈ Ioi (0 : ℝ), IsMinOn (averageCost d K 0) (Ioi 0) q) ∧
      Tendsto (averageCost d K 0) atTop (𝓝 0)) ∧
    (∀ q > 0, averageCost d 0 0 q = 0 ∧ IsMinOn (averageCost d 0 0) (Ioi 0) q) ∧
    ∀ (p : unitInterval) (u o : ℝ), 0 < u → 0 < o → ∀ q ≥ 0,
      let μ := bernoulliMeasure d 0 p
      let C := expectedCost μ (periodCost u o)
      (IsMinOn C (Ici 0) q ↔ IsMinOn (fun r ↦ C (y * r)) (Ici 0) (q / y)) ∧
      (IsMinOn C (Ici 0) q ↔
        (p.val < o / (u + o) ∧ q = 0) ∨ (o / (u + o) < p.val ∧ q = d) ∨
        (p.val = o / (u + o) ∧ q ≤ d)) ∧
      (IsMinOn C (Ici 0) q ↔
        μ.real (Iio q) ≤ u / (u + o) ∧ u / (u + o) ≤ μ.real (Iic q)) := by
  refine ⟨fun q hq ↦ ⟨(le_div_iff₀ hy).mpr (mul_le_of_le_one_right hq hy₁),
    mul_div_cancel₀ q hy.ne'⟩, scaling hy, fun d hd ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro K h hK hh q
    have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
    have hm := economicOrder hd hK hh
    exact ⟨hq, div_pos hq hy, hm, hm.comp_of_mapsTo (g := fun r ↦ y * r)
      (fun _ hr ↦ mul_pos hy hr) (mul_div_cancel₀ q hy.ne')⟩
  · intro h hh
    refine zero_infimum ?_ eventually_mem_nhdsWithin ?_
    · intro q hq
      simp only [averageCost, zero_mul, zero_div, zero_add]
      positivity
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      unfold averageCost
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul h).div_const 2
  · intro K hK
    refine zero_infimum ?_ (eventually_gt_atTop 0) ?_
    · intro q hq
      simp [averageCost, div_pos (mul_pos hK hd) hq]
    · unfold averageCost
      simpa using (tendsto_id (x := atTop)).const_div_atTop (K * d)
  · simp [averageCost, isMinOn_iff]
  · exact fun p u o hu ho q hq ↦ ⟨scaling hy _ q, newsvendor hd p hu ho hq⟩

end Domains.OperationsResearch.Inventory.FixedYield
