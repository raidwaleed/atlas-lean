/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reciprocal tails under a logarithmic counting bound

Integrating `t⁻²` over `t > x` and `t > n` gives `1 / max x n`. Thus the integers up to
and including `x` contribute the boundary term, while those above `x` contribute their
reciprocals.
-/

open Filter MeasureTheory Set

namespace MathlibExt

/-- The integral of the logarithmic majorant, with its exact constant. -/
private theorem log_majorant_integral {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 2 ≤ k) (C : ℝ) :
    let g := fun t : ℝ ↦ C * (t⁻¹ • Real.log t ^ (-(k : ℝ)))
    IntegrableOn g (Ioi x) ∧
      (∫ t in Ioi x, g t) = C / (((k : ℝ) - 1) * Real.log x ^ (k - 1)) := by
  have hx0 := zero_lt_one.trans hx
  have he : -(k : ℝ) < -1 := neg_lt_neg (by exact_mod_cast hk)
  constructor
  · exact Integrable.const_mul ((integrableOn_comp_log_Ioi (fun u ↦ u ^ (-(k : ℝ))) hx0).mpr
      (integrableOn_Ioi_rpow_of_lt he (Real.log_pos hx))) C
  · rw [integral_const_mul, integral_comp_log_Ioi (fun u : ℝ ↦ u ^ (-(k : ℝ))) hx0,
      integral_Ioi_rpow_of_lt he (Real.log_pos hx)]
    rw [show -(k : ℝ) + 1 = -((k - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring,
      Real.rpow_neg (Real.log_pos hx).le, Real.rpow_natCast, neg_div_neg_eq,
      Nat.cast_sub (by omega), Nat.cast_one]
    simp only [div_eq_mul_inv, mul_inv_rev]

open Classical in
/-- Let `S` be a set of positive integers, `k ≥ 2` an integer, `C > 0` and `T > 1`.
If the count `A(t)` of members at most `t` is at most `C t / (log t)^k` for every real
`t ≥ T`, the reciprocal series converges. For every real `x ≥ T`, the sum of `A(x) / x`
and the reciprocals of members strictly above `x` is at most `C / ((k-1)(log x)^(k-1))`.
Here `log` is the natural logarithm. -/
public theorem reciprocal_tail_counting_log (S : Set ℕ) (k : ℕ) (C T : ℝ)
    (hS : 0 ∉ S) (hk : 2 ≤ k) (hC : 0 < C) (hT : 1 < T) :
    let A := fun t : ℝ ↦ ((Finset.range (⌊t⌋₊ + 1)).filter (fun n ↦ n ∈ S)).card
    (∀ t ≥ T, (A t : ℝ) ≤ C * t / Real.log t ^ k) →
      Summable (fun n : ℕ ↦ if n ∈ S then (n : ℝ)⁻¹ else 0) ∧
      ∀ x ≥ T, (A x : ℝ) / x + (∑' n : ℕ, if n ∈ S ∧ x < n then (n : ℝ)⁻¹ else 0) ≤
        C / (((k : ℝ) - 1) * Real.log x ^ (k - 1)) := by
  intro A hA
  let w := fun (x : ℝ) (n : ℕ) ↦ if n ∈ S then (max x (n : ℝ))⁻¹ else 0
  have bound (x : ℝ) (hx : T ≤ x) : Summable (w x) ∧
      ∑' n, w x n ≤ C / (((k : ℝ) - 1) * Real.log x ^ (k - 1)) := by
    have hx1 := hT.trans_le hx
    have hx0 := zero_lt_one.trans hx1
    obtain ⟨hg, hval⟩ := log_majorant_integral hx1 hk C
    have hsum (F : Finset ℕ) : ∑ n ∈ F, w x n ≤ C / (((k : ℝ) - 1) * Real.log x ^ (k - 1)) := by
      let B := F.filter (fun n ↦ n ∈ S)
      let f (n : ℕ) := (Ioi (n : ℝ)).indicator (fun t ↦ t ^ (-2 : ℝ))
      have h2 : (-2 : ℝ) < -1 := by norm_num
      have hf (n : ℕ) (hn : n ∈ B) : IntegrableOn (f n) (Ioi x) := by
        have hn0 : n ≠ 0 := fun h ↦ hS (h ▸ (Finset.mem_filter.mp hn).2)
        have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        exact ((integrableOn_Ioi_rpow_of_lt h2 hn').integrable_indicator
          measurableSet_Ioi).integrableOn
      calc
        ∑ n ∈ F, w x n = ∑ n ∈ B, (max x (n : ℝ))⁻¹ := (Finset.sum_filter _ _).symm
        _ = ∫ t in Ioi x, ∑ n ∈ B, f n t := by
          rw [integral_finsetSum B hf]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
            integral_Ioi_rpow_of_lt h2 (hx0.trans_le (le_max_left _ _))]
          norm_num [Real.rpow_neg_one]
        _ ≤ _ := by
          rw [← hval]
          refine setIntegral_mono_on (integrable_finsetSum B hf) hg measurableSet_Ioi ?_
          intro t ht
          change x < t at ht
          have ht0 := hx0.trans ht
          have hlog := Real.log_pos (hx1.trans ht)
          have hcard : ((B.filter fun n : ℕ ↦ (n : ℝ) < t).card : ℝ) ≤ (A t : ℝ) := by
            apply Nat.cast_le.mpr
            refine Finset.card_le_card fun n hn ↦ ?_
            obtain ⟨hnB, hnt⟩ := Finset.mem_filter.mp hn
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
              ((Nat.le_floor_iff ht0.le).mpr hnt.le)), (Finset.mem_filter.mp hnB).2⟩
          simp only [f, indicator_apply, mem_Ioi, ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul, smul_eq_mul]
          refine (mul_le_mul_of_nonneg_right (hcard.trans (hA t (hx.trans ht.le)))
            (Real.rpow_nonneg ht0.le _)).trans ?_
          rw [Real.rpow_neg ht0.le, Real.rpow_two, Real.rpow_neg hlog.le, Real.rpow_natCast]
          exact le_of_eq (by field_simp)
    have hw : 0 ≤ w x := by intro n; dsimp [w]; split <;> positivity
    exact ⟨summable_of_sum_le hw hsum, Real.tsum_le_of_sum_le hw hsum⟩
  constructor
  · apply (bound T le_rfl).1.congr_atTop
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)] with n hn
    simp [w, max_eq_right hn]
  intro x hx
  obtain ⟨hsum, hle⟩ := bound x hx
  let P := (Finset.range (⌊x⌋₊ + 1)).filter (fun n ↦ n ∈ S)
  let p := fun n ↦ if n ∈ P then x⁻¹ else 0
  have hp : HasSum p ((A x : ℝ) / x) := by
    have h : HasSum p (∑ n ∈ P, p n) :=
      hasSum_sum_of_ne_finset_zero (s := P) (by intro n hn; simp [p, hn])
    change HasSum p ((P.card : ℝ) / x)
    simpa [p, Finset.sum_ite_mem, div_eq_mul_inv] using h
  have htail : HasSum (fun n : ℕ ↦ if n ∈ S ∧ x < n then (n : ℝ)⁻¹ else 0)
      ((∑' n, w x n) - (A x : ℝ) / x) := by
    refine (hsum.hasSum.sub hp).congr_fun fun n ↦ ?_
    have hx0 := (zero_lt_one.trans hT).le.trans hx
    simp only [w, p, P, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx0]
    rcases le_or_gt (n : ℝ) x with hn | hn
    · simp [hn, not_lt.mpr hn]
    · simp [hn, not_le.mpr hn, max_eq_right hn.le]
  rwa [htail.tsum_eq, add_sub_cancel]

end MathlibExt
