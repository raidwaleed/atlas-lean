/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Monopoly.MarketSegmentation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the segmentations of a monopoly market with finitely many values

Throughout, there are three values, `1`, `2` and `3`, with the indices `0`, `1` and `2`, and the
aggregate market is `(1/3, 1/3, 1/3)`.

* The uniform price is `2`, with the revenue `4/3`; the maximum feasible surplus is `2`, and the
  uniform-price consumer surplus is `1/3`.
* The extremal markets of the sets `{0, 1, 2}`, `{1, 2}` and `{1}` are `(1/2, 1/6, 1/3)`,
  `(0, 1/3, 2/3)` and `(0, 1, 0)`. With the weights `2/3`, `1/6` and `1/6` they are an extremal
  segmentation of the aggregate market.
* The minimum pricing rule is an optimal pricing strategy for this segmentation. Its producer
  surplus is `4/3`, its consumer surplus `2/3` and its output `1`.
-/

namespace DomainsTest.Economics.Monopoly.MarketSegmentation

open Finset Domains.Economics.MarketSegmentation

private def vals : Values 3 where
  v := ![1, 2, 3]
  pos i := by fin_cases i <;> norm_num
  strictMono := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num

private noncomputable def agg : Fin 3 → ℝ := fun _ => 1 / 3

private theorem Ici_zero : Ici (0 : Fin 3) = {0, 1, 2} := by decide
private theorem Ici_one : Ici (1 : Fin 3) = {1, 2} := by decide
private theorem Ici_two : Ici (2 : Fin 3) = {2} := by decide

/-- For the values `1`, `2`, `3`: the revenues of the three prices at a vector `x`. -/
private theorem revenue_eq (x : Fin 3 → ℝ) : vals.revenue x 0 = x 0 + x 1 + x 2 ∧
    vals.revenue x 1 = 2 * (x 1 + x 2) ∧ vals.revenue x 2 = 3 * x 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Values.revenue, vals, Fin.sum_univ_three]
  · simp [Values.revenue, Ici_one, vals]
  · simp [Values.revenue, Ici_two, vals]

/-- For the values `1`, `2`, `3`: a price is optimal for the market `x` if its revenue is at least that
of each of the three prices. -/
private theorem mem_optimalMarkets {x : Fin 3 → ℝ} (hx : IsMarket x) {k : Fin 3}
    (h0 : x 0 + x 1 + x 2 ≤ vals.revenue x k) (h1 : 2 * (x 1 + x 2) ≤ vals.revenue x k)
    (h2 : 3 * x 2 ≤ vals.revenue x k) : x ∈ vals.optimalMarkets k := by
  obtain ⟨e0, e1, e2⟩ := revenue_eq x
  refine ⟨hx, fun i => ?_⟩
  fin_cases i
  · exact e0.trans_le h0
  · exact e1.trans_le h1
  · exact e2.trans_le h2

private theorem isMarket_iff (x : Fin 3 → ℝ) :
    IsMarket x ↔ (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2) ∧ x 0 + x 1 + x 2 = 1 := by
  rw [IsMarket, Fin.forall_fin_succ, Fin.forall_fin_two, Fin.sum_univ_three]
  rfl

example : agg ∈ vals.optimalMarkets 1 ∧ vals.revenue agg 1 = 4 / 3 ∧ vals.maxSurplus agg = 2 ∧
    vals.uniformConsumerSurplus agg 1 = 1 / 3 := by
  have e := (revenue_eq agg).2.1
  refine ⟨mem_optimalMarkets ((isMarket_iff _).2 (by norm_num [agg])) ?_ ?_ ?_, ?_, ?_, ?_⟩
  · rw [e]; norm_num [agg]
  · rw [e]
  · rw [e]; norm_num [agg]
  · rw [e]; norm_num [agg]
  · norm_num [Values.maxSurplus, Fin.sum_univ_three, agg, vals]
  · norm_num [Values.uniformConsumerSurplus, Ici_one, agg, vals]

private noncomputable def a : Fin 3 → ℝ := ![1 / 2, 1 / 6, 1 / 3]
private noncomputable def b : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]
private noncomputable def c : Fin 3 → ℝ := ![0, 1, 0]

private theorem extremal_a : a = vals.extremalMarket {0, 1, 2} (by simp) := by
  have h0 : Values.nextIn ({0, 1, 2} : Finset (Fin 3)) 0 = 1 := by decide
  have h1 : Values.nextIn ({0, 1, 2} : Finset (Fin 3)) 1 = 2 := by decide
  have hm : ({0, 1, 2} : Finset (Fin 3)).min' (by simp) = 0 := by decide
  have hM : ({0, 1, 2} : Finset (Fin 3)).max' (by simp) = 2 := by decide
  funext i
  fin_cases i <;> norm_num [Values.extremalMarket, h0, h1, hm, hM, vals, a]

private theorem extremal_b : b = vals.extremalMarket {1, 2} (by simp) := by
  have h1 : Values.nextIn ({1, 2} : Finset (Fin 3)) 1 = 2 := by decide
  have hm : ({1, 2} : Finset (Fin 3)).min' (by simp) = 1 := by decide
  have hM : ({1, 2} : Finset (Fin 3)).max' (by simp) = 2 := by decide
  funext i
  fin_cases i <;> norm_num [Values.extremalMarket, h1, hm, hM, vals, b]

private theorem extremal_c : c = vals.extremalMarket {1} (by simp) := by
  funext i
  fin_cases i <;> norm_num [Values.extremalMarket, vals, c]

private noncomputable def w : (Fin 3 → ℝ) →₀ ℝ :=
  Finsupp.single a (2 / 3) + Finsupp.single b (1 / 6) + Finsupp.single c (1 / 6)

private theorem mem_support {x : Fin 3 → ℝ} (hx : x ∈ w.support) : x = a ∨ x = b ∨ x = c := by
  by_contra! h
  refine Finsupp.mem_support_iff.1 hx ?_
  simp [w, h.1.symm, h.2.1.symm, h.2.2.symm]

/-- A sum over the three segments of the examples, for a summand that is the weight times a term. -/
private theorem sum_w {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : (Fin 3 → ℝ) → E) :
    (w.sum fun x s => s • f x) = (2 / 3 : ℝ) • f a + (1 / 6 : ℝ) • f b + (1 / 6 : ℝ) • f c := by
  have h0 : ∀ x, (0 : ℝ) • f x = 0 := fun x => zero_smul _ _
  have ha : ∀ x (r s : ℝ), (r + s) • f x = r • f x + s • f x := fun x r s => add_smul _ _ _
  rw [w, Finsupp.sum_add_index' h0 ha, Finsupp.sum_add_index' h0 ha,
    Finsupp.sum_single_index (h0 _), Finsupp.sum_single_index (h0 _),
    Finsupp.sum_single_index (h0 _)]

private noncomputable def seg : Segmentation agg where
  weight := w
  weight_nonneg x := by
    simp only [w, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  sum_weight := by
    have h := sum_w fun _ => (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at h
    rw [h]
    norm_num
  isMarket x hx := by
    rcases mem_support hx with rfl | rfl | rfl <;> rw [isMarket_iff] <;> norm_num [a, b, c]
  mean := by
    rw [sum_w fun x => x]
    funext i
    fin_cases i <;> norm_num [a, b, c, agg]

example : vals.IsExtremal seg 1 := fun x hx => by
  rcases mem_support hx with rfl | rfl | rfl
  · exact ⟨_, _, by simp, extremal_a⟩
  · exact ⟨_, _, by simp, extremal_b⟩
  · exact ⟨_, _, by simp, extremal_c⟩

private theorem min_a : minimumPricing a = ![1, 0, 0] := by
  have h : ∀ k : Fin 3, IsLeast {j | 0 < a j} k ↔ k = 0 := fun k =>
    ⟨fun h => le_antisymm (h.2 (by norm_num [a])) (Fin.zero_le _),
      fun h => h ▸ ⟨by norm_num [a], fun _ _ => Fin.zero_le _⟩⟩
  funext k
  simp only [minimumPricing, h k]
  fin_cases k <;> simp

private theorem min_one {x : Fin 3 → ℝ} (h0 : x 0 = 0) (h1 : 0 < x 1) :
    minimumPricing x = ![0, 1, 0] := by
  have hle : ∀ j : Fin 3, 0 < x j → 1 ≤ j := fun j hj => by
    fin_cases j
    · exact absurd hj (by simp [h0])
    · decide
    · decide
  have h : ∀ k : Fin 3, IsLeast {j | 0 < x j} k ↔ k = 1 := fun k =>
    ⟨fun h => le_antisymm (h.2 h1) (hle k h.1), fun h => h ▸ ⟨h1, hle⟩⟩
  funext k
  simp only [minimumPricing, h k]
  fin_cases k <;> simp

private theorem min_b : minimumPricing b = ![0, 1, 0] := min_one rfl (by norm_num [b])
private theorem min_c : minimumPricing c = ![0, 1, 0] := min_one rfl (by norm_num [c])

example : vals.IsOptimalPricing seg minimumPricing := by
  refine ⟨fun x hx => ?_, fun x hx k hk => ?_⟩
  · have hv : ∀ y : Fin 3 → ℝ, y = ![1, 0, 0] ∨ y = ![0, 1, 0] →
        (∀ k, 0 ≤ y k) ∧ ∑ k, y k = 1 := by
      rintro y (rfl | rfl) <;> exact (isMarket_iff _).2 (by norm_num)
    rcases mem_support hx with rfl | rfl | rfl
    · exact hv _ (Or.inl min_a)
    · exact hv _ (Or.inr min_b)
    · exact hv _ (Or.inr min_c)
  · have hm := seg.isMarket x hx
    obtain ⟨e0, e1, -⟩ := revenue_eq x
    rcases mem_support hx with rfl | rfl | rfl
    · obtain rfl : k = 0 := by
        rw [min_a] at hk
        fin_cases k <;> simp_all
      refine mem_optimalMarkets hm ?_ ?_ ?_ <;> rw [e0] <;> norm_num [a]
    · obtain rfl : k = 1 := by
        rw [min_b] at hk
        fin_cases k <;> simp_all
      refine mem_optimalMarkets hm ?_ ?_ ?_ <;> rw [e1] <;> norm_num [b]
    · obtain rfl : k = 1 := by
        rw [min_c] at hk
        fin_cases k <;> simp_all
      refine mem_optimalMarkets hm ?_ ?_ ?_ <;> rw [e1] <;> norm_num [c]

example : vals.producerSurplus seg minimumPricing = 4 / 3 := by
  have h := sum_w fun x => ∑ k, minimumPricing x k * vals.revenue x k
  simp only [smul_eq_mul] at h
  refine h.trans ?_
  simp only [min_a, min_b, min_c, Fin.sum_univ_three, revenue_eq]
  norm_num [a, b, c]

example : vals.consumerSurplus seg minimumPricing = 2 / 3 := by
  have h := sum_w fun x => ∑ k, ∑ j ∈ Ici k, minimumPricing x k * x j * (vals.v j - vals.v k)
  simp only [smul_eq_mul] at h
  refine h.trans ?_
  simp only [min_a, min_b, min_c, Fin.sum_univ_three, Ici_zero, Ici_one, Ici_two]
  norm_num [a, b, c, vals]

example : seg.output minimumPricing = 1 := by
  have h := sum_w fun x => ∑ k, ∑ j ∈ Ici k, minimumPricing x k * x j
  simp only [smul_eq_mul] at h
  refine h.trans ?_
  simp only [min_a, min_b, min_c, Fin.sum_univ_three, Ici_zero, Ici_one, Ici_two]
  norm_num [a, b, c]

end DomainsTest.Economics.Monopoly.MarketSegmentation
