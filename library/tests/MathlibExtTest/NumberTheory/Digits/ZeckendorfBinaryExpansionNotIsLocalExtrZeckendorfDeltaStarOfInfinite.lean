/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
 MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionNotIsLocalExtrZeckendorfDeltaStarOfInfinite

/-!
# Testing both strict inequalities near an infinite expansion

The digits `0, 1, 1, …` form an infinite expansion for `[2, 0]`. With the larger collection
given by `[3, 0]`, every ball around its value contains points on which δ* takes smaller
and larger values.
-/

namespace MathlibExtTest.NumberTheory.Digits
namespace ZeckendorfBinaryExpansionNotIsLocalExtrZeckendorfDeltaStarOfInfinite

open MetaMathlibExt

private theorem pair : IsPeriodicZeckendorfPair [2, 0] [3, 0] := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro μ hμ
    let block (i : ℕ) := (Finsupp.single i (μ i), i, i + 1)
    refine ⟨μ.support.toList.map block, ?_, List.pairwise_map.mpr ?_, ?_⟩
    · intro b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      change IsLBlock [3, 0] (Finsupp.single i (μ i)) i (i + 1)
      refine ⟨Nat.succ_pos _, Nat.lt_succ_self _, Or.inr ⟨?_, ?_, ?_⟩⟩
      · ext j
        simp only [Finsupp.filter_apply, Finsupp.single_apply, periodicTheta_apply]
        split_ifs <;> first | rfl | omega
      · have bound : μ i ≤ 2 := periodicZeckendorfCollection_digit_le_sum hμ i
        simpa [periodicTheta_apply] using Nat.lt_succ_of_le bound
      · ext j
        simp only [Finsupp.filter_apply, Finsupp.single_apply, Finsupp.zero_apply]
        split_ifs <;> first | rfl | omega
    · apply μ.support.nodup_toList.pairwise_of_forall_ne
      intro i _ j _ hij
      change i + 1 ≤ j ∨ j + 1 ≤ i
      omega
    · rw [List.map_map, ← List.sum_toFinset _ μ.support.nodup_toList,
        Finset.toList_toFinset]
      exact (Finsupp.sum_single μ).symm
  · intro h
    have ht := h (periodicTheta_mem (L := [3, 0]) (m := 1) (by decide))
    have bound := periodicZeckendorfCollection_digit_le_sum ht 0
    simp [periodicTheta_apply] at bound

/-- One leading zero followed by an infinite tail of ones. -/
private def digits (n : ℕ) : ℕ := if n = 0 then 0 else 1

private theorem digits_mem : digits ∈ lStarCollection [2, 0] := by
  refine ⟨fun h => absurd (congrFun h 1) (by decide), Set.range (fun i => (i, i)), ?_,
    ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact le_rfl
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    change Disjoint (Set.Icc i i) (Set.Icc j j)
    rw [Set.Icc_self, Set.Icc_self, Set.disjoint_singleton]
    exact fun e => h (by rw [e])
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun j hj hj' => (hj'.not_ge hj).elim, ?_⟩
    by_cases hi : i = 0 <;> simp [digits, maxLStarBlock, hi]
  · intro i hi
    exact (hi (i, i) ⟨i, rfl⟩ ⟨le_rfl, le_rfl⟩).elim

example {Q Q' : ℕ → ℝ} (hQ : IsLStarFundamentalSequence [2, 0] Q)
    (hQ' : IsLStarFundamentalSequence [3, 0] Q') {r : ℝ} (hr : 0 < r) :
    let f := zeckendorfDeltaStar [2, 0] [3, 0] Q Q'
    let a := zeckendorfRealEval Q' digits
    (∃ b, dist b a < r ∧ f b < f a) ∧ (∃ c, dist c a < r ∧ f a < f c) := by
  have hinf : ∀ M, ∃ i, M < i ∧ digits i ≠ 0 :=
    fun M => ⟨M + 1, Nat.lt_succ_self _, by simp [digits]⟩
  obtain ⟨hmin, hmax⟩ :=
    not_isLocalExtr_zeckendorfDeltaStar_of_infinite pair hQ hQ' digits_mem hinf
  constructor
  · by_contra! h
    exact hmin (Metric.eventually_nhds_iff.mpr ⟨r, hr, fun {_} hb => h _ hb⟩)
  · by_contra! h
    exact hmax (Metric.eventually_nhds_iff.mpr ⟨r, hr, fun {_} hc => h _ hc⟩)

end ZeckendorfBinaryExpansionNotIsLocalExtrZeckendorfDeltaStarOfInfinite
end MathlibExtTest.NumberTheory.Digits
