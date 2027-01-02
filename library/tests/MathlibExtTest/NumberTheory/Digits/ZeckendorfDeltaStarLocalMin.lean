/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStarLocalMin

/-!
# Finite expansions on and off the scaling boundaries

For a periodic Zeckendorf pair with smaller period `(2, 2)` and fundamental weights `Q, Q'`,
check that the ratio has a local minimum at `Q' j` for every `j` and at `Q' 0 + Q' 1`.
-/

namespace MathlibExtTest.ZeckendorfDeltaStarLocalMin

open MetaMathlibExt

private theorem mem_of_binary {w : ℕ → ℕ} (hn : w ≠ 0) (h : ∀ i, w i < 2) :
    w ∈ lStarCollection [2, 2] := by
  refine ⟨hn, Set.range (fun i : ℕ => (i, i)), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact le_rfl
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact Set.disjoint_left.mpr fun k hk hk' => hij (by
      obtain rfl := hk.1.antisymm hk.2
      obtain rfl := hk'.1.antisymm hk'.2
      rfl)
  · rintro _ ⟨i, rfl⟩
    exact ⟨fun k hlo hhi => (hhi.not_ge hlo).elim, by simpa [maxLStarBlock] using h i⟩
  · intro i hi
    exact (hi (i, i) ⟨i, rfl⟩ ⟨le_rfl, le_rfl⟩).elim

example {L' : List ℕ} (hp : IsPeriodicZeckendorfPair [2, 2] L') {Q Q' : ℕ → ℝ}
    (hQ : IsLStarFundamentalSequence [2, 2] Q) (hQ' : IsLStarFundamentalSequence L' Q') (j : ℕ) :
    IsLocalMin (zeckendorfDeltaStar [2, 2] L' Q Q') (Q' j) := by
  let w (i : ℕ) := if i = j then 1 else 0
  have hw : w ∈ lStarCollection [2, 2] := mem_of_binary
    (fun e => by simpa [w] using congrFun e j) (fun i => by dsimp [w]; split <;> decide)
  have hv : zeckendorfRealEval Q' w = Q' j := by simp [zeckendorfRealEval, w, ite_mul]
  rw [← hv]
  exact isLocalMin_zeckendorfDeltaStar_of_finite hp hQ hQ' hw
    ⟨j, fun i hi => ite_eq_right hi.ne'⟩

example {L' : List ℕ} (hp : IsPeriodicZeckendorfPair [2, 2] L') {Q Q' : ℕ → ℝ}
    (hQ : IsLStarFundamentalSequence [2, 2] Q) (hQ' : IsLStarFundamentalSequence L' Q') :
    IsLocalMin (zeckendorfDeltaStar [2, 2] L' Q Q') (Q' 0 + Q' 1) := by
  let w (i : ℕ) := if i < 2 then 1 else 0
  have hw : w ∈ lStarCollection [2, 2] := mem_of_binary
    (fun e => by simpa [w] using congrFun e 0) (fun i => by dsimp [w]; split <;> decide)
  have hz (i : ℕ) (hi : 2 ≤ i) : w i = 0 := ite_eq_right hi.not_gt
  have hv : zeckendorfRealEval Q' w = Q' 0 + Q' 1 := by
    unfold zeckendorfRealEval
    rw [tsum_eq_sum (s := Finset.range 2) (fun i hi => by
      rw [hz i (le_of_not_gt (Finset.mem_range.not.mp hi)), Nat.cast_zero, zero_mul])]
    simp [Finset.sum_range_succ, w]
  rw [← hv]
  exact isLocalMin_zeckendorfDeltaStar_of_finite hp hQ hQ' hw ⟨1, hz⟩

end MathlibExtTest.ZeckendorfDeltaStarLocalMin
