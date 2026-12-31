/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.StorageDeficitWalk

/-!
# Spill-capped storage from an arbitrary initial volume

Storage is the smaller of the balance without spill and the balance from a full start.

## i. Overview

In the model of `PhyslibExt.EarthScience.StorageCapacity`, a full reservoir of capacity `C`
has balance `C - requiredStorageAt D Q t` after `t` steps. For a start at `s ≤ C`, the balance
cannot exceed `s - suffixDeficitSum D Q 0 t`, the amount left without spill. The smaller of
these two quantities gives the balance even when it is negative.

## ii. Key results

- `SpillCapped.arbitrary_start`: the balance at every time in the record, including both ends.

## iii. Table of contents

- A. Storage along a finite record

## iv. References

- `PhyslibExt.EarthScience.StorageDeficitWalk` for cumulative and reflected deficits.
- `EarthScience.storage_eq_capacity_sub_requiredStorageAt` for the full-start convention.
-/

open EarthScience

namespace SpillCapped

/-! ## A. Storage along a finite record -/

/-- The balance identity only needs the initial upper bound, even for signed inputs. -/
private lemma arbitrary_start_of_le {n : ℕ} (Q D : Fin n → ℝ) (C s : ℝ) (S : ℕ → ℝ)
    (hs : s ≤ C) (h0 : S 0 = s)
    (hstep : ∀ t (ht : t < n), S (t + 1) = min C (S t + Q ⟨t, ht⟩ - D ⟨t, ht⟩)) :
    ∀ t ≤ n, S t = min (s - suffixDeficitSum D Q 0 t) (C - requiredStorageAt D Q t) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [h0, suffixDeficitSum_self, requiredStorageAt_zero, sub_zero, sub_zero, min_eq_left hs]
  | succ t ih =>
    intro ht
    have htn : t < n := Nat.lt_of_succ_le ht
    have hsum : suffixDeficitSum D Q 0 (t + 1) =
        suffixDeficitSum D Q 0 t + (D ⟨t, htn⟩ - Q ⟨t, htn⟩) := by
      have hlen : t < (deficitList D Q).length := by simpa [deficitList] using htn
      simp only [suffixDeficitSum, List.drop_zero, Nat.sub_zero, List.sum_take_succ _ t hlen]
      exact congrArg _ (List.getElem_ofFn hlen)
    rw [hstep t htn, ih htn.le, hsum, requiredStorageAt_succ D Q htn,
      ← sub_add_eq_add_sub, sub_add, ← min_sub_sub_right, sub_sub, sub_sub,
      min_left_comm, ← min_sub_sub_left, sub_zero]

/-- For a positive number `n` of steps, take nonnegative inflows `Q`, demands `D` and capacity
`C` in one volume unit. Start at `s ∈ [0, C]`. With no evaporation or seepage, add the inflow,
withdraw the demand, then spill any excess. A negative balance carries forward as a shortfall.
At every `t ≤ n`, the balance is the minimum of the initial volume less cumulative net demand
and capacity less the sequent-peak deficit. The positive horizon and nonnegativity assumptions
describe the physical setting but are not needed for the identity, which is derived here.

Source: [M. O. Onen, *Numerical simulation model of single and multiple reservoir operations:
Concepts, Numerical modeling, operational rules, and operation optimization* (§2.2.1, pp. 14–17,
equations (2.2), (2.3) and (2.5))][onen2018reservoir] (not read; unverified), for background
on initial storage, water balance and spill. -/
public lemma arbitrary_start {n : ℕ} (_hn : 0 < n) (Q D : Fin n → ℝ) (C s : ℝ) (S : ℕ → ℝ)
    (_hQ : ∀ i, 0 ≤ Q i) (_hD : ∀ i, 0 ≤ D i) (_hC : 0 ≤ C) (hs : 0 ≤ s ∧ s ≤ C)
    (h0 : S 0 = s)
    (hstep : ∀ t (ht : t < n), S (t + 1) = min C (S t + Q ⟨t, ht⟩ - D ⟨t, ht⟩)) :
    ∀ t ≤ n, S t = min (s - suffixDeficitSum D Q 0 t) (C - requiredStorageAt D Q t) :=
  arbitrary_start_of_le Q D C s S hs.2 h0 hstep

end SpillCapped
