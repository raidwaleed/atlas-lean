/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectorsNPComplete
import CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectorsSatDecPolyManyOneRedExpectedRetrievalCostFixedSectors
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reducing to EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors

The examples show the following.
- For every natural number `m` with `2 ≤ m`, some polynomial-time map `f` on bit strings satisfies
  `satDec x = expectedRetrievalCostFixedSectorsDec m (f x)` for every bit string `x`; for every
  variable `n` and polarities `a` and `b`, `f` sends the formula with the unit clauses `(n, a)`
  and `(n, b)` to an accepted bit string exactly when `a = b`; and `f` sends the bit string
  `[true]` to a rejected bit string. The proof uses that `[true]` does not decode as a formula.
- For `m = 2`, the smallest allowed number of sectors, a polynomial-time many-one reduction from
  SAT exists.
- For `m = 0` no polynomial-time many-one reduction from SAT exists, so the hypothesis `2 ≤ m`
  cannot be dropped for `m = 0`.
- For `m = 2`, the encoding of the instance with one record of probability `(1, 2)` and the bound
  `(1, 2)` is rejected. The proof uses that its probabilities sum to `1 / 2`, not `1`.
- For `m = 2`, EXPECTED RETRIEVAL COST with `m` sectors is NP-complete.
-/

namespace CSLibExtTest.Complexity.NPComplete.ExpectedRetrievalCostFixedSectorsSatDecPolyManyOneRedExpectedRetrievalCostFixedSectors

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors

-- For every `m ≥ 2`: a polynomial-time map with the decisions of SAT; its outcomes on two unit
-- clauses on one variable and on the bit string `[true]`.
example (m : ℕ) (hm : 2 ≤ m) : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = expectedRetrievalCostFixedSectorsDec m (f x)) ∧
    (∀ (n : ℕ) (a b : Bool),
      expectedRetrievalCostFixedSectorsDec m (f (encodeCNF [[(n, a)], [(n, b)]])) = true ↔
        a = b) ∧
    expectedRetrievalCostFixedSectorsDec m (f [true]) = false := by
  obtain ⟨f, htime, hdec⟩ := satDec_polyManyOneRed_expectedRetrievalCostFixedSectors m hm
  refine ⟨f, htime, hdec, ?_, ?_⟩
  · intro n a b
    rw [← hdec, satDec_encodeCNF]
    constructor
    · rintro ⟨v, hv⟩
      have ha : v n = a := by simpa using hv [(n, a)] (by simp)
      have hb : v n = b := by simpa using hv [(n, b)] (by simp)
      exact ha.symm.trans hb
    · rintro rfl
      exact ⟨fun _ => a, by simp⟩
  · rw [← hdec]
    exact satDec_of_decodeCNF_eq_none rfl

-- The boundary `m = 2`.
example : Cslib.Complexity.PolyManyOneRed satDec (expectedRetrievalCostFixedSectorsDec 2) :=
  satDec_polyManyOneRed_expectedRetrievalCostFixedSectors 2 le_rfl

-- For `m = 0` there is no polynomial-time many-one reduction from SAT. The proof uses that every
-- bit string is rejected for `m = 0` and that the empty formula is satisfiable.
example : ¬ Cslib.Complexity.PolyManyOneRed satDec (expectedRetrievalCostFixedSectorsDec 0) := by
  rintro ⟨f, -, hdec⟩
  have hrej : ∀ y, expectedRetrievalCostFixedSectorsDec 0 y = false := by
    intro y
    unfold expectedRetrievalCostFixedSectorsDec
    cases hy : bitDecode (α := ExpectedRetrievalCostFixedSectorsInstance) y with
    | none => rfl
    | some i =>
      simp only [decide_eq_false_iff_not, not_and]
      rintro ⟨-, hsum, -⟩ ⟨g, -⟩
      cases hi : i.1 with
      | nil => simp [hi] at hsum
      | cons q qs => exact (g ⟨0, by simp [hi]⟩).elim0
  have hsat : satDec (encodeCNF []) = true := by
    rw [satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  rw [hdec, hrej] at hsat
  exact Bool.false_ne_true hsat

-- For `m = 2`, the encoding of one record of probability `(1, 2)` with the bound `(1, 2)` is
-- rejected. The proof uses that the probabilities sum to `1 / 2`.
example : expectedRetrievalCostFixedSectorsDec 2 (bitEncode
    (([(1, 2)], (1, 2)) : ExpectedRetrievalCostFixedSectorsInstance)) = false := by
  have h : ¬ WellFormed (([(1, 2)], (1, 2)) : ExpectedRetrievalCostFixedSectorsInstance) := by
    rintro ⟨-, hsum, -⟩
    revert hsum
    decide +kernel
  simpa [expectedRetrievalCostFixedSectorsDec, bitDecode_bitEncode] using fun h' _ => h h'

-- NP-completeness for `m = 2`.
example : Cslib.Complexity.NPComplete (expectedRetrievalCostFixedSectorsDec 2) :=
  expectedRetrievalCostFixedSectors_npComplete 2 le_rfl

end CSLibExtTest.Complexity.NPComplete.ExpectedRetrievalCostFixedSectorsSatDecPolyManyOneRedExpectedRetrievalCostFixedSectors
