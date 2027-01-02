/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SolitaireUnoMemNP

/-! # SOLITAIRE UNO membership tests -/

namespace CSLibExtTest.Complexity.NPComplete.SolitaireUnoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SolitaireUno

example : solitaireUnoDec ∈ Cslib.Complexity.NP := solitaireUno_mem_NP

/-- Three cards that can be played as `(1, 1)`, `(1, 2)`, `(2, 2)`. -/
private abbrev three : SolitaireUnoInstance := (2, 2, [(1, 1), (2, 2), (1, 2)])

example : solitaireUnoDec (bitEncode three) = true := by
  refine (solitaireUnoDec_eq_true_iff _).mpr ⟨three, bitDecode_bitEncode three, ?_, ?_⟩
  · rw [wellFormed_iff]
    decide
  · exact (solitaireUnoFeasible_iff _).mpr ⟨[(1, 1), (1, 2), (2, 2)], by decide, by decide⟩

-- That order is accepted; the order that plays `(2, 2)` right after `(1, 1)` is rejected.
example : check three [(1, 1), (1, 2), (2, 2)] = true := by decide

example : check three [(1, 1), (2, 2), (1, 2)] = false := by decide

-- An order that repeats a card, misses one or plays a card not in the instance is rejected.
example : check three [(1, 1), (1, 2), (1, 1)] = false := by decide

example : check three [(1, 1), (1, 2)] = false := by decide

example : check three [(1, 1), (2, 1), (2, 2)] = false := by decide

-- A card that occurs twice in the instance is played twice.
example : check (1, 1, [(1, 1), (1, 1)]) [(1, 1), (1, 1)] = true := by decide

-- No cards at all: the empty order plays them.
example : check (0, 0, []) [] = true := by decide

-- A card whose color exceeds the number of colors makes the instance malformed.
example : check (1, 2, [(2, 1)]) [(2, 1)] = false := by decide

-- An undecodable instance is rejected.
example : solitaireUnoDec [true] = false := by
  have h : bitDecode (α := SolitaireUnoInstance) [true] = none := by decide
  simp [← Bool.not_eq_true, solitaireUnoDec_eq_true_iff, h]

-- Two cards sharing neither their color nor their number cannot both be played.
example : ¬ SolitaireUnoFeasible (2, 2, [(1, 1), (2, 2)]) := by
  rw [solitaireUnoFeasible_iff]
  rintro ⟨s, hs, hch⟩
  have hsub (t : ℕ × ℕ) (ht : t ∈ s) : t = (1, 1) ∨ t = (2, 2) := by simpa using hs.subset ht
  have hnd : s.Nodup := hs.nodup_iff.mpr (by decide)
  match s, hs.length_eq, hch with
  | [t, t'], _, hch =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have hne : t ≠ t' := by simpa using hnd
    rcases hsub t (by simp) with rfl | rfl <;> rcases hsub t' (by simp) with rfl | rfl <;>
      simp_all

end CSLibExtTest.Complexity.NPComplete.SolitaireUnoMemNP
