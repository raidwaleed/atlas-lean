/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.NumberTheory.ContinuedFractions.LagrangePeriodic
public import MathlibExt.NumberTheory.MallowsRepresentation
public import MathlibExt.NumberTheory.MallowsRepresentationDefs

/-!
# Stern–Brocot labels at odd positions

`MetaMathlibExt.sternBrocotPhi_oddIndex` identifies these labels with Mallows insertions.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

variable {α : ℝ}

private theorem mediant_le (a b : ℕ × ℕ) (ha : 0 < a.2) (hb : 0 < b.2)
    (h : natPairToReal a ≤ α) (k : natPairToReal b ≤ α) :
    natPairToReal (gapMediant (a, b)) ≤ α := by
  have ha' : (0 : ℝ) < a.2 := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b.2 := by exact_mod_cast hb
  simp only [natPairToReal, gapMediant, Nat.cast_add]
  rw [div_le_iff₀ (add_pos ha' hb'), mul_add]
  exact add_le_add ((div_le_iff₀ ha').mp h) ((div_le_iff₀ hb').mp k)

private theorem left_bound (hα : 0 < α) (j : ℕ) :
    0 < (sternBrocotInterval α j).1.2 ∧
      natPairToReal (sternBrocotInterval α j).1 ≤ α := by
  induction j with
  | zero => simp [sternBrocotInterval, natPairToReal, hα.le]
  | succ j ih =>
    rw [sternBrocotInterval, sternBrocotChoose]
    split
    · exact ih
    · rename_i h
      exact ⟨Nat.add_pos_left ih.1 _, le_of_not_gt h⟩

private theorem insert_even (I : (ℕ × ℕ) × (ℕ × ℕ)) (h : I.1.1 % 2 = 0) :
    mallowsInsert I.1 I.2 = (gapMediant I, gapMediant (gapMediant I, I.2)) := by
  simp [mallowsInsert, h, gapMediant, two_mul, add_assoc]

private theorem insert_odd (I : (ℕ × ℕ) × (ℕ × ℕ)) (h : I.1.1 % 2 = 1) :
    mallowsInsert I.1 I.2 = (gapMediant (I.1, gapMediant I), gapMediant I) := by
  simp [mallowsInsert, h, gapMediant, two_mul, add_assoc]

private abbrev oddAt (α : ℝ) (j : ℕ) : Prop :=
  mallowsQ (sternBrocotRep α) j = .OL ∨ mallowsQ (sternBrocotRep α) j = .OR

private def aligned (α : ℝ) (j : ℕ) (I : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  (mallowsQ (sternBrocotRep α) j = .OL ∧ I.1.1 % 2 = 0 ∧ I.2.1 % 2 = 1) ∨
  (mallowsQ (sternBrocotRep α) j = .OR ∧ I.1.1 % 2 = 1 ∧ I.2.1 % 2 = 0)

-- A move towards the even endpoint takes one step. The other move passes
-- through an even mediant, so the next odd position is two steps away.
private theorem match_gaps (hα : 0 < α) (i : ℕ) :
    ∃ j, Nat.count (oddAt α) j = i ∧ sternBrocotInterval α j = mallowsInterval α i ∧
      aligned α j (sternBrocotInterval α j) := by
  induction i with
  | zero => exact ⟨0, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | succ i ih =>
    obtain ⟨j, hc, he, hs⟩ := ih
    have ho : oddAt α j := hs.imp And.left And.left
    have hc' : Nat.count (oddAt α) (j + 1) = i + 1 := by
      rw [Nat.count_succ, ite_eq_left ho, hc]
    rw [mallowsInterval, ← he]
    rcases hs with ⟨hq, ha, hb⟩ | ⟨hq, ha, hb⟩
    · have ins := insert_even (sternBrocotInterval α j) ha
      by_cases hf : α < natPairToReal (gapMediant (sternBrocotInterval α j))
      · refine ⟨j + 1, hc', ?_⟩
        simp [aligned, mallowsQ, hq, sternBrocotInterval, sternBrocotRep, sternBrocotChoose,
          mallowsChoose, ins, hf, mallowsQStep, sternBrocotChild, mallowsChild]
        simp only [gapMediant]
        omega
      · refine ⟨j + 2, ?_, ?_⟩
        · rw [Nat.count_succ, hc']
          simp [oddAt, mallowsQ, hq, sternBrocotRep, sternBrocotChoose, hf, mallowsQStep]
        by_cases hr : α < natPairToReal
            (gapMediant (gapMediant (sternBrocotInterval α j), (sternBrocotInterval α j).2)) <;>
          simp [aligned, mallowsQ, hq, sternBrocotInterval, sternBrocotRep, sternBrocotChoose,
            mallowsChoose, ins, hf, hr, mallowsQStep, sternBrocotChild, mallowsChild] <;>
          simp only [gapMediant] <;> omega
    · have ins := insert_odd (sternBrocotInterval α j) ha
      by_cases hf : α < natPairToReal (gapMediant (sternBrocotInterval α j))
      · refine ⟨j + 2, ?_, ?_⟩
        · rw [Nat.count_succ, hc']
          simp [oddAt, mallowsQ, hq, sternBrocotRep, sternBrocotChoose, hf, mallowsQStep]
        by_cases hl : α < natPairToReal
            (gapMediant ((sternBrocotInterval α j).1, gapMediant (sternBrocotInterval α j))) <;>
          simp [aligned, mallowsQ, hq, sternBrocotInterval, sternBrocotRep, sternBrocotChoose,
            mallowsChoose, ins, hf, hl, mallowsQStep, sternBrocotChild, mallowsChild] <;>
          simp only [gapMediant] <;> omega
      · obtain ⟨hp, hle⟩ := left_bound hα j
        have hl := not_lt.mpr (mediant_le (sternBrocotInterval α j).1
          (gapMediant (sternBrocotInterval α j)) hp (Nat.add_pos_left hp _) hle (le_of_not_gt hf))
        refine ⟨j + 1, hc', ?_⟩
        simp [aligned, mallowsQ, hq, sternBrocotInterval, sternBrocotRep, sternBrocotChoose,
          mallowsChoose, ins, hf, hl, mallowsQStep, sternBrocotChild, mallowsChild]
        simp only [gapMediant]
        omega

end Helpers

/-- For irrational `α ∈ (0, 1)` and `i ≥ 1`, `φ_SBT(f_{o(i)}(α)) = pf_i(α)`. The vertex
`f_{o(i)}(α)` is encoded by its gap, `pf_i(α)` is the label `⟨p, q⟩` inserted in the gap
`mallowsInterval α (i - 1)`, written as the list `[p, q]`, and `o` is computed on `Q(SB(α))`.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Lemma 1 (`integers-2025-A78-lem-1`). -/
public theorem sternBrocotPhi_oddIndex (α : ℝ) (hα : α ∈ Set.Ioo 0 1) (hirr : Irrational α)
    (i : ℕ) :
    sternBrocotPhi (sternBrocotInterval α (mallowsOddIndex (mallowsQ (sternBrocotRep α)) i)) =
      [(mallowsInsert (mallowsInterval α i).1 (mallowsInterval α i).2).1,
        (mallowsInsert (mallowsInterval α i).1 (mallowsInterval α i).2).2]
    := by
  have hpos : 0 < α := lt_of_le_of_ne hα.1.le hirr.ne_zero.symm
  obtain ⟨j, hc, he, hs⟩ := match_gaps hpos i
  have ho : oddAt α j := hs.imp And.left And.left
  have hj : mallowsOddIndex (mallowsQ (sternBrocotRep α)) i = j := by
    change Nat.nth (oddAt α) i = j
    rw [← hc, Nat.nth_count ho]
  rw [hj, ← he, sternBrocotPhi]
  rcases hs with ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
  · rw [insert_even _ ha, ite_eq_right (by simp only [gapMediant]; omega)]
  · rw [insert_odd _ ha, ite_eq_left (by simp only [gapMediant]; omega)]

end

end MetaMathlibExt
