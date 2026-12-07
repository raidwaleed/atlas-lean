/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic
import MathlibExt.Combinatorics.Words.MetaAutomaticOneDFAO
import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesComplete
import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityFormula

namespace MetaMathlibExt.Test

open MetaMathlibExt

/-! ### Positive tests for all promoted public theorems -/

/-- Positive test for `metaAutomaticOne_small`: checks the full 16-term prefix and nonzero
entries. -/
example : (List.range 16).map metaAutomaticOne =
    [false, true, true, false, true, false, true, false, true, false, true, false, false,
      true, false, true] ∧ metaAutomaticOne 13 = true := by
  refine ⟨metaAutomaticOne_small, ?_⟩
  have h := congrArg (fun l => l[13]?) metaAutomaticOne_small
  simpa using h

/-- Positive test for `isKAutomaticSequence_of_digit_recurrence`: proves `4`-automaticity of
the `3`-valued sequence `n ↦ n mod 3` from its base-`4` digit recurrence
`(4n + j) % 3 = (n + j) % 3`. -/
example : IsKAutomaticSequence 4 (fun n => Fin.ofNat 3 n) := by
  refine isKAutomaticSequence_of_digit_recurrence (fun n => Fin.ofNat 3 n) 4 (by decide) 0 0 0 0
    (fun j g => Fin.ofNat 3 ((g (Sum.inl 0)).val + j)) ?_
  intro n _ j _
  apply Fin.ext
  simp only [Sum.elim_inl, Fin.val_zero, Nat.add_zero, Nat.sub_zero, Fin.ofNat, Fin.val_mk]
  omega

/-- Positive test for `metaAutomaticOne_morphism_coding`: evaluates nonzero terms of the fixed
point `w` and confirms the parity coding at `n = 6`. -/
example : ∃ w : ℕ → ℕ, w 0 = 0 ∧ w 1 = 1 ∧ w 3 = 2 ∧ w 6 = 3 ∧
    metaAutomaticOne 6 = true := by
  obtain ⟨w, hw0, hwstep, hwout⟩ := metaAutomaticOne_morphism_coding
  have hw1 : w 1 = 1 := by simpa [hw0] using hwstep 0 1 (by decide)
  have hw3 : w 3 = 2 := by simpa [hw0] using hwstep 0 3 (by decide)
  have hw6 : w 6 = 3 := by simpa [hw1] using hwstep 1 2 (by decide)
  refine ⟨w, hw0, hw1, hw3, hw6, ?_⟩
  rw [hwout 6, hw6]
  rfl

/-- Positive test for `metaAutomaticTwo_affine`: checks the affine recurrence at `n = 1`
(producing nonzero values at `4, 5, 6, 7`) and `4`-automaticity of `ℳ₂`. -/
example :
    let s : ℕ → Bool × Bool :=
      fun m => (metaAutomaticTwo m, metaAutomaticTwo (2 * m + (metaAutomaticTwo m).toNat))
    s 1 = (true, false) ∧ s 4 = (false, true) ∧ s 5 = (true, true) ∧
      IsKAutomaticSequence 4 metaAutomaticTwo := by
  intro s
  obtain ⟨hrec, hauto, _⟩ := metaAutomaticTwo_affine s (fun _ => rfl)
  have hs1 : s 1 = (true, false) := by
    have hm0 : metaAutomaticTwo 0 = false := by
      have h := congrArg (fun l => l[0]?) metaAutomaticTwo_small
      simpa using h
    have h0 : s 0 = (false, false) := by simp [s, hm0]
    have h1 := (hrec 0).2.1
    simpa [h0] using h1
  obtain ⟨h4, h5, _, _⟩ := hrec 1
  refine ⟨hs1, ?_, ?_, hauto⟩
  · simpa [hs1] using h4
  · simpa [hs1] using h5

/-- Positive test for `rightSpecial_count_regular`: applies both the `k`-regularity conclusion
(to `ℳ₁`) and the bounded `k`-automaticity conclusion (to the `2`-automatic word `n ↦ (n = 1)`
which has a nonzero right-special count `#RS(1) = 1` and global bound `C = 1`). -/
example :
    IsKRegularSequence 4 (fun n => ((rightSpecialFactors metaAutomaticOne n).ncard : ℤ)) ∧
    (rightSpecialFactors (fun n => decide (n = 1)) 1).ncard = 1 ∧
    IsKAutomaticSequence 2
      (fun n => Fin.ofNat 2 (rightSpecialFactors (fun m => decide (m = 1)) n).ncard) := by
  have h1 := (rightSpecial_count_regular 4 metaAutomaticOne metaAutomaticOne_dfao.1).1
  let b : ℕ → Bool := fun n => decide (n = 1)
  have hb_auto : IsKAutomaticSequence 2 b := by
    refine isKAutomaticSequence_of_digit_recurrence b 2 (by decide) 0 0 0 1
      (fun _ _ => false) ?_
    intro n hn j hj
    simp only [b, decide_eq_false_iff_not]
    omega
  have hb_rs1 : rightSpecialFactors b 1 = {fun _ => false} := by
    ext u
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hu
      obtain ⟨i, hi⟩ := hu true
      have hlast := congrFun hi (Fin.last 1)
      simp only [Fin.snoc_last, InfiniteWord.factor_apply, Fin.val_last, b,
        decide_eq_true_eq] at hlast
      have hi0 : i = 0 := by omega
      funext j
      have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      have h0 := congrFun hi (Fin.castSucc 0)
      simpa [hi0, b] using h0.symm
    · rintro rfl c
      cases c
      · refine ⟨2, funext fun j => ?_⟩
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.snoc_last]; simp [b]
        · have hi : i = 0 := Fin.eq_zero i
          subst hi
          simp [b]
      · refine ⟨0, funext fun j => ?_⟩
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.snoc_last]; simp [b]
        · have hi : i = 0 := Fin.eq_zero i
          subst hi
          simp [b]
  have hb_card1 : (rightSpecialFactors b 1).ncard = 1 := by
    rw [hb_rs1, Set.ncard_singleton]
  have hb_le : ∀ n, (rightSpecialFactors b n).ncard ≤ 1 := by
    intro n
    rcases n with _ | _ | n
    · have hsub : rightSpecialFactors b 0 ⊆ Set.univ := Set.subset_univ _
      calc (rightSpecialFactors b 0).ncard
          ≤ (Set.univ : Set (Fin 0 → Bool)).ncard := Set.ncard_le_ncard hsub
        _ = 1 := by simp [Set.ncard_univ]
    · rw [hb_card1]
    · have hempty : rightSpecialFactors b (n + 2) = ∅ := by
        ext u
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hu
        obtain ⟨i, hi⟩ := hu true
        have hlast := congrFun hi (Fin.last (n + 2))
        simp only [Fin.snoc_last, InfiniteWord.factor_apply, Fin.val_last, b,
          decide_eq_true_eq] at hlast
        omega
      rw [hempty, Set.ncard_empty]
      omega
  exact ⟨h1, hb_card1, (rightSpecial_count_regular 2 b hb_auto).2 1 hb_le⟩

/-- Positive test for `metaAutomaticTwo_complexity_two_pow`: checks both divisibility branches
(`k = 3` and `k = 4`) and the recurrence `p(2^(k+3)) = 8 * p(2^k) + 14`. -/
example :
    wordFactorComplexity metaAutomaticTwo (2 ^ 3) = 18 ∧
    wordFactorComplexity metaAutomaticTwo (2 ^ 6) = 158 ∧
    wordFactorComplexity metaAutomaticTwo (2 ^ 4) = 46 ∧
    wordFactorComplexity metaAutomaticTwo (2 ^ 7) = 382 := by
  obtain ⟨h3d, _, h3r⟩ := metaAutomaticTwo_complexity_two_pow 3 (by decide)
  obtain ⟨_, h4nd, h4r⟩ := metaAutomaticTwo_complexity_two_pow 4 (by decide)
  have h8 : wordFactorComplexity metaAutomaticTwo (2 ^ 3) = 18 := by
    simpa using h3d (by decide)
  have h64 : wordFactorComplexity metaAutomaticTwo (2 ^ 6) = 158 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, h3r, h8]
  have h16 : wordFactorComplexity metaAutomaticTwo (2 ^ 4) = 46 := by
    simpa using h4nd (by decide)
  have h128 : wordFactorComplexity metaAutomaticTwo (2 ^ 7) = 382 := by
    rw [show (7 : ℕ) = 4 + 3 by decide, h4r, h16]
  exact ⟨h8, h64, h16, h128⟩

/-! ### Negative boundary tests -/

/-- Genuine negative boundary test for `metaAutomaticTwo_complexity_two_pow`: at `k = 0`
(violating `3 ≤ k`), `3 ∣ 0` holds, yet BOTH the closed form `5 * 2^(k-1) - 2 = 3` and the
recurrence `p(2^(k+3)) = 8 * p(2^k) + 14` fail (`p(1) = 2 ≠ 3` and `p(8) = 18 ≠ 30`). -/
example :
    3 ∣ (0 : ℕ) ∧
    wordFactorComplexity metaAutomaticTwo (2 ^ 0) ≠ 5 * 2 ^ (0 - 1) - 2 ∧
    wordFactorComplexity metaAutomaticTwo (2 ^ (0 + 3)) ≠
      8 * wordFactorComplexity metaAutomaticTwo (2 ^ 0) + 14 := by
  have hp1 : wordFactorComplexity metaAutomaticTwo 1 = 2 := metaAutomaticTwo_complexity_formula.1
  have hp8 : wordFactorComplexity metaAutomaticTwo 8 = 18 := by
    simpa using (metaAutomaticTwo_complexity_two_pow 3 (by decide)).1 (by decide)
  refine ⟨dvd_zero 3, ?_, ?_⟩
  · simp [hp1]
  · simp [hp1, hp8]

/-- Genuine negative boundary test for `isKAutomaticSequence_of_digit_recurrence`: when `q = 1`
(violating `2 ≤ q`), the digit recurrence holds trivially for every sequence, yet
`IsKAutomaticSequence 1` is false. -/
example :
    (∀ n, 0 ≤ n → ∀ j, j < 1 ^ (0 + 1) →
      (fun _ : ℕ => false) (1 ^ (0 + 1) * n + j) = false) ∧
    ¬ IsKAutomaticSequence 1 (fun _ : ℕ => false) := by
  refine ⟨fun _ _ _ _ => rfl, fun h => ?_⟩
  have := h.1
  omega

end MetaMathlibExt.Test
