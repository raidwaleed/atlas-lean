/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Bounds.Defs
public import MathlibExt.GameTheory.ImpartialPebblingGame
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-!
# All-N threshold of `(2:1)`-pebbling on `K_n` for even `n`

For even `n ≥ 6`, we classify the P-positions of `(2:1)`-pebbling on the complete graph `K_n` by
the parity of the total. A position with odd total `t` is a P-position exactly when it belongs to
one of six families (`OddP`): every pile holds at most one pebble (`AllLeOne`), a single pile of
five (`t = 5 ∧ SingleFive`), one pile of two and all other piles of one (`TwoOnes`, total `n + 1`),
piles of five and zero and all other piles of one (`FiveOnesZero`, total `n + 3`), two piles of
three, one of zero, and all other piles of one (`ThreeThreeOnesZero`, total `n + 3`), or one pile
of six and all other piles of one (`SixOnes`, total `n + 5`). A position with even total is a
P-position exactly when it has no move into `OddP`.

For even `n ≥ 6` this gives the threshold `n + 7`: every position with odd total `n + 7` lies
outside `OddP` (since `n + 7 > n + 5`) and is therefore an N-position, while `(1, ..., 1, 6)` is a
P-position of total `n + 5`, `(0, ..., 0, n + 6)` (and for `n + 2`, `n + 4`, `n + 6` even totals)
Wait: we also exhibit a P-position for every total `m < n + 7`.

## Main results

* `MetaMathlibExt.isLeast_pebblingAllNTotals_complete_even`: for even `n ≥ 6`, the least total at
  which every `(2:1)`-pebbling position on `K_n` is an N-position is `n + 7`.

## References

* Kayla Barker, Mia DeStefano, Eugene Fiorini, Michael Gohn, Joe Miller, Jacob Roeder, and
  Tony W. H. Wong, *Generalized Impartial Two-player Pebbling Games on `K_3` and `C_4`*,
  Journal of Integer Sequences 27 (2024), Article 24.5.8, Theorem 1(e).
* Eugene Fiorini, Max Lind, Andrew Woldar, and Tony W. H. Wong, *Characterizing Winning
  Positions in the Impartial Two-Player Pebbling Game on Complete Graphs*,
  Journal of Integer Sequences 24 (2021), Article 21.6.4, Theorem 1(e).
-/

namespace MetaMathlibExt

open SpragueGrundy

variable {n : ℕ}

private def AllLeOne (a : Fin n → ℕ) : Prop := ∀ i, a i ≤ 1

private def Bad (a : Fin n → ℕ) : Prop :=
  ∃ i, (a i = 2 ∨ a i = 3) ∧ (∀ k, k ≠ i → a k ≤ 1) ∧ ∃ j, a j = 0

private def SingleFive (a : Fin n → ℕ) : Prop := ∃ i, a i = 5 ∧ ∀ k, k ≠ i → a k = 0

private def FourTwo (a : Fin n → ℕ) : Prop :=
  ∃ i j, a i = 4 ∧ a j = 2 ∧ ∀ k, k ≠ i → k ≠ j → a k = 0

private def TwoOnes (a : Fin n → ℕ) : Prop :=
  ∃ i, a i = 2 ∧ ∀ k, k ≠ i → a k = 1

private def FiveOnesZero (a : Fin n → ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ a i = 5 ∧ a j = 0 ∧ ∀ k, k ≠ i → k ≠ j → a k = 1

private def ThreeThreeOnesZero (a : Fin n → ℕ) : Prop :=
  ∃ i j z, i ≠ j ∧ i ≠ z ∧ j ≠ z ∧ a i = 3 ∧ a j = 3 ∧ a z = 0 ∧
    ∀ k, k ≠ i → k ≠ j → k ≠ z → a k = 1

private def SixOnes (a : Fin n → ℕ) : Prop :=
  ∃ i, a i = 6 ∧ ∀ k, k ≠ i → a k = 1

private def OddP (t : ℕ) (a : Fin n → ℕ) : Prop :=
  AllLeOne a ∨ (t = 5 ∧ SingleFive a) ∨ TwoOnes a ∨
    FiveOnesZero a ∨ ThreeThreeOnesZero a ∨ SixOnes a

private def BigOddP (a : Fin n → ℕ) : Prop :=
  TwoOnes a ∨ FiveOnesZero a ∨ ThreeThreeOnesZero a ∨ SixOnes a

private def NoOddPMove (b : Fin n → ℕ) : Prop :=
  ∀ c ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 b, ¬ OddP (∑ k, c k) c

private theorem step_mem {a : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) (hi : 2 ≤ a i) :
    pebblingStep 1 a i j ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a :=
  (mem_pebblingMoves _ _ _ _).2 ⟨i, j, hij, hi, rfl⟩

private theorem step_src {a : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) :
    pebblingStep 1 a i j i = a i - 2 := by
  simp [pebblingStep_apply, hij]

private theorem step_tgt (a : Fin n → ℕ) (i j : Fin n) : pebblingStep 1 a i j j = a j + 1 := by
  simp [pebblingStep_apply]

private theorem step_other {a : Fin n → ℕ} {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    pebblingStep 1 a i j k = a k := by
  simp [pebblingStep_apply, hki, hkj]

private theorem forall_step {a : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) {P : ℕ → Prop}
    (hi : P (a i - 2)) (hj : P (a j + 1)) (ho : ∀ k, k ≠ i → k ≠ j → P (a k)) (k : Fin n) :
    P (pebblingStep 1 a i j k) := by
  by_cases hki : k = i
  · subst hki; rwa [step_src hij]
  by_cases hkj : k = j
  · subst hkj; rwa [step_tgt]
  · rw [step_other hki hkj]; exact ho k hki hkj

private theorem move_total {a b : Fin n → ℕ}
    (hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a) : (∑ k, b k) + 1 = ∑ k, a k := by
  obtain ⟨i, j, hij, hi, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
  exact sum_pebblingStep_add_one 1 a hij.ne hi

private theorem not_bad_of_two {b : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) (hi : 2 ≤ b i)
    (hj : 2 ≤ b j) : ¬ Bad b := by
  rintro ⟨k, -, hk, -⟩
  by_cases hik : i = k
  · subst hik; have := hk j (Ne.symm hij); omega
  · have := hk i hik; omega

private theorem not_bad_of_four {b : Fin n → ℕ} {i : Fin n} (hi : 4 ≤ b i) : ¬ Bad b := by
  rintro ⟨k, hk2, hk, -⟩
  by_cases hik : i = k
  · subst hik; omega
  · have := hk i hik; omega

private theorem not_bad_of_pos {b : Fin n → ℕ} (hb : ∀ k, b k ≠ 0) : ¬ Bad b := by
  rintro ⟨-, -, -, j, hj⟩
  exact hb j hj

private theorem not_bad_of_allLeOne {b : Fin n → ℕ} (hb : AllLeOne b) : ¬ Bad b := by
  rintro ⟨k, hk2, -, -⟩
  have := hb k; omega

private theorem bad_iff_exists (a : Fin n → ℕ) :
    Bad a ↔ ∃ b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a, AllLeOne b := by
  constructor
  · rintro ⟨i, hi, hrest, j, hj⟩
    have hij : i ≠ j := by rintro rfl; omega
    exact ⟨_, step_mem hij (by omega),
      forall_step (P := (· ≤ 1)) hij (by omega) (by omega) fun k hki _ => hrest k hki⟩
  · rintro ⟨b, hb, hall⟩
    obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
    have h1 := hall s; have h2 := hall t
    rw [step_src hst] at h1; rw [step_tgt] at h2
    refine ⟨s, by omega, fun k hks => ?_, t, by omega⟩
    by_cases hkt : k = t
    · subst hkt; omega
    · have := hall k; rwa [step_other hks hkt] at this

private theorem not_fourTwo_of_ne_four {b : Fin n → ℕ} (hb : ∀ k, b k ≠ 4) : ¬ FourTwo b := by
  rintro ⟨i, -, hi, -, -⟩; exact hb i hi

private theorem not_fourTwo_of_ne_two {b : Fin n → ℕ} (hb : ∀ k, b k ≠ 2) : ¬ FourTwo b := by
  rintro ⟨-, j, -, hj, -⟩; exact hb j hj

private theorem not_fourTwo_of_five {b : Fin n → ℕ} {i : Fin n} (hi : 5 ≤ b i) :
    ¬ FourTwo b := by
  rintro ⟨k, l, hk, hl, h0⟩
  by_cases hik : i = k
  · subst hik; omega
  by_cases hil : i = l
  · subst hil; omega
  have := h0 i hik hil; omega

private theorem not_fourTwo_of_three_ne_zero {b : Fin n → ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : b i ≠ 0) (hj : b j ≠ 0) (hk : b k ≠ 0) : ¬ FourTwo b := by
  rintro ⟨p, q, hp, hq, h0⟩
  by_cases hip : i = p
  · by_cases hjp : j = p
    · exact hij (by rw [hip, hjp])
    · by_cases hkp : k = p
      · exact hik (by rw [hip, hkp])
      · by_cases hjq : j = q
        · subst hjq; exact hk (h0 k hkp (Ne.symm hjk))
        · exact hj (h0 j hjp hjq)
  · by_cases hjp : j = p
    · by_cases hkp : k = p
      · exact hjk (by rw [hjp, hkp])
      · by_cases hiq : i = q
        · subst hiq; exact hk (h0 k hkp (Ne.symm hik))
        · exact hi (h0 i hip hiq)
    · by_cases hiq : i = q
      · subst hiq; exact hj (h0 j hjp (Ne.symm hij))
      · exact hi (h0 i hip hiq)

private theorem not_fourTwo_of_pos (hn : 3 ≤ n) {b : Fin n → ℕ} (hb : ∀ k, b k ≠ 0) :
    ¬ FourTwo b := by
  obtain ⟨k, h0k, h1k⟩ := Fin.exists_ne_and_ne_of_two_lt ⟨0, by omega⟩ ⟨1, by omega⟩ hn
  exact not_fourTwo_of_three_ne_zero (by simp) (Ne.symm h0k) (Ne.symm h1k)
    (hb _) (hb _) (hb _)

private theorem fourTwo_iff_exists (a : Fin n → ℕ) :
    FourTwo a ↔ ∃ b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a, SingleFive b := by
  constructor
  · rintro ⟨i, j, hi, hj, h0⟩
    have hji : j ≠ i := by rintro rfl; omega
    refine ⟨_, step_mem hji (by omega), i, by rw [step_tgt]; omega, fun k hki => ?_⟩
    by_cases hkj : k = j
    · subst hkj; rw [step_src hji]; omega
    · rw [step_other hkj hki]; exact h0 k hki hkj
  · rintro ⟨b, hb, p, hp, h0⟩
    obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
    have htp : t = p := by
      by_contra htp
      have := h0 t htp; rw [step_tgt] at this; omega
    subst htp
    have hsv := h0 s hst; rw [step_src hst] at hsv; rw [step_tgt] at hp
    refine ⟨t, s, by omega, by omega, fun k hkt hks => ?_⟩
    have := h0 k hkt; rwa [step_other hks hkt] at this

private theorem bigOddP_at_most_one_zero {c : Fin n → ℕ} (hc : BigOddP c)
    {z₁ z₂ : Fin n} (h12 : z₁ ≠ z₂) (hz₁ : c z₁ = 0) (hz₂ : c z₂ = 0) : False := by
  rcases hc with ⟨i, hi, ho⟩ | ⟨i, j, hij, hi, hj, ho⟩ |
    ⟨i, j, z, hij, hiz, hjz, hi, hj, hz, ho⟩ | ⟨i, hi, ho⟩
  · by_cases h : z₁ = i
    · subst h; omega
    · have := ho z₁ h; omega
  · by_cases h1 : z₁ = i
    · subst h1; omega
    by_cases h1j : z₁ = j
    · subst h1j
      by_cases h2i : z₂ = i
      · subst h2i; omega
      · have := ho z₂ h2i (Ne.symm h12); omega
    · have := ho z₁ h1 h1j; omega
  · by_cases h1i : z₁ = i
    · subst h1i; omega
    by_cases h1j : z₁ = j
    · subst h1j; omega
    by_cases h1z : z₁ = z
    · subst h1z
      by_cases h2i : z₂ = i
      · subst h2i; omega
      by_cases h2j : z₂ = j
      · subst h2j; omega
      · have := ho z₂ h2i h2j (Ne.symm h12); omega
    · have := ho z₁ h1i h1j h1z; omega
  · by_cases h : z₁ = i
    · subst h; omega
    · have := ho z₁ h; omega

private theorem bigOddP_le_six {c : Fin n → ℕ} (hc : BigOddP c) (i : Fin n) : c i ≤ 6 := by
  rcases hc with ⟨p, hp, ho⟩ | ⟨p, q, hpq, hp, hq, ho⟩ |
    ⟨p, q, z, _, _, _, hp, hq, hz, ho⟩ | ⟨p, hp, ho⟩
  · by_cases h : i = p <;> [subst h; have := ho i h] <;> omega
  · by_cases h1 : i = p; · subst h1; omega
    by_cases h2 : i = q; · subst h2; omega
    have := ho i h1 h2; omega
  · by_cases h1 : i = p; · subst h1; omega
    by_cases h2 : i = q; · subst h2; omega
    by_cases h3 : i = z; · subst h3; omega
    have := ho i h1 h2 h3; omega
  · by_cases h : i = p <;> [subst h; have := ho i h] <;> omega

private theorem bigOddP_at_most_two_ge2 {c : Fin n → ℕ} (hc : BigOddP c)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 2 ≤ c i) (hj : 2 ≤ c j) (hk : 2 ≤ c k) : False := by
  rcases hc with ⟨p, hp, ho⟩ | ⟨p, q, hpq, hp, hq, ho⟩ |
    ⟨p, q, z, _, _, _, hp, hq, hz, ho⟩ | ⟨p, hp, ho⟩
  · by_cases h : i = p
    · subst h; have := ho j (Ne.symm hij); omega
    · have := ho i h; omega
  · by_cases hip : i = p
    · subst hip
      by_cases hjq : j = q
      · subst hjq; omega
      · have := ho j (Ne.symm hij) hjq; omega
    · by_cases hiq : i = q
      · subst hiq; omega
      · have := ho i hip hiq; omega
  · by_cases hip : i = p <;> by_cases hjp : j = p
    · exact hij (hip.trans hjp.symm)
    · subst hip
      by_cases hjq : j = q
      · subst hjq
        by_cases hkp : k = i; · exact hik hkp.symm
        by_cases hkq : k = j; · exact hjk hkq.symm
        by_cases hkz : k = z; · subst hkz; omega
        have := ho k hkp hkq hkz; omega
      · by_cases hjz : j = z; · subst hjz; omega
        have := ho j (Ne.symm hij) hjq hjz; omega
    · subst hjp
      by_cases hiq : i = q
      · subst hiq
        by_cases hkp : k = j; · exact hjk hkp.symm
        by_cases hkq : k = i; · exact hik hkq.symm
        by_cases hkz : k = z; · subst hkz; omega
        have := ho k hkp hkq hkz; omega
      · by_cases hiz : i = z; · subst hiz; omega
        have := ho i hij hiq hiz; omega
    · by_cases hiq : i = q
      · subst hiq
        by_cases hjp' : j = p; · exact absurd hjp' hjp
        by_cases hjq : j = i; · exact hij hjq.symm
        by_cases hjz : j = z; · subst hjz; omega
        have := ho j hjp hjq hjz; omega
      · by_cases hiz : i = z; · subst hiz; omega
        have := ho i hip hiq hiz; omega
  · by_cases h : i = p
    · subst h; have := ho j (Ne.symm hij); omega
    · have := ho i h; omega

private theorem bigOddP_four_implies_unique_ge2 {c : Fin n → ℕ} (hc : BigOddP c)
    {i : Fin n} (hi : 4 ≤ c i) {j : Fin n} (hji : j ≠ i) : c j ≤ 1 := by
  rcases hc with ⟨p, hp, ho⟩ | ⟨p, q, hpq, hp, hq, ho⟩ |
    ⟨p, q, z, _, _, _, hp, hq, hz, ho⟩ | ⟨p, hp, ho⟩
  · by_cases h : i = p <;> [subst h; have := ho i h] <;> omega
  · have hip : i = p := by
      by_contra h
      by_cases hiq : i = q
      · subst hiq; omega
      · have := ho i h hiq; omega
    subst hip
    by_cases hjq : j = q
    · subst hjq; omega
    · exact le_of_eq (ho j hji hjq)
  · by_cases hip : i = p; · subst hip; omega
    by_cases hiq : i = q; · subst hiq; omega
    by_cases hiz : i = z; · subst hiz; omega
    have := ho i hip hiq hiz; omega
  · have hip : i = p := by
      by_contra h; have := ho i h; omega
    subst hip
    exact le_of_eq (ho j hji)

private theorem no_bigOddP_of_nine {b : Fin n → ℕ} {i : Fin n} (hi : 9 ≤ b i)
    {c : Fin n → ℕ} (hc : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 b) : ¬ BigOddP c := by
  intro hbig
  obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
  have hle := bigOddP_le_six hbig i
  by_cases his : i = s
  · subst his; rw [step_src hst] at hle; omega
  by_cases hit : i = t
  · subst hit; rw [step_tgt] at hle; omega
  · rw [step_other his hit] at hle; omega

private theorem no_bigOddP_of_three_zeros {b : Fin n → ℕ} {z₁ z₂ z₃ : Fin n}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (hz₁ : b z₁ = 0) (hz₂ : b z₂ = 0) (hz₃ : b z₃ = 0)
    {c : Fin n → ℕ} (hc : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 b) : ¬ BigOddP c := by
  intro hbig
  obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
  have hzs₁ : z₁ ≠ s := by rintro rfl; omega
  have hzs₂ : z₂ ≠ s := by rintro rfl; omega
  have hzs₃ : z₃ ≠ s := by rintro rfl; omega
  by_cases ht1 : t = z₁
  · subst ht1
    exact bigOddP_at_most_one_zero hbig h23
      (by rw [step_other hzs₂ (Ne.symm h12), hz₂])
      (by rw [step_other hzs₃ (Ne.symm h13), hz₃])
  · by_cases ht2 : t = z₂
    · subst ht2
      exact bigOddP_at_most_one_zero hbig h13
        (by rw [step_other hzs₁ h12, hz₁])
        (by rw [step_other hzs₃ (Ne.symm h23), hz₃])
    · exact bigOddP_at_most_one_zero hbig h12
        (by rw [step_other hzs₁ (Ne.symm ht1), hz₁])
        (by rw [step_other hzs₂ (Ne.symm ht2), hz₂])

private theorem no_bigOddP_of_four_ge2 {b : Fin n → ℕ} {p₁ p₂ p₃ p₄ : Fin n}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄)
    (h1 : 2 ≤ b p₁) (h2 : 2 ≤ b p₂) (h3 : 2 ≤ b p₃) (h4 : 2 ≤ b p₄)
    {c : Fin n → ℕ} (hc : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 b) : ¬ BigOddP c := by
  intro hbig
  obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
  have hge (k : Fin n) (hks : k ≠ s) (hk : 2 ≤ b k) : 2 ≤ pebblingStep 1 b s t k := by
    by_cases hkt : k = t
    · subst hkt; rw [step_tgt]; omega
    · rw [step_other hks hkt]; exact hk
  by_cases hs1 : s = p₁
  · exact bigOddP_at_most_two_ge2 hbig h23 h24 h34
      (hge p₂ (hs1 ▸ h12.symm) h2) (hge p₃ (hs1 ▸ h13.symm) h3) (hge p₄ (hs1 ▸ h14.symm) h4)
  by_cases hs2 : s = p₂
  · exact bigOddP_at_most_two_ge2 hbig h13 h14 h34
      (hge p₁ (Ne.symm hs1) h1) (hge p₃ (hs2 ▸ h23.symm) h3) (hge p₄ (hs2 ▸ h24.symm) h4)
  by_cases hs3 : s = p₃
  · exact bigOddP_at_most_two_ge2 hbig h12 h14 h24
      (hge p₁ (Ne.symm hs1) h1) (hge p₂ (Ne.symm hs2) h2) (hge p₄ (hs3 ▸ h34.symm) h4)
  · exact bigOddP_at_most_two_ge2 hbig h12 h13 h23
      (hge p₁ (Ne.symm hs1) h1) (hge p₂ (Ne.symm hs2) h2) (hge p₃ (Ne.symm hs3) h3)

private theorem no_bigOddP_of_two_ge4 {b : Fin n → ℕ} {p₁ p₂ : Fin n}
    (h12 : p₁ ≠ p₂) (h1 : 4 ≤ b p₁) (h2 : 4 ≤ b p₂)
    {c : Fin n → ℕ} (hc : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 b) : ¬ BigOddP c := by
  intro hbig
  obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
  by_cases hs1 : s = p₁
  · have h4 : 4 ≤ pebblingStep 1 b s t p₂ := by
      by_cases ht2 : p₂ = t
      · subst ht2; rw [step_tgt]; omega
      · rw [step_other (hs1 ▸ h12.symm) ht2]; exact h2
    have := bigOddP_four_implies_unique_ge2 hbig h4 h12
    rw [← hs1, step_src hst, hs1] at this; omega
  · have h4 : 4 ≤ pebblingStep 1 b s t p₁ := by
      by_cases ht1 : p₁ = t
      · subst ht1; rw [step_tgt]; omega
      · rw [step_other (Ne.symm hs1) ht1]; exact h1
    have := bigOddP_four_implies_unique_ge2 hbig h4 h12.symm
    by_cases hs2 : s = p₂
    · rw [← hs2, step_src hst, hs2] at this; omega
    · by_cases ht2 : p₂ = t
      · subst ht2; rw [step_tgt] at this; omega
      · rw [step_other (Ne.symm hs2) ht2] at this; omega

private theorem no_bigOddP_of_three_ge2_four {b : Fin n → ℕ} {p₁ p₂ p₃ : Fin n}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (h1 : 4 ≤ b p₁) (h2 : 2 ≤ b p₂) (h3 : 2 ≤ b p₃)
    {c : Fin n → ℕ} (hc : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 b) : ¬ BigOddP c := by
  intro hbig
  obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
  have hge (k : Fin n) (hks : k ≠ s) (hk : 2 ≤ b k) : 2 ≤ pebblingStep 1 b s t k := by
    by_cases hkt : k = t
    · subst hkt; rw [step_tgt]; omega
    · rw [step_other hks hkt]; exact hk
  by_cases hs1 : s = p₁
  · exact bigOddP_at_most_two_ge2 hbig h12 h13 h23
      (by rw [← hs1, step_src hst, hs1]; omega)
      (hge p₂ (hs1 ▸ h12.symm) h2) (hge p₃ (hs1 ▸ h13.symm) h3)
  · have h4 : 4 ≤ pebblingStep 1 b s t p₁ := by
      by_cases ht1 : p₁ = t
      · subst ht1; rw [step_tgt]; omega
      · rw [step_other (Ne.symm hs1) ht1]; exact h1
    by_cases hs2 : s = p₂
    · have := bigOddP_four_implies_unique_ge2 hbig h4 h13.symm
      have hge3 := hge p₃ (hs2 ▸ h23.symm) h3; omega
    · have := bigOddP_four_implies_unique_ge2 hbig h4 h12.symm
      have hge2 := hge p₂ (Ne.symm hs2) h2; omega

private theorem bigOddP_step_of_pos {b : Fin n → ℕ} (hb : ∀ k, b k ≠ 0)
    {s t : Fin n} (hst : s ≠ t) (hs : 2 ≤ b s) (hbig : BigOddP (pebblingStep 1 b s t)) :
    b s = 2 ∨ (b s = 3 ∧ b t = 1 ∧ ∀ k, k ≠ s → k ≠ t → b k = 1) ∨
      (b s = 3 ∧ b t = 5 ∧ ∀ k, k ≠ s → k ≠ t → b k = 1) := by
  rcases hbig with ⟨i, hi, ho⟩ | ⟨i, j, hij, hi, hj, ho⟩ |
    ⟨i, j, z, hij, hiz, hjz, hi, hj, hz, ho⟩ | ⟨i, hi, ho⟩
  · have hit : i = t := by
      by_contra h
      have := ho t (Ne.symm h); rw [step_tgt] at this; have := hb t; omega
    subst hit
    have hs1 := ho s hst; rw [step_src hst] at hs1; rw [step_tgt] at hi
    right; left
    refine ⟨?_, by omega, fun k hks hkt => ?_⟩
    · have h2 : 2 ≤ b s := by
        by_contra h
        have := ho s hst; rw [step_src hst] at this; omega
      omega
    · have := ho k hkt; rwa [step_other hks hkt] at this
  · have hzs : j = s := by
      by_contra h
      by_cases hjt : j = t
      · subst hjt; rw [step_tgt] at hj; omega
      · rw [step_other h hjt] at hj; exact hb j hj
    left; rw [hzs] at hj; rw [step_src hst] at hj; omega
  · have hzs : z = s := by
      by_contra h
      by_cases hzt : z = t
      · subst hzt; rw [step_tgt] at hz; omega
      · rw [step_other h hzt] at hz; exact hb z hz
    left; rw [hzs] at hz; rw [step_src hst] at hz; omega
  · have hit : i = t := by
      by_contra h
      have := ho t (Ne.symm h); rw [step_tgt] at this; have := hb t; omega
    subst hit
    have hs1 := ho s hst; rw [step_src hst] at hs1; rw [step_tgt] at hi
    right; right
    refine ⟨?_, by omega, fun k hks hkt => ?_⟩
    · by_contra h
      have := ho s hst; rw [step_src hst] at this; omega
    · have := ho k hkt; rwa [step_other hks hkt] at this

private theorem no_oddP_of_pos (hn : 3 ≤ n) {b : Fin n → ℕ} (hb : ∀ k, b k ≠ 0)
    (hno2 : ∀ k, b k ≠ 2) (hge2 : ∃ i j, i ≠ j ∧ 2 ≤ b i ∧ 2 ≤ b j)
    (h53 : ¬ ∃ i j, i ≠ j ∧ b i = 5 ∧ b j = 3) : NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact not_bad_of_pos hb ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · exact not_fourTwo_of_pos hn hb ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  · obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
    rcases bigOddP_step_of_pos hb hst hs hbig with hs2 | ⟨hs3, ht1, ho⟩ | ⟨hs3, ht5, ho⟩
    · exact hno2 s hs2
    · obtain ⟨i, j, hij, hi, hj⟩ := hge2
      by_cases his : i = s <;> by_cases hjs : j = s
      · exact hij (his.trans hjs.symm)
      · by_cases hjt : j = t
        · subst hjt; omega
        · have := ho j hjs hjt; omega
      · by_cases hit : i = t
        · subst hit; omega
        · have := ho i his hit; omega
      · by_cases hit : i = t
        · subst hit; omega
        · have := ho i his hit; omega
    · exact h53 ⟨t, s, hst.symm, ht5, hs3⟩

private theorem no_oddP_of_pos_single_ge7 {b : Fin n → ℕ} (hn : 3 ≤ n) (hb : ∀ k, b k ≠ 0)
    {p : Fin n} (hp : 7 ≤ b p) (ho : ∀ k, k ≠ p → b k ≤ 1) : NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact not_bad_of_pos hb ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · exact not_fourTwo_of_pos hn hb ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  · obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
    have hsp : s = p := by
      by_contra h; have := ho s h; omega
    subst hsp
    rcases bigOddP_step_of_pos hb hst hs hbig with hs2 | ⟨hs3, _, _⟩ | ⟨hs3, _, _⟩ <;> omega

private theorem no_oddP_of_single_ge8 (hn : 3 ≤ n) {b : Fin n → ℕ} {p : Fin n}
    (hp : 8 ≤ b p) (ho : ∀ k, k ≠ p → b k = 0) : NoOddPMove b := by
  intro c hc hodd
  obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
  have hsp : s = p := by by_contra h; have := ho s h; omega
  subst hsp
  have hcs6 : 6 ≤ pebblingStep 1 b s t s := by rw [step_src hst]; omega
  obtain ⟨k, hks, hkt⟩ := Fin.exists_ne_and_ne_of_two_lt s t hn
  have hck0 : pebblingStep 1 b s t k = 0 := by rw [step_other hks hkt, ho k hks]
  rcases hodd with hall | ⟨_, i, hi, hsf⟩ | ⟨i, hi, ho'⟩ | ⟨i, j, hij, hi, hj, ho'⟩ |
    ⟨i, j, z, _, _, _, hi, hj, hz, ho'⟩ | ⟨i, hi, ho'⟩
  · have := hall s; omega
  · by_cases hts : t = s; · exact hst hts.symm
    have hct1 : pebblingStep 1 b s t t = 1 := by rw [step_tgt, ho t hst.symm]
    by_cases hsi : s = i
    · rw [← hsi] at hsf; have := hsf t hst.symm; omega
    · have := hsf s hsi; omega
  · by_cases hsi : s = i
    · rw [← hsi] at hi; omega
    · have := ho' s hsi; omega
  · by_cases hsi : s = i
    · rw [← hsi] at hi; omega
    · by_cases hsj : s = j
      · rw [← hsj] at hj; omega
      · have := ho' s hsi hsj; rw [step_src hst] at this; omega
  · by_cases hsi : s = i
    · rw [← hsi] at hi; omega
    · by_cases hsj : s = j
      · rw [← hsj] at hj; omega
      · by_cases hsz : s = z
        · rw [← hsz] at hz; omega
        · have := ho' s hsi hsj hsz; omega
  · by_cases hki : k = i
    · rw [hki] at hck0; omega
    · have := ho' k hki; omega

private theorem no_oddP_of_nine {b : Fin n → ℕ} {i : Fin n} (hi : 9 ≤ b i) : NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact not_bad_of_four (by omega : 4 ≤ b i) ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · exact not_fourTwo_of_five (by omega : 5 ≤ b i) ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  · exact no_bigOddP_of_nine hi hc hbig

private theorem no_oddP_of_three_zeros {b : Fin n → ℕ} {z₁ z₂ z₃ : Fin n}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (hz₁ : b z₁ = 0) (hz₂ : b z₂ = 0) (hz₃ : b z₃ = 0)
    (hnb : ¬ Bad b) (hnf : ¬ FourTwo b) : NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact hnb ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · exact hnf ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  · exact no_bigOddP_of_three_zeros h12 h13 h23 hz₁ hz₂ hz₃ hc hbig

private theorem no_oddP_of_four_ge2 {b : Fin n → ℕ} {p₁ p₂ p₃ p₄ : Fin n}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄)
    (h1 : 2 ≤ b p₁) (h2 : 2 ≤ b p₂) (h3 : 2 ≤ b p₃) (h4 : 2 ≤ b p₄) : NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact not_bad_of_two h12 h1 h2 ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · exact not_fourTwo_of_three_ne_zero h12 h13 h23 (by omega) (by omega) (by omega)
      ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  · exact no_bigOddP_of_four_ge2 h12 h13 h14 h23 h24 h34 h1 h2 h3 h4 hc hbig

private theorem no_oddP_of_two_ge4 {b : Fin n → ℕ} {p₁ p₂ : Fin n}
    (h12 : p₁ ≠ p₂) (h1 : 4 ≤ b p₁) (h2 : 4 ≤ b p₂) : NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact not_bad_of_two h12 (by omega) (by omega) ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · rcases (fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩ with ⟨i, j, hi, hj, h0⟩
    by_cases h1i : p₁ = i <;> by_cases h2i : p₂ = i
    · exact h12 (h1i.trans h2i.symm)
    · subst h1i
      by_cases h2j : p₂ = j
      · subst h2j; omega
      · have := h0 p₂ h12.symm h2j; omega
    · subst h2i
      by_cases h1j : p₁ = j
      · subst h1j; omega
      · have := h0 p₁ h12 h1j; omega
    · by_cases h1j : p₁ = j
      · subst h1j; omega
      · have := h0 p₁ h1i h1j; omega
  · exact no_bigOddP_of_two_ge4 h12 h1 h2 hc hbig

private theorem no_oddP_of_three_ge2_four {b : Fin n → ℕ} {p₁ p₂ p₃ : Fin n}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (h1 : 4 ≤ b p₁) (h2 : 2 ≤ b p₂) (h3 : 2 ≤ b p₃) : NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact not_bad_of_two h12 (by omega) h2 ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · exact not_fourTwo_of_three_ne_zero h12 h13 h23 (by omega) (by omega) (by omega)
      ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  · exact no_bigOddP_of_three_ge2_four h12 h13 h23 h1 h2 h3 hc hbig

private theorem no_oddP_of_three_ge2 {b : Fin n → ℕ} {p₁ p₂ p₃ : Fin n}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (h1 : 2 ≤ b p₁) (h2 : 2 ≤ b p₂) (h3 : 2 ≤ b p₃)
    (h33 : ∀ c ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 b, ¬ ThreeThreeOnesZero c) :
    NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | ⟨p, hp, ho⟩ | ⟨p, q, hpq, hp, hq, ho⟩ | htri | ⟨p, hp, ho⟩
  · exact not_bad_of_two h12 h1 h2 ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · exact not_fourTwo_of_three_ne_zero h12 h13 h23 (by omega) (by omega) (by omega)
      ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  all_goals
    obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
    have hge (k : Fin n) (hks : k ≠ s) (hk : 2 ≤ b k) : 2 ≤ pebblingStep 1 b s t k := by
      by_cases hkt : k = t
      · subst hkt; rw [step_tgt]; omega
      · rw [step_other hks hkt]; exact hk
  · have h22 (u v : Fin n) (huv : u ≠ v) (hu : 2 ≤ pebblingStep 1 b s t u)
        (hv : 2 ≤ pebblingStep 1 b s t v) : False := by
      by_cases hup : u = p
      · subst hup; have := ho v huv.symm; omega
      · have := ho u hup; omega
    by_cases hs1 : s = p₁
    · exact h22 p₂ p₃ h23 (hge p₂ (hs1 ▸ h12.symm) h2) (hge p₃ (hs1 ▸ h13.symm) h3)
    · by_cases hs2 : s = p₂
      · exact h22 p₁ p₃ h13 (hge p₁ (Ne.symm hs1) h1) (hge p₃ (hs2 ▸ h23.symm) h3)
      · exact h22 p₁ p₂ h12 (hge p₁ (Ne.symm hs1) h1) (hge p₂ (Ne.symm hs2) h2)
  · have h22 (u v : Fin n) (huv : u ≠ v) (hu : 2 ≤ pebblingStep 1 b s t u)
        (hv : 2 ≤ pebblingStep 1 b s t v) : False := by
      by_cases hup : u = p
      · subst hup
        by_cases hvq : v = q
        · subst hvq; omega
        · have := ho v huv.symm hvq; omega
      · by_cases huq : u = q
        · subst huq; omega
        · have := ho u hup huq; omega
    by_cases hs1 : s = p₁
    · exact h22 p₂ p₃ h23 (hge p₂ (hs1 ▸ h12.symm) h2) (hge p₃ (hs1 ▸ h13.symm) h3)
    · by_cases hs2 : s = p₂
      · exact h22 p₁ p₃ h13 (hge p₁ (Ne.symm hs1) h1) (hge p₃ (hs2 ▸ h23.symm) h3)
      · exact h22 p₁ p₂ h12 (hge p₁ (Ne.symm hs1) h1) (hge p₂ (Ne.symm hs2) h2)
  · exact h33 _ (step_mem hst hs) htri
  · have h22 (u v : Fin n) (huv : u ≠ v) (hu : 2 ≤ pebblingStep 1 b s t u)
        (hv : 2 ≤ pebblingStep 1 b s t v) : False := by
      by_cases hup : u = p
      · subst hup; have := ho v huv.symm; omega
      · have := ho u hup; omega
    by_cases hs1 : s = p₁
    · exact h22 p₂ p₃ h23 (hge p₂ (hs1 ▸ h12.symm) h2) (hge p₃ (hs1 ▸ h13.symm) h3)
    · by_cases hs2 : s = p₂
      · exact h22 p₁ p₃ h13 (hge p₁ (Ne.symm hs1) h1) (hge p₃ (hs2 ▸ h23.symm) h3)
      · exact h22 p₁ p₂ h12 (hge p₁ (Ne.symm hs1) h1) (hge p₂ (Ne.symm hs2) h2)

private theorem not_threeThree_of_le_two {b : Fin n → ℕ} (hb : ∀ k, b k ≤ 2)
    (c : Fin n → ℕ) (hc : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 b) :
    ¬ ThreeThreeOnesZero c := by
  obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
  rintro ⟨i, j, _, hij, _, _, hi, hj, _, _⟩
  by_cases hit : i = t
  · have hjt : j ≠ t := fun h => hij (hit.trans h.symm)
    by_cases hjs : j = s
    · rw [hjs] at hj; rw [step_src hst] at hj; have := hb s; omega
    · rw [step_other hjs hjt] at hj; have := hb j; omega
  · by_cases his : i = s
    · rw [his] at hi; rw [step_src hst] at hi; have := hb s; omega
    · rw [step_other his hit] at hi; have := hb i; omega

private theorem exists_three_of_sdiff {S : Finset (Fin n)} (hS : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  have hc_pos : 0 < ((S.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.1 hc_pos
  simp only [Finset.mem_erase] at hc
  exact ⟨a, ha, b, hb, c, hc.2.2, hab, hc.2.1.symm, hc.1.symm⟩

private theorem exists_four_of_sdiff {S : Finset (Fin n)} (hS : 4 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_three_of_sdiff (by omega : 3 ≤ S.card)
  have hd_pos : 0 < (((S.erase a).erase b).erase c).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hbc.symm, Finset.mem_erase.2 ⟨hac.symm, hc⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha]
    omega
  obtain ⟨d, hd⟩ := Finset.card_pos.1 hd_pos
  simp only [Finset.mem_erase] at hd
  exact ⟨a, ha, b, hb, c, hc, d, hd.2.2.2, hab, hac, hd.2.2.1.symm, hbc, hd.2.1.symm, hd.1.symm⟩

private theorem not_threeThree_of_two_zeros_le3 {b : Fin n → ℕ} {u z₁ z₂ : Fin n}
    (hz12 : z₁ ≠ z₂) (hz₁ : b z₁ = 0) (hz₂ : b z₂ = 0)
    (hu3 : b u ≤ 3) (ho : ∀ k, k ≠ u → b k ≤ 2)
    (c : Fin n → ℕ) (hc : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 b) :
    ¬ ThreeThreeOnesZero c := by
  obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
  rintro ⟨i, j, z, hij, hiz, hjz, hi, hj, hz, h1⟩
  have hno2z (a d : Fin n) (had : a ≠ d) (ha : pebblingStep 1 b s t a = 0)
      (hd : pebblingStep 1 b s t d = 0) : False := by
    by_cases haz : a = z
    · subst haz
      by_cases hdi : d = i; · subst hdi; omega
      by_cases hdj : d = j; · subst hdj; omega
      have := h1 d hdi hdj had.symm; omega
    · by_cases hai : a = i; · subst hai; omega
      by_cases haj : a = j; · subst haj; omega
      have := h1 a hai haj haz; omega
  by_cases htz1 : t = z₁
  · subst htz1
    -- `t` was `0`, so `c t = 1`! Hence `i ≠ t` and `j ≠ t`, so `b i, b j ≥ 3`!
    have hne_s (k : Fin n) (hks : k ≠ s) (hk : 3 ≤ pebblingStep 1 b s t k) : k = u := by
      by_cases hkt : k = t
      · subst hkt; rw [step_tgt, hz₁] at hk; omega
      · rw [step_other hks hkt] at hk
        by_contra hku; have := ho k hku; omega
    by_cases his : i = s
    · rw [his] at hi; rw [step_src hst] at hi
      by_cases hiu : s = u
      · rw [hiu] at hi; omega
      · have := ho s hiu; omega
    by_cases hjs : j = s
    · rw [hjs] at hj; rw [step_src hst] at hj
      by_cases hju : s = u
      · rw [hju] at hj; omega
      · have := ho s hju; omega
    exact hij ((hne_s i his (by omega)).trans (hne_s j hjs (by omega)).symm)
  · by_cases htz2 : t = z₂
    · subst htz2
      have hne_s (k : Fin n) (hks : k ≠ s) (hk : 3 ≤ pebblingStep 1 b s t k) : k = u := by
        by_cases hkt : k = t
        · subst hkt; rw [step_tgt, hz₂] at hk; omega
        · rw [step_other hks hkt] at hk
          by_contra hku; have := ho k hku; omega
      by_cases his : i = s
      · rw [his] at hi; rw [step_src hst] at hi
        by_cases hiu : s = u
        · rw [hiu] at hi; omega
        · have := ho s hiu; omega
      by_cases hjs : j = s
      · rw [hjs] at hj; rw [step_src hst] at hj
        by_cases hju : s = u
        · rw [hju] at hj; omega
        · have := ho s hju; omega
      exact hij ((hne_s i his (by omega)).trans (hne_s j hjs (by omega)).symm)
    · have hzs1 : z₁ ≠ s := by rintro rfl; omega
      have hzs2 : z₂ ≠ s := by rintro rfl; omega
      exact hno2z z₁ z₂ hz12
        (by rw [step_other hzs1 (Ne.symm htz1), hz₁])
        (by rw [step_other hzs2 (Ne.symm htz2), hz₂])

private theorem exists_good_move_ge3_other (hn : 6 ≤ n) {a : Fin n → ℕ}
    {p q r s : Fin n} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hmax : ∀ k, a k ≤ a p) (hq : 2 ≤ a q) (hr : 2 ≤ a r) (hs : 2 ≤ a s) :
    ∃ b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a, NoOddPMove b := by
  by_cases hM4 : 4 ≤ a p
  · refine ⟨_, step_mem hpq (by omega), no_oddP_of_four_ge2 hpq hpr hps hqr hqs hrs
      (by rw [step_src hpq]; omega) (by rw [step_tgt]; omega)
      (by rw [step_other hpr.symm hqr.symm]; exact hr)
      (by rw [step_other hps.symm hqs.symm]; exact hs)⟩
  by_cases ho : ∃ o, a o = 1
  · obtain ⟨o, ho1⟩ := ho
    have hop : o ≠ p := by rintro rfl; have := hmax q; omega
    have hpo : p ≠ o := hop.symm
    have hoq : o ≠ q := by rintro rfl; omega
    have hor : o ≠ r := by rintro rfl; omega
    have hos : o ≠ s := by rintro rfl; omega
    refine ⟨_, step_mem hpo (by have := hmax q; omega),
      no_oddP_of_four_ge2 hoq hor hos hqr hqs hrs
        (by rw [step_tgt, ho1]) (by rw [step_other hpq.symm hoq.symm]; exact hq)
        (by rw [step_other hpr.symm hor.symm]; exact hr)
        (by rw [step_other hps.symm hos.symm]; exact hs)⟩
  · push Not at ho
    by_cases hge4 : ∃ u, u ≠ p ∧ u ≠ q ∧ u ≠ r ∧ u ≠ s ∧ 2 ≤ a u
    · obtain ⟨u, hup, huq, hur, hus, hu⟩ := hge4
      refine ⟨_, step_mem hpq (by have := hmax q; omega),
        no_oddP_of_four_ge2 hqr hqs huq.symm hrs hur.symm hus.symm
          (by rw [step_tgt]; omega) (by rw [step_other hpr.symm hqr.symm]; exact hr)
          (by rw [step_other hps.symm hqs.symm]; exact hs)
          (by rw [step_other hup huq]; exact hu)⟩
    · push Not at hge4
      have hother0 (k : Fin n) (hkp : k ≠ p) (hkq : k ≠ q) (hkr : k ≠ r) (hks : k ≠ s) :
          a k = 0 := by
        have := hge4 k hkp hkq hkr hks
        have := ho k
        omega
      have hcard_compl : 2 ≤ (Finset.univ \ {p, q, r, s} : Finset (Fin n)).card := by
        have hle : ({p, q, r, s} : Finset (Fin n)).card ≤ 4 := by
          have h1 := Finset.card_insert_le p {q, r, s}
          have h2 := Finset.card_insert_le q {r, s}
          have h3 := Finset.card_insert_le r {s}
          have h4 : ({s} : Finset (Fin n)).card = 1 := Finset.card_singleton s
          omega
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ :=
        Finset.one_lt_card.1 (by omega : 1 < (Finset.univ \ {p, q, r, s} : Finset (Fin n)).card)
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hz₁ hz₂
      have haz₁ : a z₁ = 0 := hother0 z₁ hz₁.1 hz₁.2.1 hz₁.2.2.1 hz₁.2.2.2
      have haz₂ : a z₂ = 0 := hother0 z₂ hz₂.1 hz₂.2.1 hz₂.2.2.1 hz₂.2.2.2
      by_cases hM2 : a p = 2
      · refine ⟨_, step_mem hpq (by omega),
          no_oddP_of_three_zeros (Ne.symm hz₁.1) (Ne.symm hz₂.1) hz12
            (by rw [step_src hpq]; omega)
            (by rw [step_other hz₁.1 hz₁.2.1, haz₁])
            (by rw [step_other hz₂.1 hz₂.2.1, haz₂])
            (not_bad_of_two hqr (by rw [step_tgt]; omega)
              (by rw [step_other hpr.symm hqr.symm]; omega))
            (not_fourTwo_of_three_ne_zero hqr hqs hrs
              (by rw [step_tgt]; omega) (by rw [step_other hpr.symm hqr.symm]; omega)
              (by rw [step_other hps.symm hqs.symm]; omega))⟩
      · have hp3 : a p = 3 := by have := hmax q; omega
        have hgo {q' r' s' : Fin n} (hpq' : p ≠ q') (hpr' : p ≠ r') (hps' : p ≠ s')
            (hqr' : q' ≠ r') (hqs' : q' ≠ s') (hrs' : r' ≠ s')
            (hq' : 2 ≤ a q') (hr' : 2 ≤ a r') (hs' : 2 ≤ a s')
            (hq3' : a q' = 3) :
            ∃ b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a, NoOddPMove b :=
          ⟨_, step_mem hpq' (by omega),
            no_oddP_of_three_ge2_four hqr' hqs' hrs' (by rw [step_tgt]; omega)
              (by rw [step_other hpr'.symm hqr'.symm]; omega)
              (by rw [step_other hps'.symm hqs'.symm]; omega)⟩
        by_cases h3 : a q = 3 ∨ a r = 3 ∨ a s = 3
        · rcases h3 with hq3 | hr3 | hs3
          · exact hgo hpq hpr hps hqr hqs hrs hq hr hs hq3
          · exact hgo hpr hpq hps hqr.symm hrs hqs hr hq hs hr3
          · exact hgo hps hpq hpr hqs.symm hrs.symm hqr hs hq hr hs3
        · push Not at h3
          refine ⟨_, step_mem hpq (by omega),
            no_oddP_of_three_ge2 hqr hqs hrs (by rw [step_tgt]; omega)
              (by rw [step_other hpr.symm hqr.symm]; omega)
              (by rw [step_other hps.symm hqs.symm]; omega)
              (not_threeThree_of_two_zeros_le3 hz12
                (by rw [step_other hz₁.1 hz₁.2.1, haz₁])
                (by rw [step_other hz₂.1 hz₂.2.1, haz₂])
                (by rw [step_tgt]; have := hmax q; omega)
                fun k hkq => ?_)⟩
          by_cases hkp : k = p
          · rw [hkp, step_src hpq]; omega
          · rw [step_other hkp hkq]
            by_cases hkr : k = r; · rw [hkr]; have := hmax r; omega
            by_cases hks : k = s; · rw [hks]; have := hmax s; omega
            have := hother0 k hkp hkq hkr hks; omega
private theorem no_oddP_of_two_ge2_le2_ge1_zero {b : Fin n → ℕ} {q r z₁ z₂ : Fin n}
    (hqr : q ≠ r) (hz12 : z₁ ≠ z₂) (hz₁ : b z₁ = 0) (hz₂ : b z₂ = 0)
    (hq2 : 2 ≤ b q) (hr2 : 2 ≤ b r) (hle2 : ∀ k, b k ≤ 2) : NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact not_bad_of_two hqr hq2 hr2 ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · exact not_fourTwo_of_ne_four (fun k => by have := hle2 k; omega)
      ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  · obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
    have hzs1 : z₁ ≠ s := by rintro rfl; omega
    have hzs2 : z₂ ≠ s := by rintro rfl; omega
    rcases hbig with ⟨i, hi, ho'⟩ | ⟨i, j, hij, hi, hj, ho'⟩ | htri | ⟨i, hi, ho'⟩
    · by_cases htz1 : t = z₁
      · have hne2 : z₂ ≠ t := fun h => hz12 (htz1.symm.trans h.symm)
        have hz2_eq : pebblingStep 1 b s t z₂ = 0 := by rw [step_other hzs2 hne2, hz₂]
        have := ho' z₂ (by rintro rfl; omega)
        omega
      · have hz1_eq : pebblingStep 1 b s t z₁ = 0 := by rw [step_other hzs1 (Ne.symm htz1), hz₁]
        have := ho' z₁ (by rintro rfl; omega)
        omega
    · have hle3 (k : Fin n) : pebblingStep 1 b s t k ≤ 3 := by
        by_cases hks : k = s; · rw [hks, step_src hst]; have := hle2 s; omega
        by_cases hkt : k = t; · rw [hkt, step_tgt]; have := hle2 t; omega
        · rw [step_other hks hkt]; have := hle2 k; omega
      have := hle3 i; omega
    · exact not_threeThree_of_le_two hle2 _ (step_mem hst hs) htri
    · have hle3 (k : Fin n) : pebblingStep 1 b s t k ≤ 3 := by
        by_cases hks : k = s; · rw [hks, step_src hst]; have := hle2 s; omega
        by_cases hkt : k = t; · rw [hkt, step_tgt]; have := hle2 t; omega
        · rw [step_other hks hkt]; have := hle2 k; omega
      have := hle3 i; omega

private theorem no_oddP_of_pos_two_twos {b : Fin n → ℕ} {q r : Fin n}
    (hqr : q ≠ r) (hb : ∀ k, b k ≠ 0) (hq2 : b q = 2) (hr2 : b r = 2)
    (ho : ∀ k, k ≠ q → k ≠ r → b k = 1) : NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact not_bad_of_pos hb ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · exact not_fourTwo_of_ne_four (fun k => by
      by_cases hkq : k = q; · subst hkq; omega
      by_cases hkr : k = r; · subst hkr; omega
      have := ho k hkq hkr; omega) ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  · obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
    have hsq_or_sr : s = q ∨ s = r := by
      by_contra h; push Not at h; have := ho s h.1 h.2; omega
    wlog hsq : s = q generalizing q r
    · exact this hqr.symm hr2 hq2 (fun k h1 h2 => ho k h2 h1) hsq_or_sr.symm
        (hsq_or_sr.resolve_left hsq)
    subst hsq
    have hle3 (k : Fin n) : pebblingStep 1 b s t k ≤ 3 := by
      by_cases hks : k = s; · rw [hks, step_src hst]; omega
      by_cases hkt : k = t
      · rw [hkt, step_tgt]
        by_cases h1 : t = r; · rw [h1, hr2]
        have := ho t (Ne.symm hst) h1; omega
      · rw [step_other hks hkt]
        by_cases h1 : k = r; · rw [h1, hr2]; omega
        have := ho k hks h1; omega
    rcases hbig with ⟨i, hi, ho'⟩ | ⟨i, j, hij, hi, hj, ho'⟩ |
      ⟨i, j, z, hij, hiz, hjz, hi, hj, hz, ho'⟩ | ⟨i, hi, ho'⟩
    · have := ho' s (by rintro rfl; rw [step_src hst, hq2] at hi; omega)
      rw [step_src hst, hq2] at this; omega
    · have := hle3 i; omega
    · have hrt : r ≠ t → pebblingStep 1 b s t r = 2 := fun h => by
        rw [step_other hqr.symm h, hr2]
      by_cases htr : t = r
      · have hne_st (k : Fin n) (hks : k ≠ s) (hkt : k ≠ t) : pebblingStep 1 b s t k = 1 := by
          rw [step_other hks hkt, ho k hks (htr ▸ hkt)]
        by_cases hit : i = t
        · by_cases hjs : j = s; · rw [hjs, step_src hst, hq2] at hj; omega
          have := hne_st j hjs (fun h => hij (hit.trans h.symm)); omega
        · by_cases his : i = s; · rw [his, step_src hst, hq2] at hi; omega
          have := hne_st i his hit; omega
      · have hrt' : r ≠ t := Ne.symm htr
        have hz_eq : pebblingStep 1 b s t r = 2 := hrt hrt'
        by_cases hir : i = r; · rw [hir, hz_eq] at hi; omega
        by_cases hjr : j = r; · rw [hjr, hz_eq] at hj; omega
        have := ho' r (Ne.symm hir) (Ne.symm hjr) (by rintro rfl; omega)
        omega
    · have := hle3 i; omega

private theorem no_oddP_of_two_zeros_four_ones {b : Fin n → ℕ} {q z₁ z₂ : Fin n}
    (hz12 : z₁ ≠ z₂) (hz₁ : b z₁ = 0) (hz₂ : b z₂ = 0)
    (hq4 : b q = 4) (ho : ∀ k, k ≠ q → b k ≤ 1) : NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact not_bad_of_four (by omega : 4 ≤ b q) ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · exact not_fourTwo_of_ne_two (fun k => by
      by_cases hkq : k = q; · subst hkq; omega
      have := ho k hkq; omega) ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  · obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
    have hsq : s = q := by
      by_contra h; have := ho s h; omega
    subst hsq
    have hzs1 : z₁ ≠ s := by rintro rfl; omega
    have hzs2 : z₂ ≠ s := by rintro rfl; omega
    rcases hbig with ⟨i, hi, ho'⟩ | ⟨i, j, hij, hi, hj, ho'⟩ |
      ⟨i, j, z, hij, hiz, hjz, hi, hj, hz, ho'⟩ | ⟨i, hi, ho'⟩
    · by_cases htz1 : t = z₁
      · have hne2 : z₂ ≠ t := fun h => hz12 (htz1.symm.trans h.symm)
        have hz2_eq : pebblingStep 1 b s t z₂ = 0 := by rw [step_other hzs2 hne2, hz₂]
        have := ho' z₂ (by rintro rfl; omega)
        omega
      · have hz1_eq : pebblingStep 1 b s t z₁ = 0 := by rw [step_other hzs1 (Ne.symm htz1), hz₁]
        have := ho' z₁ (by rintro rfl; omega)
        omega
    · have hle2 (k : Fin n) : pebblingStep 1 b s t k ≤ 2 := by
        by_cases hks : k = s; · rw [hks, step_src hst]; omega
        by_cases hkt : k = t; · rw [hkt, step_tgt]; have := ho t (Ne.symm hst); omega
        · rw [step_other hks hkt]; have := ho k hks; omega
      have := hle2 i; omega
    · have hle2 (k : Fin n) : pebblingStep 1 b s t k ≤ 2 := by
        by_cases hks : k = s; · rw [hks, step_src hst]; omega
        by_cases hkt : k = t; · rw [hkt, step_tgt]; have := ho t (Ne.symm hst); omega
        · rw [step_other hks hkt]; have := ho k hks; omega
      have := hle2 i; omega
    · have hle2 (k : Fin n) : pebblingStep 1 b s t k ≤ 2 := by
        by_cases hks : k = s; · rw [hks, step_src hst]; omega
        by_cases hkt : k = t; · rw [hkt, step_tgt]; have := ho t (Ne.symm hst); omega
        · rw [step_other hks hkt]; have := ho k hks; omega
      have := hle2 i; omega

private theorem exists_good_move_one_other (hn : 6 ≤ n) (heven : Even n) {a : Fin n → ℕ}
    (htot : Odd (∑ k, a k)) (hnot_oddP : ¬ OddP (∑ k, a k) a) {p q : Fin n} (hpq : p ≠ q)
    (hmax : ∀ k, a k ≤ a p) (hq : 2 ≤ a q) (ho : ∀ k, k ≠ p → k ≠ q → a k ≤ 1) :
    ∃ b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a, NoOddPMove b := by
  by_cases hM11 : 11 ≤ a p
  · exact ⟨_, step_mem hpq (by omega), no_oddP_of_nine (by rw [step_src hpq]; omega)⟩
  by_cases hM6 : 6 ≤ a p
  · by_cases h1 : ∃ o, a o = 1
    · obtain ⟨o, ho1⟩ := h1
      have hop : o ≠ p := by rintro rfl; omega
      have hoq : o ≠ q := by rintro rfl; omega
      refine ⟨_, step_mem hop.symm (by omega),
        no_oddP_of_three_ge2_four hpq hop.symm hoq.symm
          (by rw [step_src hop.symm]; omega) (by rw [step_other hpq.symm hoq.symm]; omega)
          (by rw [step_tgt]; omega)⟩
    · push Not at h1
      have hother0 (k : Fin n) (hkp : k ≠ p) (hkq : k ≠ q) : a k = 0 := by
        have := ho k hkp hkq; have := h1 k; omega
      have hcard_compl : 4 ≤ (Finset.univ \ {p, q} : Finset (Fin n)).card := by
        have hle : ({p, q} : Finset (Fin n)).card ≤ 2 := by
          calc ({p, q} : Finset (Fin n)).card ≤ 1 + ({q} : Finset (Fin n)).card :=
              Finset.card_insert_le _ _
            _ = 2 := by simp
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, hz12, hz13, hz23⟩ :=
        exists_three_of_sdiff (by omega : 3 ≤ (Finset.univ \ {p, q} : Finset (Fin n)).card)
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hz₁ hz₂ hz₃
      refine ⟨_, step_mem hpq (by omega),
        no_oddP_of_three_zeros hz12 hz13 hz23
          (by rw [step_other hz₁.1 hz₁.2, hother0 z₁ hz₁.1 hz₁.2])
          (by rw [step_other hz₂.1 hz₂.2, hother0 z₂ hz₂.1 hz₂.2])
          (by rw [step_other hz₃.1 hz₃.2, hother0 z₃ hz₃.1 hz₃.2])
          (not_bad_of_four (by rw [step_src hpq]; omega))
          (not_fourTwo_of_ne_two fun k => by
            by_cases hkp : k = p; · subst hkp; rw [step_src hpq]; omega
            by_cases hkq : k = q; · subst hkq; rw [step_tgt]; omega
            rw [step_other hkp hkq, hother0 k hkp hkq]; omega)⟩
  by_cases hM5 : a p = 5
  · by_cases hq4 : 4 ≤ a q
    · by_cases h1 : ∃ o, a o = 1
      · obtain ⟨o, ho1⟩ := h1
        have hop : o ≠ p := by rintro rfl; omega
        have hoq : o ≠ q := by rintro rfl; omega
        refine ⟨_, step_mem hop.symm (by omega),
          no_oddP_of_three_ge2_four hpq.symm hoq.symm hop.symm
            (by rw [step_other hpq.symm hoq.symm]; omega)
            (by rw [step_src hop.symm]; omega) (by rw [step_tgt]; omega)⟩
      · push Not at h1
        have hother0 (k : Fin n) (hkp : k ≠ p) (hkq : k ≠ q) : a k = 0 := by
          have := ho k hkp hkq; have := h1 k; omega
        have hcard_compl : 4 ≤ (Finset.univ \ {p, q} : Finset (Fin n)).card := by
          have hle : ({p, q} : Finset (Fin n)).card ≤ 2 := by
            calc ({p, q} : Finset (Fin n)).card ≤ 1 + ({q} : Finset (Fin n)).card :=
                Finset.card_insert_le _ _
              _ = 2 := by simp
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
          simp only [ Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, hz12, hz13, hz23⟩ :=
          exists_three_of_sdiff (by omega : 3 ≤ (Finset.univ \ {p, q} : Finset (Fin n)).card)
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hz₁ hz₂ hz₃
        refine ⟨_, step_mem hpq (by omega),
          no_oddP_of_three_zeros hz12 hz13 hz23
            (by rw [step_other hz₁.1 hz₁.2, hother0 z₁ hz₁.1 hz₁.2])
            (by rw [step_other hz₂.1 hz₂.2, hother0 z₂ hz₂.1 hz₂.2])
            (by rw [step_other hz₃.1 hz₃.2, hother0 z₃ hz₃.1 hz₃.2])
            (not_bad_of_two hpq (by rw [step_src hpq]; omega) (by rw [step_tgt]; omega))
            (not_fourTwo_of_five (i := q) (by rw [step_tgt]; omega))⟩
    · by_cases hq3 : a q = 3
      · by_cases hz : ∃ z, a z = 0
        · obtain ⟨z, hz0⟩ := hz
          have hzp : z ≠ p := by rintro rfl; omega
          have hzq : z ≠ q := by rintro rfl; omega
          by_cases hz2 : ∃ z₂, z₂ ≠ z ∧ a z₂ = 0
          · obtain ⟨z₂, hz2z, hz20⟩ := hz2
            have hz2p : z₂ ≠ p := by rintro rfl; omega
            have hz2q : z₂ ≠ q := by rintro rfl; omega
            have h3z : ∃ z₃, z₃ ≠ z ∧ z₃ ≠ z₂ ∧ a z₃ = 0 := by
              -- Parity: `n` even, `a p = 5`, `a q = 3`, `a z = a z₂ = 0`, others `≤ 1` -> odd
              -- means the number of `1`s is odd! Since `n - 4` is even, there is a `0` among them!
              by_contra! hno
              have hones : ∀ k ∈ (Finset.univ \ {p, q, z, z₂} : Finset (Fin n)), a k = 1 := by
                intro k hk
                simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or] at hk
                have := ho k hk.1 hk.2.1
                have := hno k hk.2.2.1 hk.2.2.2
                omega
              have hsub : ({p, q, z, z₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
              have hcard4 : ({p, q, z, z₂} : Finset (Fin n)).card = 4 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [hz2z.symm]
                · simp [hzq.symm, hz2q.symm]
                · simp [hpq, hzp.symm, hz2p.symm]
              have hsum : (∑ k, a k) = 8 + (n - 4) := by
                rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
                  Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard4,
                  smul_eq_mul, mul_one]
                rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
                · rw [hM5, hq3, hz0, hz20]; omega
                · simp [hz2z.symm]
                · simp [hzq.symm, hz2q.symm]
                · simp [hpq, hzp.symm, hz2p.symm]
              rw [hsum] at htot
              obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
            obtain ⟨z₃, hz3z, hz32, hz30⟩ := h3z
            have hz3p : z₃ ≠ p := by rintro rfl; omega
            have hz3q : z₃ ≠ q := by rintro rfl; omega
            refine ⟨_, step_mem hpq (by omega),
              no_oddP_of_three_zeros hz2z.symm hz3z.symm hz32.symm
                (by rw [step_other hzp hzq, hz0])
                (by rw [step_other hz2p hz2q, hz20])
                (by rw [step_other hz3p hz3q, hz30])
                (not_bad_of_two hpq (by rw [step_src hpq]; omega) (by rw [step_tgt]; omega))
                (not_fourTwo_of_ne_two fun k => by
                  by_cases hkp : k = p; · subst hkp; rw [step_src hpq]; omega
                  by_cases hkq : k = q; · subst hkq; rw [step_tgt]; omega
                  rw [step_other hkp hkq]; have := ho k hkp hkq; omega)⟩
          · -- `z` is the unique zero!
            push Not at hz2
            refine ⟨_, step_mem hzp.symm (by omega),
              no_oddP_of_pos (by omega)
                (forall_step (P := (· ≠ 0)) hzp.symm (by omega) (by omega) fun k _ hkz => hz2 k hkz)
                (forall_step (P := (· ≠ 2)) hzp.symm (by omega) (by omega) fun k hkp hkz => by
                  by_cases hkq : k = q; · subst hkq; omega
                  have := ho k hkp hkq; have := hz2 k hkz; omega)
                ⟨p, q, hpq, by rw [step_src hzp.symm]; omega,
                  by rw [step_other hpq.symm hzq.symm]; omega⟩ ?_⟩
            rintro ⟨i, j, -, hi, -⟩
            have hle3 : pebblingStep 1 a p z i ≤ 3 :=
              forall_step (P := (· ≤ 3)) hzp.symm (by omega) (by omega) (fun k hkp _ => by
                by_cases hkq : k = q; · rw [hkq, hq3]
                have := ho k hkp hkq; omega) i
            omega
        · -- `0` zeros -> `5 + 3 + (n - 2)` is even!
          push Not at hz
          have hones : ∀ k ∈ (Finset.univ \ {p, q} : Finset (Fin n)), a k = 1 := by
            intro k hk
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or] at hk
            have := ho k hk.1 hk.2; have := hz k; omega
          have hsub : ({p, q} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hcard2 : ({p, q} : Finset (Fin n)).card = 2 := Finset.card_pair hpq
          have hsum : (∑ k, a k) = 8 + (n - 2) := by
            rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
              Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard2,
              smul_eq_mul, mul_one, Finset.sum_pair hpq, hM5, hq3]
            omega
          rw [hsum] at htot
          obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
      · have hq2 : a q = 2 := by omega
        by_cases h1 : ∃ o, a o = 1
        · obtain ⟨o, ho1⟩ := h1
          have hop : o ≠ p := by rintro rfl; omega
          have hoq : o ≠ q := by rintro rfl; omega
          by_cases hz : ∃ z, a z = 0
          · obtain ⟨z, hz0⟩ := hz
            have hzp : z ≠ p := by rintro rfl; omega
            have hzq : z ≠ q := by rintro rfl; omega
            have hzo : z ≠ o := by rintro rfl; omega
            have hz2 : ∃ z₂, z₂ ≠ z ∧ a z₂ = 0 := by
              by_contra! hno
              have hones : ∀ k ∈ (Finset.univ \ {p, q, z} : Finset (Fin n)), a k = 1 := by
                intro k hk
                simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or] at hk
                have := ho k hk.1 hk.2.1; have := hno k hk.2.2; omega
              have hsub : ({p, q, z} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
              have hcard3 : ({p, q, z} : Finset (Fin n)).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair hzq.symm]
                simp [hpq, hzp.symm]
              have hsum : (∑ k, a k) = 7 + (n - 3) := by
                rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
                  Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard3,
                  smul_eq_mul, mul_one, Finset.sum_insert, Finset.sum_pair hzq.symm, hM5, hq2, hz0]
                · omega
                · simp [hpq, hzp.symm]
              rw [hsum] at htot
              obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
            obtain ⟨z₂, hz2z, hz20⟩ := hz2
            have hz2p : z₂ ≠ p := by rintro rfl; omega
            have hz2q : z₂ ≠ q := by rintro rfl; omega
            have hz2o : z₂ ≠ o := by rintro rfl; omega
            refine ⟨_, step_mem hop.symm (by omega),
              no_oddP_of_three_ge2 hpq.symm hoq.symm hop.symm
                (by rw [step_other hpq.symm hoq.symm]; omega)
                (by rw [step_src hop.symm]; omega) (by rw [step_tgt]; omega)
                (not_threeThree_of_two_zeros_le3 hz2z.symm
                  (by rw [step_other hzp hzo, hz0])
                  (by rw [step_other hz2p hz2o, hz20])
                  (by rw [step_src hop.symm]; omega) fun k hkp => by
                    by_cases hkq : k = q; · rw [hkq, step_other hpq.symm hoq.symm]; omega
                    by_cases hko : k = o; · rw [hko, step_tgt]; omega
                    rw [step_other hkp hko]; have := ho k hkp hkq; omega)⟩
          · push Not at hz
            refine ⟨_, step_mem hpq (by omega),
              no_oddP_of_pos (by omega)
                (forall_step (P := (· ≠ 0)) hpq (by omega) (by omega) fun k _ _ => hz k)
                (forall_step (P := (· ≠ 2)) hpq (by omega) (by omega) fun k hkp hkq => by
                  have := ho k hkp hkq; have := hz k; omega)
                ⟨p, q, hpq, by rw [step_src hpq]; omega, by rw [step_tgt]; omega⟩ ?_⟩
            rintro ⟨i, j, -, hi, -⟩
            have hle3 : pebblingStep 1 a p q i ≤ 3 :=
              forall_step (P := (· ≤ 3)) hpq (by omega) (by omega) (fun k hkp hkq => by
                have := ho k hkp hkq; omega) i
            omega
        · push Not at h1
          have hother0 (k : Fin n) (hkp : k ≠ p) (hkq : k ≠ q) : a k = 0 := by
            have := ho k hkp hkq; have := h1 k; omega
          have hcard_compl : 4 ≤ (Finset.univ \ {p, q} : Finset (Fin n)).card := by
            have hle : ({p, q} : Finset (Fin n)).card ≤ 2 := by
              calc ({p, q} : Finset (Fin n)).card ≤ 1 + ({q} : Finset (Fin n)).card :=
                  Finset.card_insert_le _ _
                _ = 2 := by simp
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            simp only [ Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, hz12, hz13, hz23⟩ :=
            exists_three_of_sdiff (by omega : 3 ≤ (Finset.univ \ {p, q} : Finset (Fin n)).card)
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hz₁ hz₂ hz₃
          refine ⟨_, step_mem hpq (by omega),
            no_oddP_of_three_zeros hz12 hz13 hz23
              (by rw [step_other hz₁.1 hz₁.2, hother0 z₁ hz₁.1 hz₁.2])
              (by rw [step_other hz₂.1 hz₂.2, hother0 z₂ hz₂.1 hz₂.2])
              (by rw [step_other hz₃.1 hz₃.2, hother0 z₃ hz₃.1 hz₃.2])
              (not_bad_of_two hpq (by rw [step_src hpq]; omega) (by rw [step_tgt]; omega))
              (not_fourTwo_of_ne_four fun k => by
                by_cases hkp : k = p; · subst hkp; rw [step_src hpq]; omega
                by_cases hkq : k = q; · subst hkq; rw [step_tgt]; omega
                rw [step_other hkp hkq, hother0 k hkp hkq]; omega)⟩
  by_cases hM4 : a p = 4
  · by_cases hq4 : a q = 4
    · by_cases h1 : ∃ o, a o = 1
      · obtain ⟨o, ho1⟩ := h1
        have hop : o ≠ p := by rintro rfl; omega
        have hoq : o ≠ q := by rintro rfl; omega
        refine ⟨_, step_mem hop.symm (by omega),
          no_oddP_of_three_ge2_four hpq.symm hoq.symm hop.symm
            (by rw [step_other hpq.symm hoq.symm]; omega)
            (by rw [step_src hop.symm]; omega) (by rw [step_tgt]; omega)⟩
      · push Not at h1
        have hother0 (k : Fin n) (hkp : k ≠ p) (hkq : k ≠ q) : a k = 0 := by
          have := ho k hkp hkq; have := h1 k; omega
        have hcard_compl : 4 ≤ (Finset.univ \ {p, q} : Finset (Fin n)).card := by
          have hle : ({p, q} : Finset (Fin n)).card ≤ 2 := by
            calc ({p, q} : Finset (Fin n)).card ≤ 1 + ({q} : Finset (Fin n)).card :=
                Finset.card_insert_le _ _
              _ = 2 := by simp
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
          simp only [ Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, hz12, hz13, hz23⟩ :=
          exists_three_of_sdiff (by omega : 3 ≤ (Finset.univ \ {p, q} : Finset (Fin n)).card)
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hz₁ hz₂ hz₃
        refine ⟨_, step_mem hpq (by omega),
          no_oddP_of_three_zeros hz12 hz13 hz23
            (by rw [step_other hz₁.1 hz₁.2, hother0 z₁ hz₁.1 hz₁.2])
            (by rw [step_other hz₂.1 hz₂.2, hother0 z₂ hz₂.1 hz₂.2])
            (by rw [step_other hz₃.1 hz₃.2, hother0 z₃ hz₃.1 hz₃.2])
            (not_bad_of_two hpq (by rw [step_src hpq]; omega) (by rw [step_tgt]; omega))
            (not_fourTwo_of_five (i := q) (by rw [step_tgt]; omega))⟩
    · by_cases hq3 : a q = 3
      · by_cases hz : ∃ z, a z = 0
        · obtain ⟨z, hz0⟩ := hz
          have hzp : z ≠ p := by rintro rfl; omega
          have hzq : z ≠ q := by rintro rfl; omega
          by_cases hz2 : ∃ z₂, z₂ ≠ z ∧ a z₂ = 0
          · obtain ⟨z₂, hz2z, hz20⟩ := hz2
            have hz2p : z₂ ≠ p := by rintro rfl; omega
            have hz2q : z₂ ≠ q := by rintro rfl; omega
            by_cases h1 : ∃ o, a o = 1
            · obtain ⟨o, ho1⟩ := h1
              have hop : o ≠ p := by rintro rfl; omega
              have hoq : o ≠ q := by rintro rfl; omega
              have hoz : o ≠ z := by rintro rfl; omega
              have hoz2 : o ≠ z₂ := by rintro rfl; omega
              refine ⟨_, step_mem hop.symm (by omega),
                no_oddP_of_three_ge2 hpq.symm hoq.symm hop.symm
                  (by rw [step_other hpq.symm hoq.symm]; omega)
                  (by rw [step_src hop.symm]; omega) (by rw [step_tgt]; omega)
                  (not_threeThree_of_two_zeros_le3 hz2z.symm
                    (by rw [step_other hzp hoz.symm, hz0])
                    (by rw [step_other hz2p hoz2.symm, hz20])
                    (by rw [step_other hpq.symm hoq.symm]; omega) fun k hkq => by
                      by_cases hkp : k = p; · rw [hkp, step_src hop.symm]; omega
                      by_cases hko : k = o; · rw [hko, step_tgt]; omega
                      rw [step_other hkp hko]; have := ho k hkp hkq; omega)⟩
            · push Not at h1
              have hother0 (k : Fin n) (hkp : k ≠ p) (hkq : k ≠ q) : a k = 0 := by
                have := ho k hkp hkq; have := h1 k; omega
              have hcard_compl : 4 ≤ (Finset.univ \ {p, q} : Finset (Fin n)).card := by
                have hle : ({p, q} : Finset (Fin n)).card ≤ 2 := by
                  have h1 := Finset.card_insert_le p {q}
                  have h2 : ({q} : Finset (Fin n)).card = 1 := Finset.card_singleton q
                  omega
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
                simp only [Finset.card_univ, Fintype.card_fin]
                omega
              obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, hw12, hw13, hw23⟩ :=
                exists_three_of_sdiff (by omega : 3 ≤ (Finset.univ \ {p, q} : Finset (Fin n)).card)
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
                true_and, not_or] at hw₁ hw₂ hw₃
              refine ⟨_, step_mem hpq.symm (by omega),
                no_oddP_of_three_zeros hw12 hw13 hw23
                  (by rw [step_other hw₁.2 hw₁.1, hother0 w₁ hw₁.1 hw₁.2])
                  (by rw [step_other hw₂.2 hw₂.1, hother0 w₂ hw₂.1 hw₂.2])
                  (by rw [step_other hw₃.2 hw₃.1, hother0 w₃ hw₃.1 hw₃.2])
                  (not_bad_of_four (i := p) (by rw [step_tgt]; omega))
                  (not_fourTwo_of_five (i := p) (by rw [step_tgt]; omega))⟩
          · -- `z` is unique zero: `4 + 3 + (n - 3)` is even!
            push Not at hz2
            have hones : ∀ k ∈ (Finset.univ \ {p, q, z} : Finset (Fin n)), a k = 1 := by
              intro k hk
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, true_and, not_or] at hk
              have := ho k hk.1 hk.2.1; have := hz2 k hk.2.2; omega
            have hsub : ({p, q, z} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            have hcard3 : ({p, q, z} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hzq.symm]
              simp [hpq, hzp.symm]
            have hsum : (∑ k, a k) = 7 + (n - 3) := by
              rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
                Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard3,
                smul_eq_mul, mul_one, Finset.sum_insert, Finset.sum_pair hzq.symm, hM4, hq3, hz0]
              · omega
              · simp [hpq, hzp.symm]
            rw [hsum] at htot
            obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
        · -- `0` zeros: `q -> p` gives `(5, 1, 1, ..., 1)`!
          push Not at hz
          refine ⟨_, step_mem hpq.symm (by omega), ?_⟩
          intro c hc hodd
          have hpos : ∀ k, pebblingStep 1 a q p k ≠ 0 :=
            forall_step (P := (· ≠ 0)) hpq.symm (by omega) (by omega) fun k _ _ => hz k
          rcases hodd with hall | ⟨_, hsf⟩ | hbig
          · exact not_bad_of_pos hpos ((bad_iff_exists _).2 ⟨c, hc, hall⟩)
          · exact not_fourTwo_of_pos (by omega) hpos ((fourTwo_iff_exists _).2 ⟨c, hc, hsf⟩)
          · obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
            have hsp : s = p := by
              by_contra h
              by_cases hsq : s = q; · subst hsq; rw [step_src hpq.symm] at hs; omega
              rw [step_other hsq h] at hs; have := ho s h hsq; omega
            subst hsp
            rcases bigOddP_step_of_pos hpos hst hs hbig with hs2 | ⟨hs3, _, _⟩ | ⟨hs3, _, _⟩
            · rw [step_tgt, hM4] at hs2; omega
            · rw [step_tgt, hM4] at hs3; omega
            · rw [step_tgt, hM4] at hs3; omega
      · have hq2 : a q = 2 := by have := hmax q; omega
        by_cases h1 : ∃ o, a o = 1
        · obtain ⟨o, ho1⟩ := h1
          have hop : o ≠ p := by rintro rfl; omega
          have hoq : o ≠ q := by rintro rfl; omega
          refine ⟨_, step_mem hop.symm (by omega),
            no_oddP_of_three_ge2 hoq.symm hpq.symm hop
              (by rw [step_other hpq.symm hoq.symm]; omega)
              (by rw [step_tgt]; omega) (by rw [step_src hop.symm]; omega)
              (not_threeThree_of_le_two (forall_step (P := (· ≤ 2)) hop.symm (by omega) (by omega)
                fun k hkp hko => by
                  by_cases hkq : k = q; · rw [hkq, hq2]
                  have := ho k hkp hkq; omega))⟩
        · push Not at h1
          have hother0 (k : Fin n) (hkp : k ≠ p) (hkq : k ≠ q) : a k = 0 := by
            have := ho k hkp hkq; have := h1 k; omega
          have hsum : (∑ k, a k) = a p + a q := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ q⟩),
              Finset.sum_eq_zero (fun k hk =>
                hother0 k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
                  (Finset.mem_erase.1 hk).1), add_zero]
          rw [hsum, hM4, hq2] at htot
          exact absurd htot (by decide)
  · by_cases hM33 : a p = 3 ∧ a q = 3
    · rcases hM33 with ⟨hp3, hq3⟩
      by_cases hz : ∃ z, a z = 0
      · obtain ⟨z, hz0⟩ := hz
        have hzp : z ≠ p := by rintro rfl; omega
        have hzq : z ≠ q := by rintro rfl; omega
        by_cases hz2 : ∃ z₂, z₂ ≠ z ∧ a z₂ = 0
        · obtain ⟨z₂, hz2z, hz20⟩ := hz2
          have hz2p : z₂ ≠ p := by rintro rfl; omega
          have hz2q : z₂ ≠ q := by rintro rfl; omega
          refine ⟨_, step_mem hpq (by omega),
            no_oddP_of_two_zeros_four_ones hz2z.symm
              (by rw [step_other hzp hzq]; exact hz0)
              (by rw [step_other hz2p hz2q]; exact hz20)
              (by rw [step_tgt]; omega)
              fun k hkq => ?_⟩
          by_cases hkp : k = p; · subst hkp; rw [step_src hpq]; omega
          rw [step_other hkp hkq]; exact ho k hkp hkq
        · push Not at hz2
          exfalso
          exact hnot_oddP (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨p, q, z, hpq, hzp.symm, hzq.symm, hp3, hq3, hz0, fun k hkp hkq hkz => by
              have := ho k hkp hkq; have := hz2 k hkz; omega⟩)))))
      · push Not at hz
        have hones : ∀ k ∈ (Finset.univ \ {p, q} : Finset (Fin n)), a k = 1 := by
          intro k hk
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or] at hk
          have := ho k hk.1 hk.2; have := hz k; omega
        have hsub : ({p, q} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hcard2 : ({p, q} : Finset (Fin n)).card = 2 := Finset.card_pair hpq
        have hsum : (∑ k, a k) = 6 + (n - 2) := by
          rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard2,
            smul_eq_mul, mul_one, Finset.sum_pair hpq, hp3, hq3]
          omega
        rw [hsum] at htot
        obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
    · by_cases hM32 : a p = 3 ∧ a q = 2
      · rcases hM32 with ⟨hp3, hq2⟩
        by_cases h1 : ∃ o, a o = 1
        · obtain ⟨o, ho1⟩ := h1
          have hop : o ≠ p := by rintro rfl; omega
          have hoq : o ≠ q := by rintro rfl; omega
          by_cases hz : ∃ z, a z = 0
          · obtain ⟨z, hz0⟩ := hz
            have hzp : z ≠ p := by rintro rfl; omega
            have hzq : z ≠ q := by rintro rfl; omega
            have hzo : z ≠ o := by rintro rfl; omega
            have hz2 : ∃ z₂, z₂ ≠ z ∧ a z₂ = 0 := by
              by_contra! hno
              have hones : ∀ k ∈ (Finset.univ \ {p, q, z} : Finset (Fin n)), a k = 1 := by
                intro k hk
                simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or] at hk
                have := ho k hk.1 hk.2.1; have := hno k hk.2.2; omega
              have hsub : ({p, q, z} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
              have hcard3 : ({p, q, z} : Finset (Fin n)).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair hzq.symm]
                simp [hpq, hzp.symm]
              have hsum : (∑ k, a k) = 5 + (n - 3) := by
                rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
                  Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard3,
                  smul_eq_mul, mul_one, Finset.sum_insert, Finset.sum_pair hzq.symm, hp3, hq2, hz0]
                · omega
                · simp [hpq, hzp.symm]
              rw [hsum] at htot
              obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
            obtain ⟨z₂, hz2z, hz20⟩ := hz2
            have hz2p : z₂ ≠ p := by rintro rfl; omega
            have hz2o : z₂ ≠ o := by rintro rfl; omega
            refine ⟨_, step_mem hop.symm (by omega),
              no_oddP_of_two_ge2_le2_ge1_zero hoq.symm hz2z.symm
                (by rw [step_other hzp hzo, hz0])
                (by rw [step_other hz2p hz2o, hz20])
                (by rw [step_other hpq.symm hoq.symm]; omega)
                (by rw [step_tgt]; omega)
                (forall_step (P := (· ≤ 2)) hop.symm (by omega) (by omega) fun k hkp _ => by
                  by_cases hkq : k = q; · rw [hkq]; omega
                  have := ho k hkp hkq; omega)⟩
          · push Not at hz
            refine ⟨_, step_mem hop.symm (by omega),
              no_oddP_of_pos_two_twos hoq.symm
                (forall_step (P := (· ≠ 0)) hop.symm (by omega) (by omega) fun k _ _ => hz k)
                (by rw [step_other hpq.symm hoq.symm]; omega) (by rw [step_tgt]; omega)
                fun k hkq hko => ?_⟩
            by_cases hkp : k = p; · rw [hkp, step_src hop.symm]; omega
            rw [step_other hkp hko]; have := ho k hkp hkq; have := hz k; omega
        · push Not at h1
          have hother0 (k : Fin n) (hkp : k ≠ p) (hkq : k ≠ q) : a k = 0 := by
            have := ho k hkp hkq; have := h1 k; omega
          have hcard_compl : 4 ≤ (Finset.univ \ {p, q} : Finset (Fin n)).card := by
            have hle : ({p, q} : Finset (Fin n)).card ≤ 2 := by
              calc ({p, q} : Finset (Fin n)).card ≤ 1 + ({q} : Finset (Fin n)).card :=
                  Finset.card_insert_le _ _
                _ = 2 := by simp
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            simp only [ Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, hz12, hz13, hz23⟩ :=
            exists_three_of_sdiff (by omega : 3 ≤ (Finset.univ \ {p, q} : Finset (Fin n)).card)
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hz₁ hz₂ hz₃
          refine ⟨_, step_mem hpq.symm (by omega),
            no_oddP_of_three_zeros hz12 hz13 hz23
              (by rw [step_other hz₁.2 hz₁.1, hother0 z₁ hz₁.1 hz₁.2])
              (by rw [step_other hz₂.2 hz₂.1, hother0 z₂ hz₂.1 hz₂.2])
              (by rw [step_other hz₃.2 hz₃.1, hother0 z₃ hz₃.1 hz₃.2])
              (not_bad_of_four (i := p) (by rw [step_tgt]; omega))
              (not_fourTwo_of_ne_two fun k => by
                by_cases hkp : k = p; · subst hkp; rw [step_tgt]; omega
                by_cases hkq : k = q; · subst hkq; rw [step_src hpq.symm]; omega
                rw [step_other hkq hkp, hother0 k hkp hkq]; omega)⟩
      · have hp2 : a p = 2 := by have := hmax q; omega
        have hq2 : a q = 2 := by have := hmax q; omega
        by_cases h1 : ∃ o, a o = 1
        · obtain ⟨o, ho1⟩ := h1
          have hop : o ≠ p := by rintro rfl; omega
          have hoq : o ≠ q := by rintro rfl; omega
          by_cases hz : ∃ z, a z = 0
          · obtain ⟨z, hz0⟩ := hz
            have hzp : z ≠ p := by rintro rfl; omega
            have hzo : z ≠ o := by rintro rfl; omega
            refine ⟨_, step_mem hop.symm (by omega),
              no_oddP_of_two_ge2_le2_ge1_zero hoq.symm hzp.symm
                (by rw [step_src hop.symm]; omega)
                (by rw [step_other hzp hzo, hz0])
                (by rw [step_other hpq.symm hoq.symm]; omega)
                (by rw [step_tgt]; omega)
                (forall_step (P := (· ≤ 2)) hop.symm (by omega) (by omega) fun k hkp _ => by
                  have := hmax k; omega)⟩
          · push Not at hz
            have hones : ∀ k ∈ (Finset.univ \ {p, q} : Finset (Fin n)), a k = 1 := by
              intro k hk
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, true_and, not_or] at hk
              have := ho k hk.1 hk.2; have := hz k; omega
            have hsub : ({p, q} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            have hcard2 : ({p, q} : Finset (Fin n)).card = 2 := Finset.card_pair hpq
            have hsum : (∑ k, a k) = 4 + (n - 2) := by
              rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
                Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard2,
                smul_eq_mul, mul_one, Finset.sum_pair hpq, hp2, hq2]
              omega
            rw [hsum] at htot
            obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
        · push Not at h1
          have hother0 (k : Fin n) (hkp : k ≠ p) (hkq : k ≠ q) : a k = 0 := by
            have := ho k hkp hkq; have := h1 k; omega
          rw [Fintype.sum_eq_add p q hpq (fun k hk => hother0 k hk.1 hk.2), hp2, hq2] at htot
          exact absurd htot (by decide)

private theorem no_oddP_of_ge4_two_with_one_or_ge6 {b : Fin n → ℕ} {p q : Fin n}
    (hpq : p ≠ q) (hp4 : 4 ≤ b p) (hq2 : b q = 2)
    (ho : ∀ k, k ≠ p → k ≠ q → b k ≤ 1)
    (hnf : 6 ≤ b p ∨ ∃ o, o ≠ p ∧ o ≠ q ∧ b o = 1)
    (hz : (6 ≤ b p ∧ ∀ k, b k ≠ 0) ∨ ∃ z₁ z₂, z₁ ≠ z₂ ∧ b z₁ = 0 ∧ b z₂ = 0) : NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact not_bad_of_two hpq (by omega) (by omega) ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · rcases hnf with hp6 | ⟨o, hop, hoq, ho1⟩
    · exact not_fourTwo_of_five (i := p) (by omega) ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
    · exact not_fourTwo_of_three_ne_zero hpq hop.symm hoq.symm
        (by omega) (by omega) (by omega) ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  · obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
    rcases hz with ⟨hp6, hpos⟩ | ⟨z₁, z₂, hz12, hz₁, hz₂⟩
    · rcases bigOddP_step_of_pos hpos hst hs hbig with hs2 | ⟨hs3, _, _⟩ | ⟨hs3, _, _⟩
      · have hsq : s = q := by
          by_contra h
          by_cases hsp : s = p; · subst hsp; omega
          have := ho s hsp h; omega
        subst hsq
        have hcp6 : 6 ≤ pebblingStep 1 b s t p := by
          by_cases htp : p = t
          · subst htp; rw [step_tgt]; omega
          · rw [step_other hpq htp]; exact hp6
        have hcs0 : pebblingStep 1 b s t s = 0 := by rw [step_src hst, hq2]
        rcases hbig with ⟨i, hi, ho'⟩ | ⟨i, j, hij, hi, hj, ho'⟩ |
          ⟨i, j, z, hij, hiz, hjz, hi, hj, hz, ho'⟩ | ⟨i, hi, ho'⟩
        · by_cases his : s = i <;> [subst his; have := ho' s his] <;> omega
        · by_cases hip : p = i
          · subst hip; omega
          · have := ho' p hip (by rintro rfl; omega); omega
        · by_cases hip : p = i; · subst hip; omega
          by_cases hjp : p = j; · subst hjp; omega
          have := ho' p hip hjp (by rintro rfl; omega); omega
        · by_cases his : s = i <;> [subst his; have := ho' s his] <;> omega
      · have hsp : s = p ∨ s = q := by
          by_contra h; push Not at h; have := ho s h.1 h.2; omega
        rcases hsp with rfl | rfl <;> omega
      · have hsp : s = p ∨ s = q := by
          by_contra h; push Not at h; have := ho s h.1 h.2; omega
        rcases hsp with rfl | rfl <;> omega
    · have hsp_or_sq : s = p ∨ s = q := by
        by_contra h; push Not at h; have := ho s h.1 h.2; omega
      rcases hsp_or_sq with rfl | rfl
      · by_cases hbp6 : 6 ≤ b s
        · have h4 : 4 ≤ pebblingStep 1 b s t s := by rw [step_src hst]; omega
          have h2 : 2 ≤ pebblingStep 1 b s t q := by
            by_cases htq : q = t
            · subst htq; rw [step_tgt]; omega
            · rw [step_other hpq.symm htq]; omega
          have := bigOddP_four_implies_unique_ge2 hbig h4 hpq.symm; omega
        · -- `b s ∈ {4, 5}`: `c` has `≥ 1` zero, `≤ 3` at `s`, and `q` is `2` or `3`
          have hz1_ne : z₁ ≠ s := by rintro rfl; omega
          have hz2_ne : z₂ ≠ s := by rintro rfl; omega
          rcases hbig with ⟨i, hi, ho'⟩ | ⟨i, j, hij, hi, hj, ho'⟩ |
            ⟨i, j, z, hij, hiz, hjz, hi, hj, hz, ho'⟩ | ⟨i, hi, ho'⟩
          · by_cases htz1 : t = z₁
            · by_cases hiz2 : z₂ = i
              · rw [← hiz2, step_other hz2_ne (htz1 ▸ hz12.symm), hz₂] at hi; omega
              · have := ho' z₂ hiz2; rw [step_other hz2_ne (htz1 ▸ hz12.symm), hz₂] at this; omega
            · by_cases hiz1 : z₁ = i
              · rw [← hiz1, step_other hz1_ne (Ne.symm htz1), hz₁] at hi; omega
              · have := ho' z₁ hiz1; rw [step_other hz1_ne (Ne.symm htz1), hz₁] at this; omega
          · have hle3 (k : Fin n) (hkt : k ≠ t) : pebblingStep 1 b s t k ≤ 3 := by
              by_cases hks : k = s; · rw [hks, step_src hst]; omega
              by_cases hkq : k = q; · rw [hkq, step_other (hkq ▸ hks) (hkq ▸ hkt)]; omega
              rw [step_other hks hkt]; have := ho k hks hkq; omega
            have hit : i = t := by
              by_contra h; have := hle3 i h; omega
            have htp : t = s := by
              by_contra h
              rw [hit, step_tgt] at hi
              by_cases htq : t = q; · rw [htq] at hi; omega
              have := ho t h htq; omega
            exact hst htp.symm
          · -- `ThreeThreeOnesZero`: `s` is `≤ 3` and `t` is `≤ 3`;
            -- if `b s = 5` and `t = q`, `c` has 2 zeros; if `b s = 4`, `c s = 2`!
            have hcs_le3 : pebblingStep 1 b s t s ≤ 3 := by rw [step_src hst]; omega
            by_cases h45 : b s = 4
            · have hcs2 : pebblingStep 1 b s t s = 2 := by rw [step_src hst, h45]
              by_cases his : i = s; · rw [his] at hi; omega
              by_cases hjs : j = s; · rw [hjs] at hj; omega
              have := ho' s (Ne.symm his) (Ne.symm hjs) (by rintro rfl; omega); omega
            · -- `b s = 5`: if `t ∈ {z₁, z₂}`, `c` has `b s - 2 = 3` and `b q = 2`, so `c q = 2`!
              by_cases htq : t = q
              · subst htq
                exact bigOddP_at_most_one_zero
                  (Or.inr (Or.inr (Or.inl ⟨i, j, z, hij, hiz, hjz, hi, hj, hz, ho'⟩))) hz12
                  (by rw [step_other hz1_ne (by rintro rfl; omega), hz₁])
                  (by rw [step_other hz2_ne (by rintro rfl; omega), hz₂])
              · have hcq2 : pebblingStep 1 b s t q = 2 := by
                  rw [step_other hpq.symm (Ne.symm htq), hq2]
                by_cases hiq : i = q; · rw [hiq] at hi; omega
                by_cases hjq : j = q; · rw [hjq] at hj; omega
                have := ho' q (Ne.symm hiq) (Ne.symm hjq) (by rintro rfl; omega); omega
          · by_cases htz1 : t = z₁
            · by_cases hiz2 : z₂ = i
              · rw [← hiz2, step_other hz2_ne (htz1 ▸ hz12.symm), hz₂] at hi; omega
              · have := ho' z₂ hiz2; rw [step_other hz2_ne (htz1 ▸ hz12.symm), hz₂] at this; omega
            · by_cases hiz1 : z₁ = i
              · rw [← hiz1, step_other hz1_ne (Ne.symm htz1), hz₁] at hi; omega
              · have := ho' z₁ hiz1; rw [step_other hz1_ne (Ne.symm htz1), hz₁] at this; omega
      · -- `s = q`: `b q = 2 -> 0`, so `c` has `≥ 2` zeros!
        have hz1_ne : z₁ ≠ s := by rintro rfl; omega
        have hz2_ne : z₂ ≠ s := by rintro rfl; omega
        have hcs0 : pebblingStep 1 b s t s = 0 := by rw [step_src hst, hq2]
        by_cases htz1 : t = z₁
        · exact bigOddP_at_most_one_zero hbig (Ne.symm hz2_ne)
            hcs0 (by rw [step_other hz2_ne (htz1 ▸ hz12.symm), hz₂])
        · exact bigOddP_at_most_one_zero hbig (Ne.symm hz1_ne)
            hcs0 (by rw [step_other hz1_ne (Ne.symm htz1), hz₁])

private theorem exists_good_move_zero_other (hn : 6 ≤ n) (heven : Even n) {a : Fin n → ℕ}
    (htot : Odd (∑ k, a k)) (hnot_oddP : ¬ OddP (∑ k, a k) a) {p : Fin n}
    (hM : 2 ≤ a p) (ho : ∀ k, k ≠ p → a k ≤ 1) :
    ∃ b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a, NoOddPMove b := by
  obtain ⟨j₀, hj₀p, -⟩ := Fin.exists_ne_and_ne_of_two_lt p p (by omega)
  by_cases hM11 : 11 ≤ a p
  · exact ⟨_, step_mem hj₀p.symm hM, no_oddP_of_nine (by rw [step_src hj₀p.symm]; omega)⟩
  by_cases hM7 : 7 ≤ a p
  · by_cases hz : ∃ z, a z = 0
    · obtain ⟨z, hz0⟩ := hz
      have hzp : z ≠ p := by rintro rfl; omega
      by_cases hz2 : ∃ z₂, z₂ ≠ z ∧ a z₂ = 0
      · obtain ⟨z₂, hz2z, hz20⟩ := hz2
        have hz2p : z₂ ≠ p := by rintro rfl; omega
        by_cases h1 : ∃ o, a o = 1
        · obtain ⟨o, ho1⟩ := h1
          have hop : o ≠ p := by rintro rfl; omega
          have hoz : o ≠ z := by rintro rfl; omega
          have hoz2 : o ≠ z₂ := by rintro rfl; omega
          by_cases hz3 : ∃ z₃, z₃ ≠ z ∧ z₃ ≠ z₂ ∧ a z₃ = 0
          · obtain ⟨z₃, hz3z, hz32, hz30⟩ := hz3
            have hz3p : z₃ ≠ p := by rintro rfl; omega
            have hz3o : z₃ ≠ o := by rintro rfl; omega
            refine ⟨_, step_mem hop.symm hM,
              no_oddP_of_three_zeros hz2z.symm hz3z.symm hz32.symm
                (by rw [step_other hzp hoz.symm, hz0])
                (by rw [step_other hz2p hoz2.symm, hz20])
                (by rw [step_other hz3p hz3o, hz30])
                (not_bad_of_four (i := p) (by rw [step_src hop.symm]; omega))
                (not_fourTwo_of_five (i := p) (by rw [step_src hop.symm]; omega))⟩
          · push Not at hz3
            have hones : ∀ k ∈ (Finset.univ \ {p, z, z₂} : Finset (Fin n)), a k = 1 := by
              intro k hk
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, true_and, not_or] at hk
              have := ho k hk.1; have := hz3 k hk.2.1 hk.2.2; omega
            have hsub : ({p, z, z₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            have hcard3 : ({p, z, z₂} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hz2z.symm]
              simp [hzp.symm, hz2p.symm]
            have hsum : (∑ k, a k) = a p + (n - 3) := by
              rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
                Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard3,
                smul_eq_mul, mul_one, Finset.sum_insert, Finset.sum_pair hz2z.symm, hz0, hz20]
              · omega
              · simp [hzp.symm, hz2p.symm]
            have hM8 : 8 ≤ a p := by
              rw [hsum] at htot
              obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
            refine ⟨_, step_mem hop.symm hM,
              no_oddP_of_ge4_two_with_one_or_ge6 hop.symm (by rw [step_src hop.symm]; omega)
                (by rw [step_tgt]; omega)
                (fun k hkp hko => by rw [step_other hkp hko]; exact ho k hkp)
                (Or.inl (by rw [step_src hop.symm]; omega))
                (Or.inr ⟨z, z₂, hz2z.symm, by rw [step_other hzp hoz.symm, hz0],
                  by rw [step_other hz2p hoz2.symm, hz20]⟩)⟩
        · push Not at h1
          have hother0 (k : Fin n) (hkp : k ≠ p) : a k = 0 := by
            have := ho k hkp; have := h1 k; omega
          have hcard_compl : 5 ≤ (Finset.univ \ {p} : Finset (Fin n)).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, Finset.card_singleton]
            omega
          obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, w₄, hw₄, hw12, hw13, hw14, hw23, hw24, hw34⟩ :=
            exists_four_of_sdiff (by omega : 4 ≤ (Finset.univ \ {p} : Finset (Fin n)).card)
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
            at hw₁ hw₂ hw₃ hw₄
          refine ⟨_, step_mem (Ne.symm hw₁) hM,
            no_oddP_of_three_zeros hw23 hw24 hw34
              (by rw [step_other hw₂ hw12.symm, hother0 w₂ hw₂])
              (by rw [step_other hw₃ hw13.symm, hother0 w₃ hw₃])
              (by rw [step_other hw₄ hw14.symm, hother0 w₄ hw₄])
              (not_bad_of_four (i := p) (by rw [step_src (Ne.symm hw₁)]; omega))
              (not_fourTwo_of_five (i := p) (by rw [step_src (Ne.symm hw₁)]; omega))⟩
      · -- `z` is the unique zero
        push Not at hz2
        have hpos : ∀ k, pebblingStep 1 a p z k ≠ 0 :=
          forall_step (P := (· ≠ 0)) hzp.symm (by omega) (by omega) fun k _ hkz => hz2 k hkz
        by_cases hM9 : 9 ≤ a p
        · exact ⟨_, step_mem hzp.symm hM, no_oddP_of_pos_single_ge7 (by omega) hpos
            (by rw [step_src hzp.symm]; omega) fun k hkp => by
              by_cases hkz : k = z
              · rw [hkz, step_tgt, hz0]
              · rw [step_other hkp hkz]; exact ho k hkp⟩
        · have hones : ∀ k ∈ (Finset.univ \ {p, z} : Finset (Fin n)), a k = 1 := by
            intro k hk
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or] at hk
            have := ho k hk.1; have := hz2 k hk.2; omega
          have hsub : ({p, z} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hcard2 : ({p, z} : Finset (Fin n)).card = 2 := Finset.card_pair hzp.symm
          have hsum : (∑ k, a k) = a p + (n - 2) := by
            rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
              Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard2,
              smul_eq_mul, mul_one, Finset.sum_pair hzp.symm, hz0]
            omega
          have hM7_eq : a p = 7 := by
            rw [hsum] at htot
            obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
          refine ⟨_, step_mem hzp.symm hM, ?_⟩
          intro c hc hodd
          rcases hodd with hall | ⟨_, hsf⟩ | hbig
          · exact not_bad_of_pos hpos ((bad_iff_exists _).2 ⟨c, hc, hall⟩)
          · exact not_fourTwo_of_pos (by omega) hpos ((fourTwo_iff_exists _).2 ⟨c, hc, hsf⟩)
          · obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
            have hsp : s = p := by
              by_contra h
              by_cases hsz : s = z; · subst hsz; rw [step_tgt, hz0] at hs; omega
              rw [step_other h hsz] at hs; have := ho s h; omega
            subst hsp
            rcases bigOddP_step_of_pos hpos hst hs hbig with hs2 | ⟨hs3, _, _⟩ | ⟨hs3, _, _⟩
            · rw [step_src hzp.symm, hM7_eq] at hs2; omega
            · rw [step_src hzp.symm, hM7_eq] at hs3; omega
            · rw [step_src hzp.symm, hM7_eq] at hs3; omega
    · -- `0` zeros: `8 ≤ a p` (since `7 + (n - 1)` even!)
      push Not at hz
      have hones : ∀ k ∈ (Finset.univ.erase p : Finset (Fin n)), a k = 1 := fun k hk => by
        have := ho k (Finset.ne_of_mem_erase hk); have := hz k; omega
      have hsum : (∑ k, a k) = a p + (n - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Finset.sum_congr rfl hones]
        simp [Finset.card_erase_of_mem]
      have hM8 : 8 ≤ a p := by
        rw [hsum] at htot
        obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
      exact ⟨_, step_mem hj₀p.symm hM,
        no_oddP_of_ge4_two_with_one_or_ge6 hj₀p.symm (by rw [step_src hj₀p.symm]; omega)
          (by rw [step_tgt]; have := ho j₀ hj₀p; have := hz j₀; omega)
          (fun k hkp hkj => by rw [step_other hkp hkj]; exact ho k hkp)
          (Or.inl (by rw [step_src hj₀p.symm]; omega))
          (Or.inl ⟨by rw [step_src hj₀p.symm]; omega,
            forall_step (P := (· ≠ 0)) hj₀p.symm (by omega) (by omega) fun k _ _ => hz k⟩)⟩
  by_cases hM6 : a p = 6
  · have hz : ∃ z, a z = 0 := by
      by_contra! hno
      exact hnot_oddP (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hM6, fun k hkp => by
        have := ho k hkp; have := hno k; omega⟩)))))
    obtain ⟨z, hz0⟩ := hz
    have hzp : z ≠ p := by rintro rfl; omega
    have hz2 : ∃ z₂, z₂ ≠ z ∧ a z₂ = 0 := by
      by_contra! hno
      have hones : ∀ k ∈ (Finset.univ \ {p, z} : Finset (Fin n)), a k = 1 := by
        intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or] at hk
        have := ho k hk.1; have := hno k hk.2; omega
      have hsub : ({p, z} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hcard2 : ({p, z} : Finset (Fin n)).card = 2 := Finset.card_pair hzp.symm
      have hsum : (∑ k, a k) = 6 + (n - 2) := by
        rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard2,
          smul_eq_mul, mul_one, Finset.sum_pair hzp.symm, hz0, hM6]
        omega
      rw [hsum] at htot
      obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
    obtain ⟨z₂, hz2z, hz20⟩ := hz2
    have hz2p : z₂ ≠ p := by rintro rfl; omega
    by_cases h12 : ∃ o₁ o₂, o₁ ≠ o₂ ∧ a o₁ = 1 ∧ a o₂ = 1
    · obtain ⟨o₁, o₂, ho12, ho1, ho2⟩ := h12
      have ho1p : o₁ ≠ p := by rintro rfl; omega
      have ho2p : o₂ ≠ p := by rintro rfl; omega
      have ho1z : o₁ ≠ z := by rintro rfl; omega
      have ho1z2 : o₁ ≠ z₂ := by rintro rfl; omega
      refine ⟨_, step_mem ho1p.symm hM,
        no_oddP_of_ge4_two_with_one_or_ge6 ho1p.symm (by rw [step_src ho1p.symm]; omega)
          (by rw [step_tgt]; omega)
          (fun k hkp hko => by rw [step_other hkp hko]; exact ho k hkp)
          (Or.inr ⟨o₂, ho2p, ho12.symm, by rw [step_other ho2p ho12.symm]; omega⟩)
          (Or.inr ⟨z, z₂, hz2z.symm, by rw [step_other hzp ho1z.symm, hz0],
            by rw [step_other hz2p ho1z2.symm, hz20]⟩)⟩
    · push Not at h12
      have hcard_compl : 5 ≤ (Finset.univ \ {p} : Finset (Fin n)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        simp only [ Finset.card_univ,
                Fintype.card_fin, Finset.card_singleton]
        omega
      have hz_all : ∃ z₃ z₄, z₃ ≠ z₄ ∧ z₃ ≠ z ∧ z₄ ≠ z ∧ z₃ ≠ z₂ ∧ z₄ ≠ z₂ ∧
          a z₃ = 0 ∧ a z₄ = 0 := by
        -- At most one `1` among `n - 1 ≥ 5` vertices, and `z, z₂` are `0`: ≥ 2 more `0`s!
        have hpos :
            1 < ((Finset.univ \ {p, z, z₂} : Finset (Fin n)).filter (fun k => a k = 0)).card := by
          have hc1 : ({p, z, z₂} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hz2z.symm]
            simp [hzp.symm, hz2p.symm]
          have hge3 : 3 ≤ (Finset.univ \ {p, z, z₂} : Finset (Fin n)).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            simp only [ Finset.card_univ,
                Fintype.card_fin, hc1]; omega
          have hle1 : ((Finset.univ \ {p, z, z₂} : Finset (Fin n)).filter
              (fun k => a k ≠ 0)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro x hx y hy
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or] at hx hy
            by_contra hxy
            have hx1 : a x = 1 := by have := ho x hx.1.1; omega
            have hy1 : a y = 1 := by have := ho y hy.1.1; omega
            exact h12 x y hxy hx1 hy1
          have hdisj : Disjoint ((Finset.univ \ {p, z, z₂}).filter (fun k => a k = 0))
              ((Finset.univ \ {p, z, z₂}).filter (fun k => a k ≠ 0)) :=
            Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
          have hunion : ((Finset.univ \ {p, z, z₂}).filter (fun k => a k = 0)) ∪
              ((Finset.univ \ {p, z, z₂}).filter (fun k => a k ≠ 0)) =
              Finset.univ \ {p, z, z₂} := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          have hsum := Finset.card_union_of_disjoint hdisj
          rw [hunion] at hsum
          omega
        obtain ⟨z₃, hz₃, z₄, hz₄, hz34⟩ := Finset.one_lt_card.1 hpos
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or] at hz₃ hz₄
        exact ⟨z₃, z₄, hz34, hz₃.1.2.1, hz₄.1.2.1, hz₃.1.2.2, hz₄.1.2.2, hz₃.2, hz₄.2⟩
      obtain ⟨z₃, z₄, hz34, hz3z, hz4z, hz32, hz42, hz30, hz40⟩ := hz_all
      have hz3p : z₃ ≠ p := by rintro rfl; omega
      have hz4p : z₄ ≠ p := by rintro rfl; omega
      refine ⟨_, step_mem hzp.symm hM,
        no_oddP_of_three_zeros hz32.symm hz42.symm hz34
          (by rw [step_other hz2p hz2z, hz20])
          (by rw [step_other hz3p hz3z, hz30])
          (by rw [step_other hz4p hz4z, hz40])
          (not_bad_of_four (i := p) (by rw [step_src hzp.symm]; omega))
          (not_fourTwo_of_ne_two fun k => by
            by_cases hkp : k = p; · rw [hkp, step_src hzp.symm]; omega
            by_cases hkz : k = z; · rw [hkz, step_tgt]; omega
            rw [step_other hkp hkz]; have := ho k hkp; omega)⟩
  by_cases hM5 : a p = 5
  · have hz : ∃ z, a z = 0 := by
      by_contra! hno
      have hones : ∀ k ∈ (Finset.univ.erase p : Finset (Fin n)), a k = 1 := fun k hk => by
        have := ho k (Finset.ne_of_mem_erase hk); have := hno k; omega
      have hsum : (∑ k, a k) = 5 + (n - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Finset.sum_congr rfl hones]
        simp [Finset.card_erase_of_mem, hM5]
      rw [hsum] at htot
      obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
    obtain ⟨z, hz0⟩ := hz
    have hzp : z ≠ p := by rintro rfl; omega
    have hz2 : ∃ z₂, z₂ ≠ z ∧ a z₂ = 0 := by
      by_contra! hno
      exact hnot_oddP (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, z, hzp.symm, hM5, hz0,
        fun k hkp hkz => by have := ho k hkp; have := hno k hkz; omega⟩))))
    obtain ⟨z₂, hz2z, hz20⟩ := hz2
    have hz2p : z₂ ≠ p := by rintro rfl; omega
    by_cases h1 : ∃ o, a o = 1
    · obtain ⟨o, ho1⟩ := h1
      have hop : o ≠ p := by rintro rfl; omega
      have hoz : o ≠ z := by rintro rfl; omega
      have hoz2 : o ≠ z₂ := by rintro rfl; omega
      have hz3 : ∃ z₃, z₃ ≠ z ∧ z₃ ≠ z₂ ∧ a z₃ = 0 := by
        by_contra! hno
        have hones : ∀ k ∈ (Finset.univ \ {p, z, z₂} : Finset (Fin n)), a k = 1 := by
          intro k hk
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or] at hk
          have := ho k hk.1; have := hno k hk.2.1 hk.2.2; omega
        have hsub : ({p, z, z₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hcard3 : ({p, z, z₂} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hz2z.symm]
          simp [hzp.symm, hz2p.symm]
        have hsum : (∑ k, a k) = 5 + (n - 3) := by
          rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard3,
            smul_eq_mul, mul_one, Finset.sum_insert, Finset.sum_pair hz2z.symm, hM5, hz0, hz20]
          · omega
          · simp [hzp.symm, hz2p.symm]
        rw [hsum] at htot
        obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
      obtain ⟨z₃, hz3z, hz32, hz30⟩ := hz3
      have hz3p : z₃ ≠ p := by rintro rfl; omega
      have hz3o : z₃ ≠ o := by rintro rfl; omega
      refine ⟨_, step_mem hop.symm hM,
        no_oddP_of_three_zeros hz2z.symm hz3z.symm hz32.symm
          (by rw [step_other hzp hoz.symm, hz0])
          (by rw [step_other hz2p hoz2.symm, hz20])
          (by rw [step_other hz3p hz3o, hz30])
          (not_bad_of_two hop.symm (by rw [step_src hop.symm]; omega) (by rw [step_tgt]; omega))
          (not_fourTwo_of_ne_four fun k => by
            by_cases hkp : k = p; · subst hkp; rw [step_src hop.symm]; omega
            by_cases hko : k = o; · subst hko; rw [step_tgt]; omega
            rw [step_other hkp hko]; have := ho k hkp; omega)⟩
    · push Not at h1
      have hother0 (k : Fin n) (hkp : k ≠ p) : a k = 0 := by
        have := ho k hkp; have := h1 k; omega
      have hsum : (∑ k, a k) = 5 := by
        rw [Fintype.sum_eq_single p hother0, hM5]
      exact absurd ⟨hsum, p, hM5, hother0⟩ (fun h => hnot_oddP (Or.inr (Or.inl h)))
  by_cases hM4 : a p = 4
  · by_cases h1 : ∃ o, a o = 1
    · obtain ⟨o, ho1⟩ := h1
      have hop : o ≠ p := by rintro rfl; omega
      by_cases hz : ∃ z, a z = 0
      · obtain ⟨z, hz0⟩ := hz
        have hzp : z ≠ p := by rintro rfl; omega
        have hzo : z ≠ o := by rintro rfl; omega
        have hz2 : ∃ z₂, z₂ ≠ z ∧ a z₂ = 0 := by
          by_contra! hno
          have hones : ∀ k ∈ (Finset.univ \ {p, z} : Finset (Fin n)), a k = 1 := by
            intro k hk
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or] at hk
            have := ho k hk.1; have := hno k hk.2; omega
          have hsub : ({p, z} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hcard2 : ({p, z} : Finset (Fin n)).card = 2 := Finset.card_pair hzp.symm
          have hsum : (∑ k, a k) = 4 + (n - 2) := by
            rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
              Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard2,
              smul_eq_mul, mul_one, Finset.sum_pair hzp.symm, hM4, hz0]
            omega
          rw [hsum] at htot
          obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
        obtain ⟨z₂, hz2z, hz20⟩ := hz2
        have hz2p : z₂ ≠ p := by rintro rfl; omega
        have hz2o : z₂ ≠ o := by rintro rfl; omega
        refine ⟨_, step_mem hop.symm hM,
          no_oddP_of_two_ge2_le2_ge1_zero hop.symm hz2z.symm
            (by rw [step_other hzp hzo, hz0])
            (by rw [step_other hz2p hz2o, hz20])
            (by rw [step_src hop.symm]; omega) (by rw [step_tgt]; omega)
            (forall_step (P := (· ≤ 2)) hop.symm (by omega) (by omega) fun k hkp _ => by
              have := ho k hkp; omega)⟩
      · push Not at hz
        refine ⟨_, step_mem hop.symm hM,
          no_oddP_of_pos_two_twos hop.symm
            (forall_step (P := (· ≠ 0)) hop.symm (by omega) (by omega) fun k _ _ => hz k)
            (by rw [step_src hop.symm]; omega) (by rw [step_tgt]; omega)
            fun k hkp hko => by
              rw [step_other hkp hko]; have := ho k hkp; have := hz k; omega⟩
    · push Not at h1
      have hother0 (k : Fin n) (hkp : k ≠ p) : a k = 0 := by
        have := ho k hkp; have := h1 k; omega
      rw [Fintype.sum_eq_single p hother0, hM4] at htot
      exact absurd htot (by decide)
  · -- `a p ∈ {2, 3}`
    by_cases hz : ∃ z, a z = 0
    · obtain ⟨z, hz0⟩ := hz
      have hzp : z ≠ p := by rintro rfl; omega
      have hall : AllLeOne (pebblingStep 1 a p z) :=
        forall_step (P := (· ≤ 1)) hzp.symm (by omega) (by omega) fun k hkp _ => ho k hkp
      refine ⟨_, step_mem hzp.symm hM, fun c hc hodd => ?_⟩
      rcases hodd with hallc | ⟨_, hsf⟩ | hbig
      · exact not_bad_of_allLeOne hall ((bad_iff_exists _).2 ⟨c, hc, hallc⟩)
      · exact not_fourTwo_of_ne_four (fun k => by have := hall k; omega)
          ((fourTwo_iff_exists _).2 ⟨c, hc, hsf⟩)
      · obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
        have := hall s; omega
    · push Not at hz
      have hones : ∀ k ∈ (Finset.univ.erase p : Finset (Fin n)), a k = 1 := fun k hk => by
        have := ho k (Finset.ne_of_mem_erase hk); have := hz k; omega
      have hsum : (∑ k, a k) = a p + (n - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), Finset.sum_congr rfl hones]
        simp [Finset.card_erase_of_mem]
      have hp2 : a p = 2 := by
        rw [hsum] at htot
        obtain ⟨c, hc⟩ := heven; obtain ⟨d, hd⟩ := htot; omega
      exact absurd (Or.inr (Or.inr (Or.inl ⟨p, hp2, fun k hkp => by
        have := ho k hkp; have := hz k; omega⟩))) hnot_oddP

private theorem no_oddP_of_two_zeros_three_three {b : Fin n → ℕ} {q r z₁ z₂ : Fin n}
    (hqr : q ≠ r) (hz12 : z₁ ≠ z₂) (hz₁ : b z₁ = 0) (hz₂ : b z₂ = 0)
    (hq3 : b q = 3) (hr3 : b r = 3) (ho : ∀ k, k ≠ q → k ≠ r → b k ≤ 1) :
    NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact not_bad_of_two hqr (by omega) (by omega) ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · exact not_fourTwo_of_ne_four (fun k => by
      by_cases hkq : k = q; · subst hkq; omega
      by_cases hkr : k = r; · subst hkr; omega
      have := ho k hkq hkr; omega) ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  · obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
    have hsq_or_sr : s = q ∨ s = r := by
      by_contra h; push Not at h
      have := ho s h.1 h.2; omega
    rcases hbig with ⟨i, hi, ho'⟩ | ⟨i, j, hij, hi, hj, ho'⟩ |
      ⟨i, j, z, hij, hiz, hjz, hi, hj, hz, ho'⟩ | ⟨i, hi, ho'⟩
    · -- TwoOnes: no zeros
      by_cases htz1 : t = z₁
      · by_cases hiz2 : z₂ = i
        · rw [← hiz2, step_other (by rintro rfl; omega) (htz1 ▸ hz12.symm), hz₂] at hi; omega
        · have := ho' z₂ hiz2
          rw [step_other (by rintro rfl; omega) (htz1 ▸ hz12.symm), hz₂] at this; omega
      · by_cases hiz1 : z₁ = i
        · rw [← hiz1, step_other (by rintro rfl; omega) (Ne.symm htz1), hz₁] at hi; omega
        · have := ho' z₁ hiz1
          rw [step_other (by rintro rfl; omega) (Ne.symm htz1), hz₁] at this; omega
    · -- FiveOnesZero: needs a 5
      have hbs3 : b s ≤ 3 := by rcases hsq_or_sr with rfl | rfl <;> omega
      have hle4 (k : Fin n) : pebblingStep 1 b s t k ≤ 4 := by
        by_cases hks : k = s; · rw [hks, step_src hst]; omega
        by_cases hkt : k = t
        · rw [hkt, step_tgt]
          by_cases h1 : t = q; · rw [h1, hq3]
          by_cases h2 : t = r; · rw [h2, hr3]
          have := ho t h1 h2; omega
        · rw [step_other hks hkt]
          by_cases h1 : k = q; · rw [h1, hq3]; omega
          by_cases h2 : k = r; · rw [h2, hr3]; omega
          have := ho k h1 h2; omega
      have := hle4 i; omega
    · -- ThreeThreeOnesZero: `s` drops one of `{q, r}` to 1, leaving at most one ≥ 3 (at `t`)!
      rcases hsq_or_sr with hsq | hsr
      · have hbs3 : b s = 3 := hsq ▸ hq3
        by_cases hit : i = t
        · have hjr : j = r := by
            by_contra h1
            by_cases hjs : j = q
            · rw [hjs, ← hsq, step_src hst] at hj; omega
            · rw [step_other (hsq.symm ▸ hjs) (hit ▸ hij.symm)] at hj; have := ho j hjs h1; omega
          rw [hit, step_tgt] at hi
          have htr : t = r := by by_contra h; have := ho t (hsq ▸ hst.symm) h; omega
          exact hij (hit.trans (htr.trans hjr.symm))
        · by_cases hjt : j = t
          · have hir : i = r := by
              by_contra h1
              by_cases his : i = q
              · rw [his, ← hsq, step_src hst] at hi; omega
              · rw [step_other (hsq.symm ▸ his) hit] at hi; have := ho i his h1; omega
            rw [hjt, step_tgt] at hj
            have htr : t = r := by by_contra h; have := ho t (hsq ▸ hst.symm) h; omega
            exact hij (hir.trans (htr.symm.trans hjt.symm))
          · by_cases his : i = q
            · rw [his, ← hsq, step_src hst] at hi; omega
            · by_cases hir : i = r
              · by_cases hjs : j = q
                · rw [hjs, ← hsq, step_src hst] at hj; omega
                · have hjr : j ≠ r := fun h => hij (hir.trans h.symm)
                  rw [step_other (hsq.symm ▸ hjs) hjt] at hj; have := ho j hjs hjr; omega
              · rw [step_other (hsq.symm ▸ his) hit] at hi; have := ho i his hir; omega
      · have hbs3 : b s = 3 := hsr ▸ hr3
        by_cases hit : i = t
        · have hjq : j = q := by
            by_contra h1
            by_cases hjs : j = r
            · rw [hjs, ← hsr, step_src hst] at hj; omega
            · rw [step_other (hsr.symm ▸ hjs) (hit ▸ hij.symm)] at hj; have := ho j h1 hjs; omega
          rw [hit, step_tgt] at hi
          have htq : t = q := by by_contra h; have := ho t h (hsr ▸ hst.symm); omega
          exact hij (hit.trans (htq.trans hjq.symm))
        · by_cases hjt : j = t
          · have hiq : i = q := by
              by_contra h1
              by_cases his : i = r
              · rw [his, ← hsr, step_src hst] at hi; omega
              · rw [step_other (hsr.symm ▸ his) hit] at hi; have := ho i h1 his; omega
            rw [hjt, step_tgt] at hj
            have htq : t = q := by by_contra h; have := ho t h (hsr ▸ hst.symm); omega
            exact hij (hiq.trans (htq.symm.trans hjt.symm))
          · by_cases his : i = r
            · rw [his, ← hsr, step_src hst] at hi; omega
            · by_cases hiq : i = q
              · by_cases hjs : j = r
                · rw [hjs, ← hsr, step_src hst] at hj; omega
                · have hjq : j ≠ q := fun h => hij (hiq.trans h.symm)
                  rw [step_other (hsr.symm ▸ hjs) hjt] at hj; have := ho j hjq hjs; omega
              · rw [step_other (hsr.symm ▸ his) hit] at hi; have := ho i hiq his; omega
    · -- SixOnes: needs a 6
      have hbs3 : b s ≤ 3 := by rcases hsq_or_sr with rfl | rfl <;> omega
      have hle4 (k : Fin n) : pebblingStep 1 b s t k ≤ 4 := by
        by_cases hks : k = s; · rw [hks, step_src hst]; omega
        by_cases hkt : k = t
        · rw [hkt, step_tgt]
          by_cases h1 : t = q; · rw [h1, hq3]
          by_cases h2 : t = r; · rw [h2, hr3]
          have := ho t h1 h2; omega
        · rw [step_other hks hkt]
          by_cases h1 : k = q; · rw [h1, hq3]; omega
          by_cases h2 : k = r; · rw [h2, hr3]; omega
          have := ho k h1 h2; omega
      have := hle4 i; omega

private theorem no_oddP_of_two_zeros_four_three {b : Fin n → ℕ} {q r z₁ z₂ : Fin n}
    (hqr : q ≠ r) (hz12 : z₁ ≠ z₂) (hz₁ : b z₁ = 0) (hz₂ : b z₂ = 0)
    (hq4 : b q = 4) (hr3 : b r = 3) (ho : ∀ k, k ≠ q → k ≠ r → b k ≤ 1) :
    NoOddPMove b := by
  intro c hc hodd
  rcases hodd with hall | ⟨_, hsf⟩ | hbig
  · exact not_bad_of_two hqr (by omega) (by omega) ((bad_iff_exists b).2 ⟨c, hc, hall⟩)
  · exact not_fourTwo_of_ne_two (fun k => by
      by_cases hkq : k = q; · subst hkq; omega
      by_cases hkr : k = r; · subst hkr; omega
      have := ho k hkq hkr; omega) ((fourTwo_iff_exists b).2 ⟨c, hc, hsf⟩)
  · obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
    have hsq_or_sr : s = q ∨ s = r := by
      by_contra h; push Not at h; have := ho s h.1 h.2; omega
    rcases hbig with ⟨i, hi, ho'⟩ | ⟨i, j, hij, hi, hj, ho'⟩ |
      ⟨i, j, z, hij, hiz, hjz, hi, hj, hz, ho'⟩ | ⟨i, hi, ho'⟩
    · by_cases htz1 : t = z₁
      · by_cases hiz2 : z₂ = i
        · rw [← hiz2, step_other (by rintro rfl; omega) (htz1 ▸ hz12.symm), hz₂] at hi; omega
        · have := ho' z₂ hiz2
          rw [step_other (by rintro rfl; omega) (htz1 ▸ hz12.symm), hz₂] at this; omega
      · by_cases hiz1 : z₁ = i
        · rw [← hiz1, step_other (by rintro rfl; omega) (Ne.symm htz1), hz₁] at hi; omega
        · have := ho' z₁ hiz1
          rw [step_other (by rintro rfl; omega) (Ne.symm htz1), hz₁] at this; omega
    · -- FiveOnesZero: `s` must be `r` and `t` must be `q`, leaving `2` zeros (`z₁, z₂`)!
      have hsr : s = r := by
        by_contra h; have hsq : s = q := hsq_or_sr.resolve_right h
        have hbs4 : b s = 4 := hsq ▸ hq4
        have hit : i = t := by
          by_contra hit
          by_cases his : i = q; · rw [his, ← hsq, step_src hst] at hi; omega
          by_cases hir : i = r
          · rw [hir, step_other (hsq ▸ hqr.symm) (hir ▸ hit), hr3] at hi; omega
          rw [step_other (hsq.symm ▸ his) hit] at hi; have := ho i his hir; omega
        rw [hit, step_tgt] at hi
        by_cases htr : t = r; · rw [htr, hr3] at hi; omega
        have := ho t (hsq ▸ hst.symm) htr; omega
      have hbs3 : b s = 3 := hsr ▸ hr3
      have htq : t = q := by
        by_contra h
        have hit : i = q := by
          by_contra hiq
          by_cases h2 : i = r; · rw [h2, ← hsr, step_src hst] at hi; omega
          by_cases hit : i = t; · rw [hit, step_tgt] at hi; have := ho t h (hsr ▸ hst.symm); omega
          rw [step_other (hsr.symm ▸ h2) hit] at hi; have := ho i hiq h2; omega
        rw [hit, step_other (hsr ▸ hqr) (Ne.symm (hit ▸ h)), hq4] at hi; omega
      have hbt4 : b t = 4 := htq ▸ hq4
      have hz1_0 : pebblingStep 1 b s t z₁ = 0 := by
        rw [step_other (by rintro rfl; omega) (by rintro rfl; omega), hz₁]
      have hz2_0 : pebblingStep 1 b s t z₂ = 0 := by
        rw [step_other (by rintro rfl; omega) (by rintro rfl; omega), hz₂]
      exact bigOddP_at_most_one_zero (Or.inr (Or.inl ⟨i, j, hij, hi, hj, ho'⟩)) hz12 hz1_0 hz2_0
    · -- ThreeThreeOnesZero: `s = q` gives `c q = 2`, `s = r` gives `c r = 1`!
      rcases hsq_or_sr with hsq | hsr
      · have hne_q (k : Fin n) (hkq : k = q) : pebblingStep 1 b s t k = 2 := by
          rw [hkq, ← hsq, step_src hst, hsq, hq4]
        by_cases hit : i = q; · have := hne_q i hit; omega
        by_cases hjt : j = q; · have := hne_q j hjt; omega
        have := ho' q (Ne.symm hit) (Ne.symm hjt)
          (by intro hqz; have := hne_q q rfl; rw [hqz] at this; omega)
        have := hne_q q rfl; omega
      · have hbs3 : b s = 3 := hsr ▸ hr3
        by_cases htz1 : t = z₁
        · have hq4' : pebblingStep 1 b s z₁ q = 4 := by
            rw [step_other (hsr ▸ hqr) (by rintro rfl; omega), hq4]
          by_cases hiq : i = q; · rw [hiq, htz1] at hi; omega
          by_cases hjq : j = q; · rw [hjq, htz1] at hj; omega
          have := ho' q (Ne.symm hiq) (Ne.symm hjq) (by rintro rfl; rw [htz1] at hz; omega)
          rw [htz1] at this; omega
        · by_cases htz2 : t = z₂
          · have hq4' : pebblingStep 1 b s z₂ q = 4 := by
              rw [step_other (hsr ▸ hqr) (by rintro rfl; omega), hq4]
            by_cases hiq : i = q; · rw [hiq, htz2] at hi; omega
            by_cases hjq : j = q; · rw [hjq, htz2] at hj; omega
            have := ho' q (Ne.symm hiq) (Ne.symm hjq) (by rintro rfl; rw [htz2] at hz; omega)
            rw [htz2] at this; omega
          · exact bigOddP_at_most_one_zero
              (Or.inr (Or.inr (Or.inl ⟨i, j, z, hij, hiz, hjz, hi, hj, hz, ho'⟩)))
              hz12 (by rw [step_other (by rintro rfl; omega) (Ne.symm htz1), hz₁])
              (by rw [step_other (by rintro rfl; omega) (Ne.symm htz2), hz₂])
    · -- SixOnes: max pile is `≤ 5`
      have hbs4 : b s ≤ 4 := by rcases hsq_or_sr with rfl | rfl <;> omega
      have hle5 (k : Fin n) : pebblingStep 1 b s t k ≤ 5 := by
        by_cases hks : k = s; · rw [hks, step_src hst]; omega
        by_cases hkt : k = t
        · rw [hkt, step_tgt]
          by_cases h1 : t = q; · rw [h1, hq4]
          by_cases h2 : t = r; · rw [h2, hr3]; omega
          have := ho t h1 h2; omega
        · rw [step_other hks hkt]
          by_cases h1 : k = q; · rw [h1, hq4]; omega
          by_cases h2 : k = r; · rw [h2, hr3]; omega
          have := ho k h1 h2; omega
      have := hle5 i; omega

private theorem exists_good_move_two_other (hn : 6 ≤ n) {a : Fin n → ℕ}
    {p q r : Fin n} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hmax : ∀ k, a k ≤ a p) (hq : 2 ≤ a q) (hr : 2 ≤ a r)
    (ho : ∀ k, k ≠ p → k ≠ q → k ≠ r → a k ≤ 1) :
    ∃ b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a, NoOddPMove b := by
  by_cases hM4 : 4 ≤ a p
  · by_cases h1 : ∃ o, a o = 1
    · obtain ⟨o, ho1⟩ := h1
      have hop : o ≠ p := by rintro rfl; omega
      have hoq : o ≠ q := by rintro rfl; omega
      have hor : o ≠ r := by rintro rfl; omega
      refine ⟨_, step_mem hop.symm (by omega),
        no_oddP_of_four_ge2 hpq hpr hop.symm hqr hoq.symm hor.symm
          (by rw [step_src hop.symm]; omega) (by rw [step_other hpq.symm hoq.symm]; omega)
          (by rw [step_other hpr.symm hor.symm]; omega) (by rw [step_tgt]; omega)⟩
    · push Not at h1
      have hother0 (k : Fin n) (hkp : k ≠ p) (hkq : k ≠ q) (hkr : k ≠ r) : a k = 0 := by
        have := ho k hkp hkq hkr; have := h1 k; omega
      have hcard_compl : 3 ≤ (Finset.univ \ {p, q, r} : Finset (Fin n)).card := by
        have hle : ({p, q, r} : Finset (Fin n)).card ≤ 3 := by
          have h1 := Finset.card_insert_le p {q, r}
          have h2 := Finset.card_insert_le q {r}
          have h3 : ({r} : Finset (Fin n)).card = 1 := Finset.card_singleton r
          omega
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ :=
        Finset.one_lt_card.1 (by omega : 1 < (Finset.univ \ {p, q, r} : Finset (Fin n)).card)
      obtain ⟨z₃, hz₃, hz13, hz23⟩ : ∃ z₃ ∈ (Finset.univ \ {p, q, r} : Finset (Fin n)),
          z₁ ≠ z₃ ∧ z₂ ≠ z₃ := by
        have hlt : 2 < (Finset.univ \ {p, q, r} : Finset (Fin n)).card := hcard_compl
        obtain ⟨z₃, hz₃, hne⟩ :=
          Finset.exists_mem_ne (by omega : 1 < (Finset.univ \ {p, q, r} : Finset (Fin n)).card) z₁
        by_cases h23 : z₂ = z₃
        · have hlt' :
              0 < (((Finset.univ \ {p, q, r} : Finset (Fin n)).erase z₁).erase z₂).card := by
            rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem hz₁]
            · omega
            · exact Finset.mem_erase.2 ⟨hz12.symm, hz₂⟩
          obtain ⟨w, hw⟩ := Finset.card_pos.1 hlt'
          simp only [Finset.mem_erase] at hw
          exact ⟨w, hw.2.2, hw.2.1.symm, hw.1.symm⟩
        · exact ⟨z₃, hz₃, hne.symm, h23⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hz₁ hz₂ hz₃
      refine ⟨_, step_mem hpq (by omega),
        no_oddP_of_three_zeros hz12 hz13 hz23
          (by rw [step_other hz₁.1 hz₁.2.1, hother0 z₁ hz₁.1 hz₁.2.1 hz₁.2.2])
          (by rw [step_other hz₂.1 hz₂.2.1, hother0 z₂ hz₂.1 hz₂.2.1 hz₂.2.2])
          (by rw [step_other hz₃.1 hz₃.2.1, hother0 z₃ hz₃.1 hz₃.2.1 hz₃.2.2])
          (not_bad_of_two hpq (by rw [step_src hpq]; omega) (by rw [step_tgt]; omega))
          (not_fourTwo_of_three_ne_zero hpq hpr hqr
            (by rw [step_src hpq]; omega) (by rw [step_tgt]; omega)
            (by rw [step_other hpr.symm hqr.symm]; omega))⟩
  · by_cases hM33 : a p = 3 ∧ (a q = 3 ∨ a r = 3)
    · rcases hM33 with ⟨hp3, hqr3⟩
      wlog hq3 : a q = 3 generalizing q r
      · rcases hqr3 with hq3 | hr3
        · exact this hpq hpr hqr hq hr ho (Or.inl hq3) hq3
        · exact this hpr hpq hqr.symm hr hq
            (fun k h1 h2 h3 => ho k h1 h3 h2) (Or.inl hr3) hr3
      by_cases hz1 : ∃ z, a z = 0 ∧ ∀ k, k ≠ z → a k ≠ 0
      · obtain ⟨z, hz, hnz⟩ := hz1
        have hzp : z ≠ p := by rintro rfl; omega
        have hzq : z ≠ q := by rintro rfl; omega
        have hzr : z ≠ r := by rintro rfl; omega
        refine ⟨_, step_mem hzp.symm (by omega), ?_⟩
        intro c hc hodd
        have hpos : ∀ k, pebblingStep 1 a p z k ≠ 0 :=
          forall_step (P := (· ≠ 0)) hzp.symm (by omega) (by omega) fun k hkp hkz => hnz k hkz
        rcases hodd with hall | ⟨_, hsf⟩ | hbig
        · exact not_bad_of_pos hpos ((bad_iff_exists _).2 ⟨c, hc, hall⟩)
        · exact not_fourTwo_of_pos (by omega) hpos ((fourTwo_iff_exists _).2 ⟨c, hc, hsf⟩)
        · obtain ⟨s, t, hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hc
          rcases bigOddP_step_of_pos hpos hst hs hbig with hs2 | ⟨hs3, ht1, ho'⟩ | ⟨hs3, ht5, ho'⟩
          · have hsr : s = r := by
              by_contra h
              by_cases hsp : s = p; · rw [hsp, step_src hzp.symm] at hs2; omega
              by_cases hsq : s = q; · rw [hsq, step_other hpq.symm hzq.symm] at hs2; omega
              by_cases hsz : s = z; · rw [hsz, step_tgt] at hs2; omega
              rw [step_other hsp hsz] at hs2; have := ho s hsp hsq h; omega
            have has2 : a s = 2 := by
              have hsp : s ≠ p := by rintro rfl; rw [step_src hzp.symm] at hs2; omega
              have hsz : s ≠ z := by rintro rfl; rw [step_tgt] at hs2; omega
              rw [step_other hsp hsz] at hs2; exact hs2
            subst hsr
            have hb_le3 : ∀ k, pebblingStep 1 a p z k ≤ 3 :=
              forall_step (P := (· ≤ 3)) hzp.symm (by omega) (by omega)
                fun k hkp _ => (hmax k).trans (by omega)
            rcases hbig with ⟨i, hi, ho'⟩ | ⟨i, j, hij, hi, hj, _⟩ |
              ⟨i, j, w, hij, hiw, hjw, hi, hj, hw, _⟩ | ⟨i, hi, _⟩
            · by_cases his : s = i
              · rw [← his, step_src hst, hs2] at hi; omega
              · have := ho' s his; rw [step_src hst, hs2] at this; omega
            · have := hb_le3 t; by_cases hit : i = t
              · rw [hit, step_tgt] at hi; omega
              · by_cases his : i = s; · rw [his, step_src hst] at hi; omega
                rw [step_other his hit] at hi; have := hb_le3 i; omega
            · have hle2_of_ne_q (k : Fin n) (hkq : k ≠ q) : pebblingStep 1 a p z k ≤ 2 := by
                by_cases hkp : k = p; · rw [hkp, step_src hzp.symm]; omega
                by_cases hkz : k = z; · rw [hkz, step_tgt]; omega
                rw [step_other hkp hkz]
                by_cases hks : k = s; · rw [hks]; omega
                have := ho k hkp hkq hks; omega
              by_cases hiq : i = q
              · by_cases hjt : j = t
                · rw [hjt, step_tgt] at hj
                  have := hle2_of_ne_q t
                    (by rintro rfl; rw [step_other hpq.symm hzq.symm] at hj; omega)
                  by_cases hts : t = s; · exact hst hts.symm
                  have hbt1 : pebblingStep 1 a p z t ≤ 1 := by
                    by_cases htp : t = p; · rw [htp, step_src hzp.symm]; omega
                    by_cases htz : t = z; · rw [htz, step_tgt]; omega
                    rw [step_other htp htz]
                    have := ho t htp
                      (by rintro rfl; rw [step_other hpq.symm hzq.symm] at hj; omega) hts
                    omega
                  omega
                · by_cases hjs : j = s; · rw [hjs, step_src hst] at hj; omega
                  rw [step_other hjs hjt] at hj
                  have := hle2_of_ne_q j (fun h => hij (hiq.trans h.symm)); omega
              · by_cases hjq : j = q
                · by_cases hit : i = t
                  · rw [hit, step_tgt] at hi
                    have hbt1 : pebblingStep 1 a p z t ≤ 1 := by
                      by_cases htp : t = p; · rw [htp, step_src hzp.symm]; omega
                      by_cases htz : t = z; · rw [htz, step_tgt]; omega
                      rw [step_other htp htz]
                      have := ho t htp
                        (by rintro rfl; rw [step_other hpq.symm hzq.symm] at hi; omega)
                        hst.symm
                      omega
                    omega
                  · by_cases his : i = s; · rw [his, step_src hst] at hi; omega
                    rw [step_other his hit] at hi
                    have := hle2_of_ne_q i hiq; omega
                · by_cases hit : i = t
                  · by_cases hjs : j = s; · rw [hjs, step_src hst] at hj; omega
                    rw [step_other hjs (hit ▸ hij.symm)] at hj
                    have := hle2_of_ne_q j hjq; omega
                  · by_cases his : i = s; · rw [his, step_src hst] at hi; omega
                    rw [step_other his hit] at hi
                    have := hle2_of_ne_q i hiq; omega
            · have := hb_le3 t; by_cases hit : i = t
              · rw [hit, step_tgt] at hi; omega
              · by_cases his : i = s; · rw [his, step_src hst] at hi; omega
                rw [step_other his hit] at hi; have := hb_le3 i; omega
          · by_cases hsr : s = r
            · subst hsr
              have hqt : q ≠ t := by
                rintro rfl; rw [step_other hpq.symm hzq.symm] at ht1; omega
              have := ho' q hqr hqt
              rw [step_other hpq.symm hzq.symm] at this; omega
            · have hrt : r ≠ t := by
                rintro rfl; rw [step_other hpr.symm hzr.symm] at ht1; omega
              have := ho' r (Ne.symm hsr) hrt
              rw [step_other hpr.symm hzr.symm] at this; omega
          · have hle3 : pebblingStep 1 a p z t ≤ 3 := by
              by_cases htp : t = p; · rw [htp, step_src hzp.symm]; omega
              by_cases htz : t = z; · rw [htz, step_tgt]; omega
              rw [step_other htp htz]; exact le_trans (hmax t) (by omega)
            omega
      · have hz02 : (∀ k, a k ≠ 0) ∨ ∃ z₁ z₂, z₁ ≠ z₂ ∧ a z₁ = 0 ∧ a z₂ = 0 := by
          by_cases hz : ∃ z, a z = 0
          · obtain ⟨z₁, hz₁⟩ := hz
            by_contra h; push Not at h
            exact hz1 ⟨z₁, hz₁, fun k hkz => h.2 z₁ k hkz.symm hz₁⟩
          · push Not at hz; exact Or.inl hz
        rcases hz02 with hpos | ⟨z₁, z₂, hz12, haz₁, haz₂⟩
        · by_cases hr2 : a r = 2
          · refine ⟨_, step_mem hpr (by omega),
              no_oddP_of_pos (by omega)
                (forall_step (P := (· ≠ 0)) hpr (by omega) (by omega) fun k _ _ => hpos k)
                (forall_step (P := (· ≠ 2)) hpr (by omega) (by omega) fun k hkp hkr => by
                  by_cases hkq : k = q; · subst hkq; omega
                  have := ho k hkp hkq hkr; have := hpos k; omega)
                ⟨q, r, hqr, by rw [step_other hpq.symm hqr]; omega, by rw [step_tgt]; omega⟩
                ?_⟩
            rintro ⟨i, j, -, hi, -⟩
            have hle3 : pebblingStep 1 a p r i ≤ 3 :=
              forall_step (P := (· ≤ 3)) hpr (by omega) (by omega)
                (fun k _ _ => (hmax k).trans (by omega)) i
            omega
          · have hr3 : a r = 3 := by have := hmax r; omega
            refine ⟨_, step_mem hpq (by omega),
              no_oddP_of_pos (by omega)
                (forall_step (P := (· ≠ 0)) hpq (by omega) (by omega) fun k _ _ => hpos k)
                (forall_step (P := (· ≠ 2)) hpq (by omega) (by omega) fun k hkp hkq => by
                  by_cases hkr : k = r; · subst hkr; omega
                  have := ho k hkp hkq hkr; have := hpos k; omega)
                ⟨q, r, hqr, by rw [step_tgt]; omega, by rw [step_other hpr.symm hqr.symm]; omega⟩
                ?_⟩
            rintro ⟨i, j, -, hi, -⟩
            have hle4 : pebblingStep 1 a p q i ≤ 4 :=
              forall_step (P := (· ≤ 4)) hpq (by omega) (by omega)
                (fun k _ _ => (hmax k).trans (by omega)) i
            omega
        · have hz₁p : z₁ ≠ p := by rintro rfl; omega
          have hz₁q : z₁ ≠ q := by rintro rfl; omega
          have hz₁r : z₁ ≠ r := by rintro rfl; omega
          have hz₂p : z₂ ≠ p := by rintro rfl; omega
          have hz₂q : z₂ ≠ q := by rintro rfl; omega
          have hz₂r : z₂ ≠ r := by rintro rfl; omega
          by_cases hr2 : a r = 2
          · refine ⟨_, step_mem hpr (by omega),
              no_oddP_of_two_zeros_three_three hqr hz12
                (by rw [step_other hz₁p hz₁r, haz₁])
                (by rw [step_other hz₂p hz₂r, haz₂])
                (by rw [step_other hpq.symm hqr]; omega)
                (by rw [step_tgt]; omega)
                fun k hkq hkr => ?_⟩
            by_cases hkp : k = p; · subst hkp; rw [step_src hpr]; omega
            rw [step_other hkp hkr]; exact ho k hkp hkq hkr
          · have hr3 : a r = 3 := by have := hmax r; omega
            refine ⟨_, step_mem hpq (by omega),
              no_oddP_of_two_zeros_four_three hqr hz12
                (by rw [step_other hz₁p hz₁q, haz₁])
                (by rw [step_other hz₂p hz₂q, haz₂])
                (by rw [step_tgt]; omega)
                (by rw [step_other hpr.symm hqr.symm]; omega)
                fun k hkq hkr => ?_⟩
            by_cases hkp : k = p; · subst hkp; rw [step_src hpq]; omega
            rw [step_other hkp hkq]; exact ho k hkp hkq hkr
    · -- `a p = 2 ∨ (a p = 3 ∧ a q = 2 ∧ a r = 2)`
      by_cases h1 : ∃ o, a o = 1
      · obtain ⟨o, ho1⟩ := h1
        have hop : o ≠ p := by rintro rfl; have := hmax q; omega
        have hoq : o ≠ q := by rintro rfl; omega
        have hor : o ≠ r := by rintro rfl; omega
        refine ⟨_, step_mem hop.symm (by have := hmax q; omega),
          no_oddP_of_three_ge2 hoq hor hqr (by rw [step_tgt]; omega)
            (by rw [step_other hpq.symm hoq.symm]; omega)
            (by rw [step_other hpr.symm hor.symm]; omega)
            (not_threeThree_of_le_two (forall_step (P := (· ≤ 2)) hop.symm
              (by have := hmax q; omega)
              (by omega) fun k hkp _ => by
                by_cases hkq : k = q; · rw [hkq]; have := hmax q; omega
                by_cases hkr : k = r; · rw [hkr]; have := hmax r; omega
                have := ho k hkp hkq hkr; omega))⟩
      · push Not at h1
        have hother0 (k : Fin n) (hkp : k ≠ p) (hkq : k ≠ q) (hkr : k ≠ r) : a k = 0 := by
          have := ho k hkp hkq hkr; have := h1 k; omega
        have hcard_compl : 3 ≤ (Finset.univ \ {p, q, r} : Finset (Fin n)).card := by
          have hle : ({p, q, r} : Finset (Fin n)).card ≤ 3 := by
            have h1 := Finset.card_insert_le p {q, r}
            have h2 := Finset.card_insert_le q {r}
            have h3 : ({r} : Finset (Fin n)).card = 1 := Finset.card_singleton r
            omega
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, hz12, hz13, hz23⟩ :=
          exists_three_of_sdiff (by omega : 3 ≤ (Finset.univ \ {p, q, r} : Finset (Fin n)).card)
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hz₁ hz₂ hz₃
        refine ⟨_, step_mem hpq (by have := hmax q; omega),
          no_oddP_of_three_zeros hz12 hz13 hz23
            (by rw [step_other hz₁.1 hz₁.2.1, hother0 z₁ hz₁.1 hz₁.2.1 hz₁.2.2])
            (by rw [step_other hz₂.1 hz₂.2.1, hother0 z₂ hz₂.1 hz₂.2.1 hz₂.2.2])
            (by rw [step_other hz₃.1 hz₃.2.1, hother0 z₃ hz₃.1 hz₃.2.1 hz₃.2.2])
            (not_bad_of_two hqr (by rw [step_tgt]; omega)
              (by rw [step_other hpr.symm hqr.symm]; omega))
            (not_fourTwo_of_ne_four (forall_step (P := (· ≠ 4)) hpq
              (by have := hmax q; omega) (by have := hmax q; omega)
              fun k hkp hkq => by
                by_cases hkr : k = r; · rw [hkr]; have := hmax r; omega
                rw [hother0 k hkp hkq hkr]; omega))⟩







private theorem oddP_move_to_oddP (hn : 3 ≤ n) {t : ℕ} {a b : Fin n → ℕ}
    (ha : OddP t a) (hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a) :
    ∃ c ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 b, OddP (t - 2) c := by
  rcases ha with hall | ⟨rfl, p, hp, hsf⟩ | ⟨p, hp, ho⟩ | ⟨p, z, hpz, hp, hz, ho⟩ |
    ⟨p, q, z, hpq, hpz, hqz, hp, hq, hz, ho⟩ | ⟨p, hp, ho⟩
  · obtain ⟨s, t, _, hs, _⟩ := (mem_pebblingMoves _ _ _ _).1 hb
    have := hall s; omega
  · obtain ⟨s, t', hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
    have hsp : s = p := by
      by_contra hsp; have := hsf s hsp; omega
    subst hsp
    obtain ⟨k, hks, hkt⟩ := Fin.exists_ne_and_ne_of_two_lt s t' hn
    refine ⟨_, step_mem hks.symm (by rw [step_src hst]; omega), Or.inl ?_⟩
    intro m
    by_cases hms : m = s
    · rw [hms, step_src hks.symm, step_src hst]; omega
    by_cases hmk : m = k
    · rw [hmk, step_tgt, step_other hks hkt, hsf k hks]
    by_cases hmt : m = t'
    · rw [hmt, step_other hst.symm (Ne.symm hkt), step_tgt, hsf t' hst.symm]
    · rw [step_other hms hmk, step_other hms hmt, hsf m hms]; omega
  · obtain ⟨s, t', hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
    have hsp : s = p := by
      by_contra hsp; have := ho s hsp; omega
    subst hsp
    refine ⟨_, step_mem hst.symm (by rw [step_tgt, ho t' hst.symm]), Or.inl ?_⟩
    intro m
    by_cases hmt : m = t'
    · rw [hmt, step_src hst.symm, step_tgt, ho t' hst.symm]; omega
    by_cases hms : m = s
    · rw [hms, step_tgt, step_src hst]; omega
    · rw [step_other hmt hms, step_other hms hmt, ho m hms]
  · obtain ⟨s, t', hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
    have hsp : s = p := by
      by_contra hsp
      by_cases hsz : s = z
      · subst hsz; omega
      · have := ho s hsp hsz; omega
    subst hsp
    by_cases htz : t' = z
    · subst htz
      refine ⟨_, step_mem hst (by rw [step_src hst]; omega),
        Or.inr (Or.inr (Or.inl ⟨t', by rw [step_tgt, step_tgt]; omega, fun k hkt => ?_⟩))⟩
      by_cases hks : k = s
      · rw [hks, step_src hpz, step_src hst]; omega
      · rw [step_other hks hkt, step_other hks hkt, ho k hks hkt]
    · refine ⟨_, step_mem hpz (by rw [step_src hst]; omega),
        Or.inr (Or.inr (Or.inl ⟨t', by rw [step_other hst.symm htz, step_tgt,
          ho t' hst.symm htz], fun k hkt => ?_⟩))⟩
      by_cases hks : k = s
      · rw [hks, step_src hpz, step_src hst]; omega
      by_cases hkz : k = z
      · rw [hkz, step_tgt, step_other (Ne.symm hpz) (Ne.symm htz), hz]
      · rw [step_other hks hkz, step_other hks hkt, ho k hks hkz]
  · obtain ⟨s, t', hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
    have hspq : s = p ∨ s = q := by
      by_contra h
      push Not at h
      by_cases hsz : s = z
      · subst hsz; omega
      · have := ho s h.1 h.2 hsz; omega
    wlog hsp : s = p generalizing p q
    · exact this q p hpq.symm hqz hpz hq hp (fun k hk1 hk2 hk3 => ho k hk2 hk1 hk3)
        hspq.symm (hspq.resolve_left hsp)
    subst hsp
    have hqs : q ≠ s := hpq.symm
    have hsz : s ≠ z := hpz
    have hqt : q ≠ z := hqz
    refine ⟨_, step_mem hqt (by
      by_cases htq : q = t'
      · rw [← htq, step_tgt]; omega
      · rw [step_other hqs htq]; omega), Or.inr (Or.inr (Or.inl ?_))⟩
    by_cases htq : t' = q
    · refine ⟨q, by rw [step_src hqt, htq, step_tgt]; omega, fun k hkq => ?_⟩
      by_cases hks : k = s
      · rw [hks, step_other hqs.symm hsz, step_src hst]; omega
      by_cases hkz : k = z
      · rw [hkz, step_tgt, step_other hsz.symm (htq ▸ hqt.symm), hz]
      · rw [step_other hkq hkz, step_other hks (htq ▸ hkq), ho k hks hkq hkz]
    · by_cases htz : t' = z
      · subst htz
        refine ⟨t', by rw [step_tgt, step_tgt]; omega, fun k hkt => ?_⟩
        by_cases hks : k = s
        · rw [hks, step_other hqs.symm hsz, step_src hst]; omega
        by_cases hkq : k = q
        · rw [hkq, step_src hqt, step_other hqs hqt]; omega
        · rw [step_other hkq hkt, step_other hks hkt, ho k hks hkq hkt]
      · refine ⟨t', by rw [step_other htq htz, step_tgt,
          ho t' hst.symm htq htz], fun k hkt => ?_⟩
        by_cases hks : k = s
        · rw [hks, step_other hqs.symm hsz, step_src hst]; omega
        by_cases hkq : k = q
        · rw [hkq, step_src hqt, step_other hqs (Ne.symm htq)]; omega
        by_cases hkz : k = z
        · rw [hkz, step_tgt, step_other hsz.symm (Ne.symm htz), hz]
        · rw [step_other hkq hkz, step_other hks hkt, ho k hks hkq hkz]
  · obtain ⟨s, t', hst, hs, rfl⟩ := (mem_pebblingMoves _ _ _ _).1 hb
    have hsp : s = p := by
      by_contra hsp; have := ho s hsp; omega
    subst hsp
    refine ⟨_, step_mem hst.symm (by rw [step_tgt, ho t' hst.symm]),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨s, t', hst,
        by rw [step_tgt, step_src hst]; omega,
        by rw [step_src hst.symm, step_tgt, ho t' hst.symm],
        fun k hks hkt => by rw [step_other hkt hks, step_other hks hkt, ho k hks]⟩)))⟩



private theorem exists_good_move (hn : 6 ≤ n) (heven : Even n) {a : Fin n → ℕ}
    (htot : Odd (∑ k, a k)) (hnot_oddP : ¬ OddP (∑ k, a k) a) :
    ∃ b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a, NoOddPMove b := by
  have h1 : ¬ AllLeOne a := fun h => hnot_oddP (Or.inl h)
  obtain ⟨p, -, hmax⟩ := Finset.exists_max_image Finset.univ a
    (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
  replace hmax : ∀ k, a k ≤ a p := fun k => hmax k (Finset.mem_univ k)
  have hM : 2 ≤ a p := by
    by_contra h; exact h1 fun k => by have := hmax k; omega
  by_cases hq : ∃ q, q ≠ p ∧ 2 ≤ a q
  · obtain ⟨q, hqp, hq2⟩ := hq
    by_cases hr : ∃ r, r ≠ p ∧ r ≠ q ∧ 2 ≤ a r
    · obtain ⟨r, hrp, hrq, hr2⟩ := hr
      by_cases hs : ∃ s, s ≠ p ∧ s ≠ q ∧ s ≠ r ∧ 2 ≤ a s
      · obtain ⟨s, hsp, hsq, hsr, hs2⟩ := hs
        exact exists_good_move_ge3_other hn hqp.symm hrp.symm hsp.symm hrq.symm hsq.symm hsr.symm
          hmax hq2 hr2 hs2
      · push Not at hs
        exact exists_good_move_two_other hn hqp.symm hrp.symm hrq.symm hmax hq2 hr2
          fun k hkp hkq hkr => by have := hs k hkp hkq hkr; omega
    · push Not at hr
      exact exists_good_move_one_other hn heven htot hnot_oddP hqp.symm hmax hq2
        fun k hkp hkq => by have := hr k hkp hkq; omega
  · push Not at hq
    exact exists_good_move_zero_other hn heven htot hnot_oddP hM
      fun k hkp => by have := hq k hkp; omega

private theorem isP_iff_of_total (hn : 6 ≤ n) (heven : Even n) (t : ℕ) :
    ∀ a : Fin n → ℕ, (∑ k, a k) = t →
      (Even t → (IsP (pebblingGame (⊤ : SimpleGraph (Fin n)) 1) a ↔ NoOddPMove a)) ∧
      (Odd t → (IsP (pebblingGame (⊤ : SimpleGraph (Fin n)) 1) a ↔ OddP t a)) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro a ha
    have total {b : Fin n → ℕ} (hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a) :
        (∑ k, b k) + 1 = t := ha ▸ move_total hb
    constructor
    · intro he
      have hopt (b : Fin n → ℕ) (hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a) :
          IsP (pebblingGame (⊤ : SimpleGraph (Fin n)) 1) b ↔ OddP (∑ k, b k) b := by
        have ht := total hb
        exact (ih _ (by omega) b rfl).2 (by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega)
      constructor
      · intro hP c hc hodd
        exact (isP_iff _ _).1 hP c hc ((hopt c hc).2 hodd)
      · intro hno
        exact (isP_iff _ _).2 fun b hb hP => hno b hb ((hopt b hb).1 hP)
    · intro ho
      have hopt (b : Fin n → ℕ) (hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin n)) 1 a) :
          IsP (pebblingGame (⊤ : SimpleGraph (Fin n)) 1) b ↔ NoOddPMove b := by
        have ht := total hb
        exact (ih _ (by omega) b rfl).1 (by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega)
      constructor
      · intro hP
        by_contra hnot
        obtain ⟨b, hb, hno⟩ := exists_good_move hn heven (ha ▸ ho) (ha ▸ hnot)
        exact (isP_iff _ _).1 hP b hb ((hopt b hb).2 hno)
      · intro hodd
        exact (isP_iff _ _).2 fun b hb hP => by
          obtain ⟨c, hc, hcodd⟩ := oddP_move_to_oddP (by omega) hodd hb
          have hsum : (∑ k, c k) = t - 2 := by
            have := move_total hc; have := total hb; omega
          exact ((hopt b hb).1 hP) c hc (hsum ▸ hcodd)

/-- **All-N threshold of $(2:1)$-pebbling on $K_n$ for even $n$.** For every even $n \ge 6$, the
least number $m$ such that every $(2:1)$-pebbling game on the complete graph $K_n$ with $m$
pebbles in total is an N-game, written $m^{(2:1)}(K_n)$, exists and equals $n + 7$.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 1(e), quoting Fiorini, Lind, Woldar, and Wong (2021). -/
public theorem isLeast_pebblingAllNTotals_complete_even (n : ℕ) (hn : 6 ≤ n)
    (heven : Even n) : IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin n)) 1) (n + 7) := by
  have hclass := isP_iff_of_total (n := n) hn heven
  refine ⟨fun a ha hP => ?_, fun m hm => ?_⟩
  · -- With `n + 7` pebbles, `n + 7` is odd and exceeds all 6 `OddP` families!
    have hodd : Odd (n + 7) := by obtain ⟨c, hc⟩ := heven; exact ⟨c + 3, by omega⟩
    rcases ((hclass _ a ha).2 hodd).1 hP with hall | ⟨h5, -⟩ | ⟨p, hp, ho⟩ |
      ⟨p, z, hpz, hp, hz, ho⟩ | ⟨p, q, z, hpq, hpz, hqz, hp, hq, hz, ho⟩ | ⟨p, hp, ho⟩
    · have hle : (∑ k, a k) ≤ ∑ _k : Fin n, 1 := Finset.sum_le_sum fun k _ => hall k
      simp only [Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul,
        mul_one] at hle
      omega
    · omega
    · have hsum : (∑ k, a k) = a p + (n - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          Finset.sum_congr rfl fun k hk => ho k (Finset.ne_of_mem_erase hk)]
        simp [Finset.card_erase_of_mem]
      omega
    · have hones : ∀ k ∈ (Finset.univ \ {p, z} : Finset (Fin n)), a k = 1 := by
        intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or] at hk
        exact ho k hk.1 hk.2
      have hsub : ({p, z} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hcard2 : ({p, z} : Finset (Fin n)).card = 2 := Finset.card_pair hpz
      have hsum : (∑ k, a k) = 5 + (n - 2) := by
        rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard2,
          smul_eq_mul, mul_one, Finset.sum_pair hpz, hp, hz]
        omega
      omega
    · have hones : ∀ k ∈ (Finset.univ \ {p, q, z} : Finset (Fin n)), a k = 1 := by
        intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or] at hk
        exact ho k hk.1 hk.2.1 hk.2.2
      have hsub : ({p, q, z} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hcard3 : ({p, q, z} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hqz]
        simp [hpq, hpz]
      have hsum : (∑ k, a k) = 6 + (n - 3) := by
        rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hones, Finset.sum_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hcard3,
          smul_eq_mul, mul_one, Finset.sum_insert, Finset.sum_pair hqz, hp, hq, hz]
        · omega
        · simp [hpq, hpz]
      omega
    · have hsum : (∑ k, a k) = a p + (n - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          Finset.sum_congr rfl fun k hk => ho k (Finset.ne_of_mem_erase hk)]
        simp [Finset.card_erase_of_mem]
      omega
  · by_contra hlt
    push Not at hlt
    by_cases hmn : m ≤ n
    · refine hm (fun k => if (k : ℕ) < m then 1 else 0) ?_
        (pebblingGame_isP_of_forall_le _ _ _ fun k => by split_ifs <;> omega)
      rw [Finset.sum_boole, Nat.cast_id, Fin.card_filter_val_lt]
      omega
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hm_cases : m = n' + 2 ∨ m = n' + 3 ∨ m = n' + 4 ∨ m = n' + 5 ∨
          m = n' + 6 ∨ m = n' + 7 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · -- `m = n + 1`: `(2, 1, ..., 1)` (`TwoOnes`)
        have hsum : (∑ k, (Fin.cons 2 fun _ => 1 : Fin (n' + 1) → ℕ) k) = n' + 2 := by
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
            Finset.card_univ,
                Fintype.card_fin, smul_eq_mul, mul_one]
          omega
        refine hm _ hsum (((hclass _ _ hsum).2 (by obtain ⟨c, hc⟩ := heven; exact ⟨c, by omega⟩)).2
          (Or.inr (Or.inr (Or.inl ⟨0, rfl, fun k hk => by cases k using Fin.cases <;> simp_all⟩))))
      · -- `m = n + 2`: `(n + 2, 0, ..., 0)` (`NoOddPMove`)
        let a : Fin (n' + 1) → ℕ := Fin.cons (n' + 3) fun _ => 0
        have hsum : (∑ k, a k) = n' + 3 := by
          simp [a, Fin.sum_univ_succ]
        refine hm a hsum
          (((hclass _ a hsum).1 (by obtain ⟨c, hc⟩ := heven; exact ⟨c + 1, by omega⟩)).2 ?_)
        exact no_oddP_of_single_ge8 (by omega) (p := 0) (by simp [a]; omega) fun k hk => by
          cases k using Fin.cases with
          | zero => exact absurd rfl hk
          | succ _ => simp [a]
      · -- `m = n + 3`: `(5, 0, 1, ..., 1)` (`FiveOnesZero`)
        obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by omega⟩
        let a : Fin (n'' + 2) → ℕ := Fin.cons 5 (Fin.cons 0 fun _ => 1)
        have hsum : (∑ k, a k) = n'' + 5 := by
          simp only [a, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
            Finset.card_univ,
                Fintype.card_fin, smul_eq_mul, mul_one]
          omega
        refine hm a hsum
          (((hclass _ a hsum).2 (by obtain ⟨c, hc⟩ := heven; exact ⟨c + 1, by omega⟩)).2
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 1, by simp, rfl, rfl, fun k hk0 hk1 => by
            cases k using Fin.cases with
            | zero => exact absurd rfl hk0
            | succ j => cases j using Fin.cases with
              | zero => exact absurd rfl hk1
              | succ _ => simp [a]⟩)))))
      · -- `m = n + 4`: `(n + 4, 0, ..., 0)` (`NoOddPMove`)
        let a : Fin (n' + 1) → ℕ := Fin.cons (n' + 5) fun _ => 0
        have hsum : (∑ k, a k) = n' + 5 := by
          simp [a, Fin.sum_univ_succ]
        refine hm a hsum
          (((hclass _ a hsum).1 (by obtain ⟨c, hc⟩ := heven; exact ⟨c + 2, by omega⟩)).2 ?_)
        exact no_oddP_of_nine (i := 0) (by simp [a]; omega)
      · -- `m = n + 5`: `(6, 1, ..., 1)` (`SixOnes`)
        have hsum : (∑ k, (Fin.cons 6 fun _ => 1 : Fin (n' + 1) → ℕ) k) = n' + 6 := by
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
            Finset.card_univ,
                Fintype.card_fin, smul_eq_mul, mul_one]
          omega
        refine hm _ hsum
          (((hclass _ _ hsum).2 (by obtain ⟨c, hc⟩ := heven; exact ⟨c + 2, by omega⟩)).2
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, rfl, fun k hk => by
            cases k using Fin.cases <;> simp_all⟩))))))
      · -- `m = n + 6`: `(n + 6, 0, ..., 0)` (`NoOddPMove`)
        let a : Fin (n' + 1) → ℕ := Fin.cons (n' + 7) fun _ => 0
        have hsum : (∑ k, a k) = n' + 7 := by
          simp [a, Fin.sum_univ_succ]
        refine hm a hsum
          (((hclass _ a hsum).1 (by obtain ⟨c, hc⟩ := heven; exact ⟨c + 3, by omega⟩)).2 ?_)
        exact no_oddP_of_nine (i := 0) (by simp [a]; omega)

end MetaMathlibExt
