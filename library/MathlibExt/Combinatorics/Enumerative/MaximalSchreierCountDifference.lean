/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedSchreierPadovan

/-!
# Maximal $(1, q)$-Schreier sets and differences of Schreier counts

For a positive integer `q`, the number of maximal `(1, q)`-Schreier sets with maximum `n ≥ 1`
is `2 |S^{1/q}_n| - |S^{1/q}_{n+1}|`, where `|S^{1/q}_m|` counts the `(1, q)`-Schreier sets with
maximum `m` (`maximalSchreierCount_eq_two_mul_sub`, Theorem 9 of Chu and Vasseur).

A `(1, q)`-Schreier set with maximum `n + 1` either omits `n`, and then lowering its maximum to
`n` gives a `(1, q)`-Schreier set with maximum `n`, or contains `n`, and then removing `n + 1`
gives a `(1, q)`-Schreier set with maximum `n` that is not maximal.
-/

namespace MetaMathlibExt.maximalSchreierCount_eq_two_mul_sub

open Finset

/-- The `(1, q)`-Schreier sets with maximum `n`, with the cardinality raised by `t` in the
Schreier condition: `t = 0` gives all of them and `t = 1` the non-maximal ones. -/
private def family (q t n : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 n).powerset.filter fun F => n ∈ F ∧ ∀ x ∈ F, F.card + t ≤ q * x

private theorem card_family_zero (q n : ℕ) : (family q 0 n).card = schreierCount 1 q n := by
  unfold schreierCount family
  simp only [Nat.add_zero, Nat.one_mul]

/-- The maximal sets are the Schreier sets whose condition is tight at some element. -/
private theorem maximalSchreierCount_add_card_family_one (q n : ℕ) :
    maximalSchreierCount 1 q n + (family q 1 n).card = (family q 0 n).card := by
  rw [← card_filter_add_card_filter_not (s := family q 0 n)
    (fun F => ∃ x ∈ F, q * x = F.card)]
  congr 1
  · unfold maximalSchreierCount family
    rw [filter_filter]
    simp only [Nat.add_zero, Nat.one_mul, and_assoc]
  · unfold family
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro F _
    constructor
    · rintro ⟨hn, h⟩
      exact ⟨⟨hn, fun x hx => (h x hx).trans' (Nat.le_succ _)⟩,
        fun ⟨x, hx, he⟩ => by have := h x hx; omega⟩
    · rintro ⟨⟨hn, h⟩, hne⟩
      refine ⟨hn, fun x hx => ?_⟩
      have := h x hx
      have : q * x ≠ F.card := fun he => hne ⟨x, hx, he⟩
      omega

/-- For positive `q` and `b`, the `(1, q)`-Schreier sets with maximum `b` are equinumerous
with the subsets `R` of `{1, …, b - 1}` satisfying `R.card + 1 ≤ q * x` for every `x ∈ R`. -/
private theorem card_family_erase {q b : ℕ} (hq : 1 ≤ q) (hb : 1 ≤ b) :
    (family q 0 b).card = (((Icc 1 b).erase b).powerset.filter fun R =>
      ∀ x ∈ R, R.card + 1 ≤ q * x).card := by
  unfold family
  refine card_bij (fun F _ => F.erase b) ?_ ?_ ?_
  · intro F hF
    obtain ⟨hsub, hbF, hsch⟩ := mem_filter.mp hF
    refine mem_filter.mpr ⟨mem_powerset.mpr (erase_subset_erase b (mem_powerset.mp hsub)), ?_⟩
    intro x hx
    rw [card_erase_add_one hbF]
    exact hsch x (mem_of_mem_erase hx)
  · intro F hF G hG h
    exact erase_injOn' b (mem_filter.mp hF).2.1 (mem_filter.mp hG).2.1 h
  · intro R hR
    obtain ⟨hR, hsch⟩ := mem_filter.mp hR
    obtain ⟨hsub, hnot⟩ := subset_erase.mp (mem_powerset.mp hR)
    have hins := insert_subset (mem_Icc.mpr ⟨hb, le_rfl⟩) hsub
    refine ⟨insert b R, mem_filter.mpr ⟨mem_powerset.mpr hins, mem_insert_self .., ?_⟩,
      erase_insert hnot⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · refine (card_mono hins).trans ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.le_mul_of_pos_left x hq
    · rw [← card_erase_add_one (mem_insert_self b R), erase_insert hnot]
      exact hsch x hx

/-- Splitting the Schreier sets with maximum `n + 1` by whether they contain `n`. -/
private theorem card_family_succ {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (family q 0 (n + 1)).card = (family q 0 n).card + (family q 1 n).card := by
  have hI : Ico 1 n.succ = Icc 1 n := Ico_succ_right_eq_Icc 1 n
  rw [card_family_erase hq (Nat.succ_pos n), Icc_erase_right, hI, card_family_erase hq hn,
    add_comm, ← card_filter_add_card_filter_not (fun R : Finset ℕ => n ∈ R)]
  congr 2 <;> rw [filter_comm]
  · unfold family
    rw [filter_filter]
  · congr 1
    ext R
    simp only [mem_filter, mem_powerset, subset_erase]

end MetaMathlibExt.maximalSchreierCount_eq_two_mul_sub

namespace MetaMathlibExt

/-- **Maximal $(1, q)$-Schreier sets counted by $(1, q)$-Schreier sets.** Fix a positive integer
$q$. For each $m$, let $|S^{1/q}_m|$ be the number of sets $F \subseteq \{1, \dots, m\}$ with
$m \in F$ and $q \min F \ge |F|$, and let $|M^{1/q}_m|$ be the number of those with
$q \min F = |F|$. Then $|M^{1/q}_n| = 2|S^{1/q}_n| - |S^{1/q}_{n+1}|$ for every positive integer
$n$.

Source: Hùng Việt Chu and Zachary Louis Vasseur, *Linear Recurrences of Generalized Schreier
Sets Revisited*, Journal of Integer Sequences 29 (2026), Article 26.2.2, Theorem 9
(`jis-2026-26.2.2-thm-9`). -/
public theorem maximalSchreierCount_eq_two_mul_sub {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (maximalSchreierCount 1 q n : ℤ) = 2 * schreierCount 1 q n - schreierCount 1 q (n + 1) := by
  have hmax := maximalSchreierCount_eq_two_mul_sub.maximalSchreierCount_add_card_family_one q n
  have hsucc := maximalSchreierCount_eq_two_mul_sub.card_family_succ hq hn
  have hn' := maximalSchreierCount_eq_two_mul_sub.card_family_zero q n
  have hn'' := maximalSchreierCount_eq_two_mul_sub.card_family_zero q (n + 1)
  omega

end MetaMathlibExt
