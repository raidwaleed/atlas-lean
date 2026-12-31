/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.GroupWithZero.Nat
public import MathlibExt.Combinatorics.Enumerative.TribonacciCanonization
import MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber

/-!
# Boundary and weight under leftmost Tribonacci carrying

If a word and its leftmost carry output both contain an improper digit, carrying
on the padded word does not move its improper boundary left or increase its weight.
The proof expresses the weight as a scan and bounds
positive runs before the selected carry.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Lemma 15 (`jis-2025-25.5.4-lem-15`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Weight of an improper word.** Let $w$ be a word of natural-number digits, written most
significant digit first, and let $v = 0w$ be $w$ padded with a $0$ on the left, with positions
numbered from $0$. Let $p$ be the position of the leftmost digit $\ge 2$ of $v$ (the improper
boundary), or the length of $v$ if there is no such digit. The weight of $w$ is the sum of the
digits of $v$ that come after the last $0$ of $v$ before position $p$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Section 6.1. -/
public def tribonacciImproperWeight (w : List ℕ) : ℕ :=
  let v := 0 :: w
  let p := v.findIdx (fun d => 2 ≤ d)
  ((v.take p).reverse.takeWhile (fun d => d ≠ 0)).sum + (v.drop p).sum

private def scanWeight (s : ℕ) : List ℕ → ℕ
  | [] => s
  | d :: w => if 2 ≤ d then s + (d :: w).sum
    else scanWeight (if d = 0 then 0 else s + d) w

private theorem scanWeight_le_sum (s : ℕ) (w : List ℕ) :
    scanWeight s w ≤ s + w.sum := by
  induction w generalizing s with
  | nil => simp [scanWeight]
  | cons d w ih =>
    rw [scanWeight]
    split
    · rfl
    · refine (ih _).trans ?_
      rw [List.sum_cons]
      split <;> omega

private theorem scanWeight_mono (w : List ℕ) (s t : ℕ) (h : s ≤ t) :
    scanWeight s w ≤ scanWeight t w := by
  induction w generalizing s t with
  | nil => exact h
  | cons d w ih =>
    simp only [scanWeight]
    split
    · omega
    · apply ih
      split <;> omega

private theorem scanWeight_formula (w r : List ℕ) :
    scanWeight (r.takeWhile (fun d => d ≠ 0)).sum w =
      (((w.take (w.findIdx (fun d => 2 ≤ d))).reverse ++ r).takeWhile
        (fun d => d ≠ 0)).sum + (w.drop (w.findIdx (fun d => 2 ≤ d))).sum := by
  induction w generalizing r with
  | nil => simp [scanWeight]
  | cons d w ih =>
    by_cases hd : 2 ≤ d
    · simp [scanWeight, List.findIdx_cons, hd]
    · by_cases h0 : d = 0 <;>
        simpa [scanWeight, List.findIdx_cons, hd, h0, List.reverse_cons, List.append_assoc,
          Nat.add_comm _ d] using ih (d :: r)

/-- **Inverting leftmost carrying on $dw$.** If leftmost carrying on the word $dw$ gives $u$,
then $w = abc\,r$ for some digits $a, b, c$ and word $r$, and either $a, b, c > 0$ and
$u = (d+1)(a-1)(b-1)(c-1)r$, or not all of $a, b, c$ are positive, leftmost carrying on $w$
gives some word $v$, and $u = dv$. -/
private theorem carry_cons_eq_some {d : ℕ} {w u : List ℕ}
    (hu : tribonacciLeftmostCarry (d :: w) = some u) :
    ∃ a b c rest, w = a :: b :: c :: rest ∧
      ((0 < a ∧ 0 < b ∧ 0 < c) ∧ u = (d + 1) :: (a - 1) :: (b - 1) :: (c - 1) :: rest ∨
        ¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ∃ v, tribonacciLeftmostCarry w = some v ∧ u = d :: v) := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [tribonacciLeftmostCarry] at hu
  · simp [tribonacciLeftmostCarry] at hu
  · simp [tribonacciLeftmostCarry] at hu
  · refine ⟨a, b, c, rest, rfl, ?_⟩
    rw [tribonacciLeftmostCarry] at hu
    split at hu
    · rename_i h
      exact Or.inl ⟨h, (Option.some.inj hu).symm⟩
    · rename_i h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hu
      exact Or.inr ⟨h, v, hv, rfl⟩

private theorem carry_sum (w u : List ℕ) (hu : tribonacciLeftmostCarry w = some u) :
    u.sum + 2 = w.sum := by
  induction w generalizing u with
  | nil => simp [tribonacciLeftmostCarry] at hu
  | cons d w ih =>
    obtain ⟨a, b, c, rest, rfl, ⟨h, rfl⟩ | ⟨-, v, hc, rfl⟩⟩ := carry_cons_eq_some hu
    · simp only [List.sum_cons]
      omega
    · have hs := ih v hc
      simp only [List.sum_cons] at hs ⊢
      omega

private theorem local_boundary (a b c : ℕ) (rest : List ℕ) :
    (0 :: a :: b :: c :: rest).findIdx (fun d => 2 ≤ d) ≤
      (1 :: (a - 1) :: (b - 1) :: (c - 1) :: rest).findIdx (fun d => 2 ≤ d) := by
  simp only [List.findIdx_cons]
  split_ifs <;> simp_all

private theorem local_weight (s a b c : ℕ) (rest : List ℕ)
    (hs : s ≤ 2) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    scanWeight s (1 :: (a - 1) :: (b - 1) :: (c - 1) :: rest) ≤
      scanWeight s (0 :: a :: b :: c :: rest) := by
  by_cases h : 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c
  · have hsum : scanWeight s (0 :: a :: b :: c :: rest) = (a :: b :: c :: rest).sum := by
      simp [scanWeight, ha.ne', hb.ne', hc.ne', Nat.add_assoc]
      omega
    rw [hsum]
    refine (scanWeight_le_sum _ _).trans ?_
    simp only [List.sum_cons]
    omega
  · obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 := by omega
    simpa [scanWeight] using scanWeight_mono rest 0 3 (by omega)

private theorem run_length_le_two_iff (a b c : ℕ) (rest : List ℕ) :
    ((a :: b :: c :: rest).takeWhile (fun d => d ≠ 0)).length ≤ 2 ↔
      ¬ (0 < a ∧ 0 < b ∧ 0 < c) := by
  simp only [List.takeWhile_cons, decide_eq_true_eq]
  split_ifs <;> simp <;> omega

private theorem carry_scan (w u : List ℕ) (s : ℕ)
    (hrun : s + (w.takeWhile (fun d => d ≠ 0)).length ≤ 2)
    (hw : ∃ d ∈ w, 2 ≤ d) (hu : tribonacciLeftmostCarry w = some u)
    (hu' : ∃ d ∈ u, 2 ≤ d) :
    w.findIdx (fun d => 2 ≤ d) ≤ u.findIdx (fun d => 2 ≤ d) ∧
      scanWeight s u ≤ scanWeight s w := by
  induction w generalizing u s with
  | nil => simp [tribonacciLeftmostCarry] at hu
  | cons d w ih =>
    obtain ⟨a, b, c, rest, rfl, ⟨h, rfl⟩ | ⟨h, v, hc, rfl⟩⟩ := carry_cons_eq_some hu
    · have hd : d = 0 := by
        by_contra hd
        rw [List.takeWhile_cons, ite_eq_left (decide_eq_true hd), List.length_cons] at hrun
        exact (run_length_le_two_iff a b c rest).mp (by omega) h
      subst d
      have hs : s ≤ 2 := by simpa using hrun
      exact ⟨local_boundary a b c rest,
        local_weight s a b c rest hs h.1 h.2.1 h.2.2⟩
    · by_cases hd : 2 ≤ d
      · have hs := carry_sum (a :: b :: c :: rest) v hc
        constructor
        · simp [List.findIdx_cons, hd]
        · simp only [scanWeight, hd, ite_true, List.sum_cons] at hs ⊢
          omega
      · have hr : (if d = 0 then 0 else s + d) +
            ((a :: b :: c :: rest).takeWhile (fun d => d ≠ 0)).length ≤ 2 := by
          by_cases h0 : d = 0
          · simpa [h0] using (run_length_le_two_iff a b c rest).mpr h
          · have hd1 : d = 1 := by omega
            simpa [hd1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrun
        rw [List.exists_mem_cons_iff, or_iff_right hd] at hw hu'
        simpa [List.findIdx_cons, scanWeight, hd] using ih v _ hr hw hc hu'

private theorem improperWeight_eq_scan (w : List ℕ) :
    tribonacciImproperWeight w = scanWeight 0 w := by
  simpa [tribonacciImproperWeight, scanWeight] using (scanWeight_formula (0 :: w) []).symm

/-- **Leftmost carrying does not move the improper boundary left or raise the weight.** Let $w$ be
a word of natural-number digits, written most significant digit first, with some digit $\ge 2$.
Suppose leftmost carrying applied to the padded word $0w$ gives a word $u$ (of the same length as
$0w$) that still has a digit $\ge 2$. Then the position of the leftmost digit $\ge 2$ in $u$ is at
least its position in $0w$, and the weight of $u$ is at most the weight of $w$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Lemma 15 (`jis-2025-25.5.4-lem-15`). -/
public theorem tribonacciLeftmostCarry_boundary_weight (w u : List ℕ)
    (hw : ∃ d ∈ w, 2 ≤ d) (hu : tribonacciLeftmostCarry (0 :: w) = some u)
    (hu' : ∃ d ∈ u, 2 ≤ d) :
    (0 :: w).findIdx (fun d => 2 ≤ d) ≤ u.findIdx (fun d => 2 ≤ d) ∧
      tribonacciImproperWeight u ≤ tribonacciImproperWeight w
    := by
  have hw0 : ∃ d ∈ 0 :: w, 2 ≤ d := by
    rcases hw with ⟨d, hd, h2⟩
    exact ⟨d, List.mem_cons_of_mem 0 hd, h2⟩
  have h := carry_scan (0 :: w) u 0 (by simp) hw0 hu hu'
  exact ⟨h.1, by simpa [improperWeight_eq_scan, scanWeight] using h.2⟩

end

end MetaMathlibExt
