/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting the largest denominator into several terms

An expansion may gain `m` terms in one operation without changing its sum. The
inequality `m < n²` ensures the last linear denominator differs from every product.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

private def edge (n i : ℕ) : ℕ := (n + i) * (n + i + 1)

private theorem edge_strictMono (n : ℕ) : StrictMono (edge n) := by
  intro i j hij
  exact (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hij n) (Nat.succ_pos (n + i))).trans_le
    (Nat.mul_le_mul_left (n + j) (by omega))

private theorem sum_edges {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (∑ i ∈ range m, (1 : ℚ) / edge n i) + 1 / (n + m : ℕ) = 1 / n := by
  let f := fun i : ℕ ↦ (1 : ℚ) / (n + i : ℕ)
  have he (i : ℕ) : (1 : ℚ) / edge n i = f i - f (i + 1) := by
    dsimp [f, edge]
    push_cast
    have ht : 0 < (n : ℚ) + i := by positivity
    have ht' : 0 < (n : ℚ) + i + 1 := by positivity
    rw [← add_assoc]
    field_simp
    ring
  rw [sum_congr rfl (fun i _ ↦ he i), sum_range_sub' f]
  simp [f]

private theorem split_one {n m : ℕ} (hn : 0 < n) (hm : m < n ^ 2) :
    ∃ t : Finset ℕ, t.card = m + 1 ∧ (∀ d ∈ t, n ≤ d ∧ d ≤ (n + m) ^ 2) ∧
      (∑ d ∈ t, (1 : ℚ) / d) = 1 / n := by
  let e : ℕ ↪ ℕ := ⟨edge n, (edge_strictMono n).injective⟩
  let u := (range m).map e
  have hl (i : ℕ) : n + m < e i := calc
    n + m < n * (n + 1) := by nlinarith
    _ ≤ e i := by simpa [e, edge] using (edge_strictMono n).monotone (Nat.zero_le i)
  have hfresh : n + m ∉ u := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_map.mp h
    exact (hl i).ne hi.symm
  refine ⟨insert (n + m) u, by simp [hfresh, u], ?_, ?_⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact ⟨by omega, Nat.le_self_pow (by decide) _⟩
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hd
      have him := mem_range.mp hi
      refine ⟨by have h := hl i; omega, ?_⟩
      rw [pow_two]
      exact Nat.mul_le_mul (by omega : n + i ≤ n + m) (by omega : n + i + 1 ≤ n + m)
  · rw [sum_insert hfresh, show u = (range m).map e from rfl, sum_map, add_comm]
    exact sum_edges hn m

/-- If `n` is the largest member of a finite set of positive denominators `s` and `m < n²`,
there is a set of `s.card + m` distinct positive denominators with the same rational reciprocal
sum, all at most `(n + m)²`.

Source: [G. Martin, *Denser Egyptian fractions* (p. 252, proof of Prop. 7)][martin2000denser]. -/
public theorem split_max_denominator (s : Finset ℕ) {n m : ℕ} (h₀ : 0 ∉ s) (hn : n ∈ s)
    (hmax : ∀ d ∈ s, d ≤ n) (hm : m < n ^ 2) :
    ∃ t : Finset ℕ, t.card = s.card + m ∧ 0 ∉ t ∧ (∀ d ∈ t, d ≤ (n + m) ^ 2) ∧
      (∑ d ∈ t, (1 : ℚ) / d) = ∑ d ∈ s, (1 : ℚ) / d := by
  have hn₀ : 0 < n := Nat.pos_of_ne_zero fun h ↦ h₀ (h ▸ hn)
  obtain ⟨u, hc, hu, hs⟩ := split_one hn₀ hm
  have hlt {i : ℕ} (hi : i ∈ s.erase n) : i < n :=
    lt_of_le_of_ne (hmax i (mem_erase.mp hi).2) (mem_erase.mp hi).1
  have hdis : Disjoint (s.erase n) u := disjoint_left.mpr fun _ h₁ h₂ ↦
    (not_lt_of_ge (hu _ h₂).1) (hlt h₁)
  refine ⟨s.erase n ∪ u, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdis, hc]
    have hs₁ := card_erase_add_one hn
    omega
  · intro h
    rcases mem_union.mp h with h | h
    · exact h₀ (mem_erase.mp h).2
    · exact (not_lt_of_ge (hu _ h).1) hn₀
  · intro d hd
    rcases mem_union.mp hd with hd | hd
    · exact (hlt hd).le.trans ((Nat.le_add_right n m).trans (Nat.le_self_pow (by decide) _))
    · exact (hu _ hd).2
  · rw [sum_union hdis, hs, sum_erase_add _ _ hn]

end MathlibExt.NumberTheory.DenseEgyptian
