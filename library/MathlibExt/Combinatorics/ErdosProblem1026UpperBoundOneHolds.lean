/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Combinatorics.ErdosProblem1026Defs
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # Upper bound in Erdős Problem 1026

This module uses the shared monotonic subsequence sums and admissible constants, and proves that
one is an upper bound using decreasing blocks of increasing, nearly equal positive values.

Source: Erdos Problems #1026, https://www.erdosproblems.com/1026; J. Tidor, V. Wang, B. Yang,
1-color-avoiding paths, special tournaments, and incidence geometry (2016),
https://arxiv.org/abs/1608.04153; formal-conjectures erdos_1026 and variants,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1026`.
-/

@[expose] public section

open Filter

namespace MathlibExt.Combinatorics.ErdosProblem1026Wanted

private noncomputable def blockValue (k : ℕ) (a : ℝ) (i : Fin (k ^ 2)) : ℝ :=
  1 + a * ((k : ℝ) ^ 2 - k * (i.val / k : ℕ) + (i.val % k : ℕ))

private theorem coordinates_lt (k : ℕ) (hk : 0 < k) (i : Fin (k ^ 2)) :
    i.val / k < k ∧ i.val % k < k := by
  exact ⟨(Nat.div_lt_iff_lt_mul hk).2 (by simpa [pow_two] using i.isLt),
    Nat.mod_lt _ hk⟩

private theorem blockValue_bounds (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 0 ≤ a)
    (i : Fin (k ^ 2)) : 1 ≤ blockValue k a i ∧
      blockValue k a i ≤ 1 + 2 * a * (k : ℝ) ^ 2 := by
  obtain ⟨hq, hr⟩ := coordinates_lt k hk i
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  dsimp [blockValue]
  constructor
  · refine le_add_of_nonneg_right (mul_nonneg ha ?_)
    nlinarith [(Nat.cast_lt (α := ℝ)).mpr hq, Nat.cast_nonneg (α := ℝ) (i.val % k)]
  · rw [mul_comm (2 : ℝ) a, mul_assoc a]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ ha) _
    nlinarith [(Nat.cast_lt (α := ℝ)).mpr hr, Nat.cast_nonneg (α := ℝ) (i.val / k)]

/-- For `0 < k`, `0 < a` and `i < j` in `Fin (k ^ 2)`, equal quotients by `k` give increasing
remainders and block values; otherwise the quotient increases and the block value decreases. -/
private theorem blockValue_order {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a)
    {i j : Fin (k ^ 2)} (hij : i < j) :
    (i.val / k = j.val / k ∧ i.val % k < j.val % k ∧ blockValue k a i < blockValue k a j) ∨
      (i.val / k < j.val / k ∧ blockValue k a j < blockValue k a i) := by
  dsimp [blockValue]
  have h : i.val < j.val := hij
  rcases (Nat.div_le_div_right (c := k) h.le).eq_or_lt with hq | hq
  · rw [← Nat.mod_add_div i.val k, ← Nat.mod_add_div j.val k, hq] at h
    have hr := Nat.add_lt_add_iff_right.mp h
    refine Or.inl ⟨hq, hr, add_lt_add_right (mul_lt_mul_of_pos_left ?_ ha) _⟩
    rw [hq]
    exact add_lt_add_right (Nat.cast_lt.mpr hr) _
  · refine Or.inr ⟨hq, add_lt_add_right (mul_lt_mul_of_pos_left ?_ ha) _⟩
    have hgap := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at hgap
    have hstep : (k : ℝ) * (i.val / k : ℕ) + (j.val % k : ℕ) < k * (j.val / k : ℕ) := by
      exact_mod_cast (add_lt_add_right (Nat.mod_lt j.val hk) _).trans_le hgap
    linarith [Nat.cast_nonneg (α := ℝ) (i.val % k)]

private theorem blockValue_injective (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 0 < a) :
    Function.Injective (blockValue k a) := by
  have hne {i j : Fin (k ^ 2)} (hij : i < j) : blockValue k a i ≠ blockValue k a j :=
    (blockValue_order hk ha hij).elim (fun h ↦ h.2.2.ne) (fun h ↦ h.2.ne')
  intro i j he
  by_contra hij
  exact (lt_or_gt_of_ne hij).elim (fun h ↦ hne h he) (fun h ↦ hne h he.symm)

private theorem selection_card_le (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 0 < a)
    (I : Finset (Fin (k ^ 2)))
    (hI : MonotoneOn (blockValue k a) ↑I ∨ AntitoneOn (blockValue k a) ↑I) :
    I.card ≤ k := by
  have bound (f : Fin (k ^ 2) → Fin k) (hf : StrictMonoOn f ↑I) : I.card ≤ k := by
    simpa only [Finset.card_image_of_injOn hf.injOn] using card_finset_fin_le (I.image f)
  rcases hI with hI | hI
  · refine bound (fun i ↦ ⟨i.val % k, (coordinates_lt k hk i).2⟩) ?_
    intro i hi j hj hij
    rcases blockValue_order hk ha hij with ⟨_, hr, _⟩ | ⟨_, hlt⟩
    · exact hr
    · exact (hlt.not_ge (hI hi hj hij.le)).elim
  · refine bound (fun i ↦ ⟨i.val / k, (coordinates_lt k hk i).1⟩) ?_
    intro i hi j hj hij
    rcases blockValue_order hk ha hij with ⟨_, _, hlt⟩ | ⟨hq, _⟩
    · exact (hlt.not_ge (hI hi hj hij.le)).elim
    · exact hq

/-- **Upper Bound One holds.** Sources:
- Erdos Problems #1026, https://www.erdosproblems.com/1026; J. Tidor, V. Wang, B. Yang, 1-color-avoiding paths, special tournaments, and incidence geometry (2016), https://arxiv.org/abs/1608.04153; formal-conjectures erdos_1026 and variants, https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean. Moved from `OpenConjectures/Combinatorics/ErdosProblem1026`.
-/
public theorem upperBoundOne_holds : upperBoundOne := by
  classical
  change ∀ c ∈ admissibleConstants, c ≤ 1
  intro c hc
  by_contra hcle
  have hc₁ : 1 < c := lt_of_not_ge hcle
  have hε : 0 < (c - 1) / 4 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc ((c - 1) / 4) hε)
  let k := N + 1
  have hk : 0 < k := Nat.succ_pos N
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := hk₀.ne'
  let a := (c - 1) / (8 * (k : ℝ) ^ 2)
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  have hNk : N ≤ k ^ 2 := by dsimp [k]; nlinarith
  obtain ⟨S, hS, hlow⟩ := hN (k ^ 2) hNk (blockValue k a)
    (blockValue_injective k hk a ha)
    (fun i ↦ lt_of_lt_of_le (by norm_num) (blockValue_bounds k hk a ha.le i).1)
  obtain ⟨I, hI, rfl⟩ := hS
  have hcard : (I.card : ℝ) ≤ k := by
    exact_mod_cast selection_card_le k hk a ha I hI
  have htotal : (k : ℝ) ^ 2 ≤ ∑ i, blockValue k a i := by
    calc
      (k : ℝ) ^ 2 = ∑ _i : Fin (k ^ 2), (1 : ℝ) := by simp
      _ ≤ ∑ i, blockValue k a i :=
        Finset.sum_le_sum (fun i _ ↦ (blockValue_bounds k hk a ha.le i).1)
  have hupper : (∑ i ∈ I, blockValue k a i) ≤
      k * (1 + 2 * a * (k : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ _i ∈ I, (1 + 2 * a * (k : ℝ) ^ 2) :=
        Finset.sum_le_sum (fun i _ ↦ (blockValue_bounds k hk a ha.le i).2)
      _ = I.card * (1 + 2 * a * (k : ℝ) ^ 2) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * (1 + 2 * a * (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsqrt : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = k := by
    rw [Nat.cast_pow]
    exact Real.sqrt_sq hk₀.le
  rw [hsqrt] at hlow
  have hcoef : 0 ≤ (c - (c - 1) / 4) / (k : ℝ) :=
    div_nonneg (by linarith) hk₀.le
  have hmul := mul_le_mul_of_nonneg_left htotal hcoef
  have hcancel : (c - (c - 1) / 4) / (k : ℝ) * (k : ℝ) ^ 2 =
      (c - (c - 1) / 4) * k := by field_simp
  rw [hcancel] at hmul
  have haeq : 2 * a * (k : ℝ) ^ 2 = (c - 1) / 4 := by
    dsimp [a]
    field_simp; ring
  rw [haeq] at hupper
  have hgap : k * (1 + (c - 1) / 4) < (c - (c - 1) / 4) * k := by
    nlinarith
  exact (not_le_of_gt hgap) ((hmul.trans hlow).trans hupper)

end MathlibExt.Combinatorics.ErdosProblem1026Wanted
