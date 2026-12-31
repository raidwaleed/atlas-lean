/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-!
# Normalized first-letter polynomials

The shift affects just the first slot in the recurrence. Moving the split between
the prefix and the suffix gives a different first difference from the later ones.
The degree proof uses positivity of the coefficient at the proposed degree, not
any assertion about roots.
-/

open Finset Polynomial

noncomputable section

namespace MathlibExt

/-- For a fixed real shift `0 < q ≤ 1`, `firstLetter q n i` is entry `i` of row `n`,
with `1 ≤ i ≤ n`. The initial entry is one. In the next row only entry one uses
`X + C q`. Each later entry multiplies the preceding row's strict prefix by `X`
and adds the remaining suffix. Empty sums are zero. Returning zero outside the
one-based triangle is an implementation convention, not a claim about the sequence.
The formula also makes sense for other real shifts.

Source: ATLAS, *Normalized first-letter polynomials for a fixed shift*, both
recurrence equations. -/
@[expose] public def firstLetter (q : ℝ) : ℕ → ℕ → ℝ[X]
  | 0, _ => 0
  | 1, i => if i = 1 then 1 else 0
  | n + 2, i =>
    let p := firstLetter q (n + 1)
    if i = 1 then (X + C q) * p 1 + ∑ k ∈ Icc 2 (n + 1), p k
    else if 2 ≤ i ∧ i ≤ n + 2 then X * (∑ k ∈ Ico 1 i, p k) + ∑ k ∈ Icc i (n + 1), p k
    else 0

namespace firstLetter

variable (q : ℝ) {n i : ℕ}

/-- Row one has the single entry one, independently of the shift. -/
@[simp] public theorem initial : firstLetter q 1 1 = 1 := by
  simp [firstLetter]

/-- For every real shift and `n ≥ 1`, the first entry in row `n+1` takes the
first entry of row `n` with weight `X + C q` and all others with weight one. -/
public theorem first (hn : 1 ≤ n) :
    firstLetter q (n + 1) 1 = (X + C q) * firstLetter q n 1 +
      ∑ k ∈ Icc 2 n, firstLetter q n k := by
  cases n with
  | zero => omega
  | succ n => rw [firstLetter, ite_eq_left rfl]

/-- For every real shift and `2 ≤ i ≤ n+1`, the prefix stops before `i` and
only this prefix receives the weight `X`. In particular `n ≥ 1`. -/
public theorem later (hi : 2 ≤ i) (hin : i ≤ n + 1) :
    firstLetter q (n + 1) i = X * (∑ k ∈ Ico 1 i, firstLetter q n k) +
      ∑ k ∈ Icc i n, firstLetter q n k := by
  cases n with
  | zero => omega
  | succ n =>
    rw [firstLetter, ite_eq_right (show i ≠ 1 by omega), ite_eq_left ⟨hi, hin⟩]

/-- At the last position of row `n+1`, `n ≥ 1`, the suffix is empty, so the
entry is `X` times the entire preceding row sum for any real shift. -/
public theorem last (hn : 1 ≤ n) :
    firstLetter q (n + 1) (n + 1) = X * ∑ k ∈ Icc 1 n, firstLetter q n k := by
  rw [later q (by omega) le_rfl, Ico_add_one_right_eq_Icc,
    Icc_eq_empty_of_lt (Nat.lt_succ_self n), sum_empty, add_zero]

/-- For every real shift and `2 ≤ i ≤ n+1`, splitting row `n` at `i` writes
the next entry as the whole row sum plus `X - 1` times the strict prefix. -/
public theorem prefix_split (hi : 2 ≤ i) (hin : i ≤ n + 1) :
    firstLetter q (n + 1) i = (∑ k ∈ Icc 1 n, firstLetter q n k) +
      (X - 1) * ∑ k ∈ Ico 1 i, firstLetter q n k := by
  have h := sum_Ico_consecutive (firstLetter q n) (show 1 ≤ i by omega) hin
  rw [Ico_add_one_right_eq_Icc, Ico_add_one_right_eq_Icc] at h
  rw [later q hi hin, ← h]
  ring

/-- For every real shift and `n ≥ 1`, the second entry minus the first in row
`n+1` is minus the shift times the previous first entry. -/
public theorem second_sub_first (hn : 1 ≤ n) :
    firstLetter q (n + 1) 2 - firstLetter q (n + 1) 1 = -(C q * firstLetter q n 1) := by
  rw [later q le_rfl (by omega), first q hn, Nat.Ico_succ_singleton 1, sum_singleton]
  ring

/-- For every real shift, the difference from position `i` to `i+1` of row `n+1`
is `X - 1` times entry `i` of row `n` whenever `2 ≤ i ≤ n`. -/
public theorem adjacent (hi : 2 ≤ i) (hin : i ≤ n) :
    firstLetter q (n + 1) (i + 1) - firstLetter q (n + 1) i = (X - 1) * firstLetter q n i := by
  rw [prefix_split q (by omega) (Nat.succ_le_succ hin), prefix_split q hi (by omega),
    sum_Ico_succ_top (show 1 ≤ i by omega)]
  ring

-- The upper bound and a positive coefficient at exactly that index are preserved
-- together. A nonempty prefix retains positivity, while a suffix may be empty.
private def RowTerm (n : ℕ) (p : ℝ[X]) : Prop :=
  (∀ j, 0 ≤ p.coeff j) ∧ 0 < p.coeff n ∧ p.natDegree ≤ n

private theorem prefix_term {p : ℕ → ℝ[X]} {s : Finset ℕ} (hs : s.Nonempty)
    (h : ∀ i ∈ s, RowTerm n (p i)) : RowTerm n (∑ i ∈ s, p i) := by
  refine ⟨fun j => ?_, ?_, natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).2.2⟩
  · rw [finsetSum_coeff]
    exact sum_nonneg fun i hi => (h i hi).1 j
  · rw [finsetSum_coeff]
    exact sum_pos (fun i hi => (h i hi).2.1) hs

private theorem step {a : ℝ} (ha : 0 ≤ a) {p : ℝ[X]} (hp : RowTerm n p)
    {f : ℕ → ℝ[X]} {s : Finset ℕ} (hs : ∀ i ∈ s, RowTerm n (f i)) :
    RowTerm (n + 1) ((X + C a) * p + ∑ i ∈ s, f i) := by
  have htail (j) : 0 ≤ (∑ i ∈ s, f i).coeff j := by
    rw [finsetSum_coeff]
    exact sum_nonneg fun i hi => (hs i hi).1 j
  refine ⟨fun j => ?_, ?_, ?_⟩
  · rw [add_mul, coeff_add, coeff_add, coeff_C_mul]
    refine add_nonneg (add_nonneg ?_ (mul_nonneg ha (hp.1 j))) (htail j)
    cases j with
    | zero => rw [coeff_X_mul_zero]
    | succ j => rw [coeff_X_mul]; exact hp.1 j
  · rw [add_mul, coeff_add, coeff_add, coeff_X_mul, coeff_C_mul]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hp.2.1
      (mul_nonneg ha (hp.1 _))) (htail _)
  · apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans (by rw [natDegree_X_add_C]; have := hp.2.2; omega)
    · exact natDegree_sum_le_of_forall_le _ _ fun i hi => (hs i hi).2.2.trans (Nat.le_succ _)

private theorem row {q : ℝ} (hq : 0 ≤ q) (n : ℕ) (hi : 1 ≤ i) (hin : i ≤ n + 1) :
    RowTerm n (firstLetter q (n + 1) i) := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 1 := by omega
    rw [initial]
    refine ⟨fun j => ?_, by simp, by simp⟩
    rw [coeff_one]
    split <;> simp
  | succ n ih =>
    by_cases h : i = 1
    · subst i
      rw [first q (by omega)]
      apply step hq (ih le_rfl (by omega))
      intro j hj
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
      exact ih (by omega) hj₂
    · have hi₂ : 2 ≤ i := by omega
      have hp : RowTerm n (∑ j ∈ Ico 1 i, firstLetter q (n + 1) j) := by
        apply prefix_term ⟨1, mem_Ico.mpr ⟨le_rfl, hi₂⟩⟩
        intro j hj
        obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
        exact ih hj₁ (by omega)
      rw [later q hi₂ hin]
      have hs (j) (hj : j ∈ Icc i (n + 1)) : RowTerm n (firstLetter q (n + 1) j) :=
        ih (hi.trans (mem_Icc.mp hj).1) (mem_Icc.mp hj).2
      simpa only [map_zero, add_zero] using step (le_refl (0 : ℝ)) hp hs

/-- For `0 < q ≤ 1`, every position `1 ≤ i ≤ n` in row `n` has nonnegative
coefficients and strictly positive coefficient of `X^(n-1)`. In particular the
polynomial is nonzero and has degree exactly `n-1`, including at both endpoints.
The induction needs only `q ≥ 0`; the stated interval is the normalization domain. -/
public theorem row_properties {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (hi : 1 ≤ i) (hin : i ≤ n) :
    (∀ j, 0 ≤ (firstLetter q n i).coeff j) ∧ 0 < (firstLetter q n i).coeff (n - 1) ∧
      firstLetter q n i ≠ 0 ∧ (firstLetter q n i).natDegree = n - 1 := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨h, hp, hd⟩ := row hq.1.le n hi hin
    refine ⟨h, hp, ?_, natDegree_eq_of_le_of_coeff_ne_zero hd hp.ne'⟩
    intro he
    rw [he, coeff_zero] at hp
    exact lt_irrefl _ hp

end firstLetter

end MathlibExt

end
