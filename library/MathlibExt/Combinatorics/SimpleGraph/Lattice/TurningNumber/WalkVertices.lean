/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.DirectionWalk

/-!
# Vertices of closed lattice walks and a top corner

Basic facts about the vertices `pos d k` of a closed lattice walk with step directions
`d : Fin n → Fin 4`: the recursion `pos d (k + 1) = pos d k + stepOf (d k)` (also across the
wrap-around `n - 1 → 0`, using closedness), and the existence of a north-then-west corner at the
lexicographically largest vertex when the walk has no right turns.

## Main results

* `StatMech.Onsager.NoDoubleWind.pos_succ`, `StatMech.Onsager.NoDoubleWind.pos_pred`: the vertex
  recursion for a closed walk.
* `StatMech.Onsager.NoDoubleWind.lexmax_corner`: a closed walk without right turns has an index
  `M` where a north step is followed by a west step.
-/

@[expose] public section

namespace StatMech.Onsager.NoDoubleWind

open Finset
open StatMech.Onsager.BaseCase

variable {n : ℕ} [NeZero n]

/-- The walk starts at the origin. -/
theorem pos_zero (d : Fin n → Fin 4) : pos d 0 = 0 := by
  have h0 : (Finset.univ.filter (· < (0 : Fin n))) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro i _
    exact Fin.not_lt_zero i
  rw [pos, h0, Finset.sum_empty]

/-- Vertex recursion of a closed walk: the next vertex is the current one plus the current step
  (indices taken cyclically). -/
theorem pos_succ (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0) (k : Fin n) :
    pos d (k + 1) = pos d k + stepOf (d k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hprefix : insert k (univ.filter (· < k)) = univ.filter (· ≤ k) := by
    ext i
    simp only [mem_insert, mem_filter, mem_univ, true_and]
    exact le_iff_eq_or_lt.symm
  conv_rhs =>
    rw [pos, add_comm, ← sum_insert (f := fun i => stepOf (d i)) (by simp), hprefix]
  cases k using Fin.lastCases with
  | last =>
    rw [Fin.last_add_one, pos_zero, filter_true_of_mem (fun i _ => Fin.le_last i)]
    exact hclosed.symm
  | cast i =>
    rw [pos]
    refine Finset.sum_congr (filter_congr ?_) (fun _ _ => rfl)
    intro j _
    rw [Fin.lt_def, Fin.le_def, Fin.val_add_one, ite_eq_right (ne_of_lt i.castSucc_lt_last),
      Nat.lt_succ_iff]

/-- Vertex recursion of a closed walk read backwards from vertex `M`. -/
theorem pos_pred (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0) (M : Fin n) :
    pos d M = pos d (M - 1) + stepOf (d (M - 1)) := by
  have h := pos_succ d hclosed (M - 1)
  rwa [sub_add_cancel] at h

/-- The four lattice steps, case by case. -/
theorem stepOf_coords (w : Fin 4) :
    (w = 0 ∧ stepOf w = (1, 0)) ∨ (w = 1 ∧ stepOf w = (0, 1)) ∨
    (w = 2 ∧ stepOf w = (-1, 0)) ∨ (w = 3 ∧ stepOf w = (0, -1)) := by
  fin_cases w <;> simp [stepOf]

/-- A closed walk with only straight steps and left turns has a north step immediately followed by a
  west step (at its lexicographically largest vertex). -/
theorem lexmax_corner (d : Fin n → Fin 4)
    (hclosed : ∑ i, stepOf (d i) = 0)
    (hreflexfree : ∀ i : Fin n, d (i + 1) - d i = 0 ∨ d (i + 1) - d i = 1) :
    ∃ M : Fin n, d (M - 1) = 1 ∧ d M = 2 := by
  obtain ⟨M, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun k => toLex (pos d k))
    ⟨(0 : Fin n), Finset.mem_univ _⟩
  refine ⟨M, ?_⟩
  have hsucc := pos_succ d hclosed M
  have hpred := pos_pred d hclosed M
  -- No vertex lies one east or one north step beyond the lexicographically largest vertex.
  have hnotabove : ∀ (k : Fin n) (s : ℤ × ℤ), (s = (1, 0) ∨ s = (0, 1)) →
      pos d k ≠ pos d M + s := by
    intro k s hs hk
    have hlt : toLex (pos d M) < toLex (pos d k) := by
      rw [hk, Prod.Lex.lt_iff]; rcases hs with rfl | rfl <;> simp
    exact absurd (hmax k (Finset.mem_univ k)) (not_le.2 hlt)
  have hout : d M = 2 ∨ d M = 3 := by
    rcases stepOf_coords (d M) with ⟨-, hs⟩ | ⟨-, hs⟩ | ⟨he, -⟩ | ⟨he, -⟩
    · exact (hnotabove (M + 1) _ (Or.inl hs) hsucc).elim
    · exact (hnotabove (M + 1) _ (Or.inr hs) hsucc).elim
    · exact Or.inl he
    · exact Or.inr he
  have hin : d (M - 1) = 0 ∨ d (M - 1) = 1 := by
    rcases stepOf_coords (d (M - 1)) with ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, hs⟩ | ⟨-, hs⟩
    · exact Or.inl he
    · exact Or.inr he
    · apply (hnotabove (M - 1) _ (Or.inl rfl)).elim
      rw [hpred, hs]; ext <;> simp
    · apply (hnotabove (M - 1) _ (Or.inr rfl)).elim
      rw [hpred, hs]; ext <;> simp
  have hrf := hreflexfree (M - 1)
  rw [sub_add_cancel] at hrf
  rcases hin with hi | hi <;> rcases hout with ho | ho <;>
    rw [hi, ho] at hrf ⊢ <;> revert hrf <;> decide

end StatMech.Onsager.NoDoubleWind
