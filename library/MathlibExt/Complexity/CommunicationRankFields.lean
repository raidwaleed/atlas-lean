/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Matrix Protocol

/-- A matrix over a field, with finitely many rows and columns, has a square submatrix of order
equal to its rank whose determinant is nonzero. -/
private lemma exists_det_submatrix_rank_ne_zero {X Y K : Type*} [Finite X] [Fintype Y] [Field K]
    (A : Matrix X Y K) :
    ∃ (r : Fin A.rank → X) (c : Fin A.rank → Y), (A.submatrix r c).det ≠ 0 := by
  -- Choose a basis of the row space among the rows, then one of the column space of those rows.
  have hrow := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  rw [← rank_eq_finrank_span_row] at hrow
  obtain ⟨u, hu, -, hli⟩ := hrow
  choose r hr using hu
  obtain rfl : (A.submatrix r id).row = u := funext hr
  have hcol := Submodule.exists_fun_fin_finrank_span_eq K (Set.range (A.submatrix r id).col)
  rw [← rank_eq_finrank_span_cols, hli.rank_matrix, Fintype.card_fin] at hcol
  obtain ⟨v, hv, -, hlc⟩ := hcol
  choose c hc using hv
  obtain rfl : (A.submatrix r c).col = v := funext hc
  exact ⟨r, c, ((isUnit_iff_isUnit_det _).1 (linearIndependent_col_iff_isUnit.1 hlc)).ne_zero⟩

private lemma transfer {X Y : Type*} [Finite X] [Fintype Y] (Z : Matrix X Y ℤ)
    (K L : Type) [Field K] [Field L] (h : ∀ a : ℤ, (a : K) ≠ 0 → (a : L) ≠ 0) :
    (Z.map (Int.castRingHom K)).rank ≤ (Z.map (Int.castRingHom L)).rank := by
  obtain ⟨r, c, hdet⟩ := exists_det_submatrix_rank_ne_zero (Z.map (Int.castRingHom K))
  rw [← RingHom.map_det_submatrix] at hdet
  have hL : ((Z.map (Int.castRingHom L)).submatrix r c).det ≠ 0 := by
    rw [← RingHom.map_det_submatrix]
    exact h _ hdet
  simpa only [rank_of_det_ne_zero hL, Fintype.card_fin] using
    rank_submatrix_le (Z.map (Int.castRingHom L)) r c

private lemma castBool {X Y : Type*} (f : X → Y → Bool) (F : Type) [Field F] :
    (commMatrix ℤ f).map (Int.castRingHom F) = commMatrix F f := by
  ext x y; cases h : f x y <;> simp [commMatrix,Matrix.map_apply,h]

private lemma up {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y → Bool)
    (K L : Type) [Field K] [Field L] [CharZero L] :
    (commMatrix K f).rank ≤ (commMatrix L f).rank := by
  simpa only [castBool] using transfer (commMatrix ℤ f) K L
    (fun a h => Int.cast_ne_zero.mpr (fun eq => h (by simp [eq])))

/-- **Changing the field of a communication matrix.** Give a finite Boolean matrix the entries
zero and one in each of three fields. The rational and real ranks coincide; the rank over the
field of two elements cannot exceed their common value.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644) (not read; unverified).
The statement and proof here are this formalization’s own. -/
theorem communication_rank_fields {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y → Bool) :
    (commMatrix ℚ f).rank = (commMatrix ℝ f).rank ∧
      (commMatrix (ZMod 2) f).rank ≤ (commMatrix ℝ f).rank := by
  exact ⟨le_antisymm (up f ℚ ℝ) (up f ℝ ℚ),up f (ZMod 2) ℝ⟩

end MathlibExt.Computability.CommunicationComplexity
