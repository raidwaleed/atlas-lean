/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import MathlibExt.Combinatorics.ContinuousTuranOpxDGridIsBigO

/-!
# Power saving for continuous Turán numbers

`exists_opxD_isBigO_rpow` proves a power saving for the continuous Turán number of every
finite pattern in Euclidean space, as a corollary of the bound `opxD_grid_isBigO` for grid
patterns: a finite pattern lies in the grid of its coordinate values.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Power saving for continuous Turán numbers of finite patterns in $\mathbb{R}^d$.** Let $d$
be a natural number and let $P \subseteq \mathbb{R}^d$ be finite. Then there is a real number
$\varepsilon > 0$ such that the $d$-dimensional continuous Turán number satisfies
$\mathrm{opx}(n, P, d) = O(n^{d - \varepsilon})$ as the natural number $n$ tends to infinity.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 5.14
(`integers-2024-A1-cor-5-14`). -/
public theorem exists_opxD_isBigO_rpow {d : ℕ} {P : Set (Fin d → ℝ)} (hP : P.Finite) :
    ∃ ε : ℝ, 0 < ε ∧
      (fun n : ℕ => opxD d n P) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) - ε))
    := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- In dimension `0` every nonempty set contains `P`, so every avoiding set is empty.
    have hz (n : ℕ) : opxD 0 n P = 0 := by
      refine le_antisymm ((opxD_le_iff le_rfl).2 fun S _ _ hfree => ?_) (opxD_nonneg _ _ _)
      rcases S.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
      · change (MeasureTheory.volume (∅ : Set (Fin 0 → ℝ))).toReal ≤ 0
        simp
      · refine (hfree ⟨fun _ => id, fun i => i.elim0, fun p _ => ?_⟩).elim
        have h : (fun i => (fun _ => id) i (p i) : Fin 0 → ℝ) = q := Subsingleton.elim _ _
        exact h ▸ hq
    refine ⟨1, one_pos, ?_⟩
    simp only [hz]
    exact Asymptotics.isBigO_zero _ _
  · -- `P` lies in the grid of its coordinate values, with `0` added so that no factor is empty.
    let X : Fin d → Finset ℝ := fun i => insert 0 (hP.toFinset.image fun p => p i)
    have hX (i : Fin d) : 0 < (X i).card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
    have hQP : ContainsPatternD (Set.univ.pi fun i => (X i : Set ℝ)) P := by
      refine ⟨fun _ => id, fun i p _ q _ _ => le_rfl, fun p hp => ?_⟩
      refine Set.mem_univ_pi.mpr fun i => ?_
      exact Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hP.mem_toFinset.mpr hp)))
    have hε : 0 < ((Finset.univ.sup fun i => (X i).card : ℕ) : ℝ) /
        ((∏ i, (X i).card : ℕ) : ℝ) := by
      have hsup := Finset.le_sup (f := fun i => (X i).card) (Finset.mem_univ ⟨0, hd⟩)
      exact div_pos (Nat.cast_pos.mpr ((hX _).trans_le hsup))
        (Nat.cast_pos.mpr (Finset.prod_pos fun i _ => hX i))
    refine ⟨_, hε, (Asymptotics.isBigO_of_le _ fun n => ?_).trans (opxD_grid_isBigO X)⟩
    rw [Real.norm_of_nonneg (opxD_nonneg _ _ _), Real.norm_of_nonneg (opxD_nonneg _ _ _)]
    exact opxD_mono_of_containsPatternD _ hQP

end

end MetaMathlibExt
