/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BasicSemialgebraicSets
import MathlibExt.AlgebraicGeometry.SemialgebraicSets

/-!
# Tests of basic semialgebraic sets

The whole space and the empty set are basic semialgebraic, the closed half-line
$\{x \mid x_0 \le 0\}$ of the real line is basic semialgebraic, the specification determines
the collection, and every basic semialgebraic set is semialgebraic in the sense of
`TauCeti.IsSemialgebraic`.
-/

namespace MathlibExtTest.AlgebraicGeometry.BasicSemialgebraicSets

open MvPolynomial WantedExt.Dynamics.BasicSemialgebraicSetsWanted

-- The whole space is basic semialgebraic: take no polynomials.
example (n : ℕ) (hn : 1 ≤ n) : Set.univ ∈ (basicSemialgebraicSets n hn).1 :=
  ((basicSemialgebraicSets n hn).2 _).2
    ⟨0, 0, le_rfl, Fin.elim0, fun _ => by simp⟩

-- The empty set is basic semialgebraic: the constant polynomial `1` is never negative.
example (n : ℕ) (hn : 1 ≤ n) : ∅ ∈ (basicSemialgebraicSets n hn).1 :=
  ((basicSemialgebraicSets n hn).2 _).2
    ⟨1, 1, le_rfl, fun _ => 1, fun x =>
      ⟨fun h => h.elim, fun h => absurd (h.1 0 (by simp)) (by simp)⟩⟩

-- The closed half-line `x₀ ≤ 0` of the real line is basic semialgebraic, with one weak
-- inequality.
example : {x : Fin 1 → ℝ | x 0 ≤ 0} ∈ (basicSemialgebraicSets 1 le_rfl).1 :=
  ((basicSemialgebraicSets 1 le_rfl).2 _).2
    ⟨1, 0, zero_le_one, fun _ => X 0, fun x => by simp⟩

-- The specification determines the collection.
example (n : ℕ) (hn : 1 ≤ n) (C : type_of% (basicSemialgebraicSets n hn)) :
    C.1 = (basicSemialgebraicSets n hn).1 := by
  ext S
  rw [C.2 S, (basicSemialgebraicSets n hn).2 S]

-- Every basic semialgebraic set is semialgebraic.
example (n : ℕ) (hn : 1 ≤ n) (S : Set (Fin n → ℝ)) (hS : S ∈ (basicSemialgebraicSets n hn).1) :
    TauCeti.IsSemialgebraic S := by
  obtain ⟨m, ℓ, -, p, hp⟩ := ((basicSemialgebraicSets n hn).2 S).1 hS
  have hS' : S = (⋂ i : Fin m, {x | i.val < ℓ → eval x (p i) < 0}) ∩
      ⋂ j : Fin m, {x | ℓ ≤ j.val → eval x (p j) ≤ 0} := by
    ext x
    simp only [hp, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hS']
  refine TauCeti.IsSemialgebraic.inter (TauCeti.IsSemialgebraic.iInter fun i => ?_)
    (TauCeti.IsSemialgebraic.iInter fun j => ?_)
  · by_cases hi : i.val < ℓ
    · simpa [hi] using TauCeti.isSemialgebraic_eval_neg (p i)
    · simp [hi]
  · by_cases hj : ℓ ≤ j.val
    · simpa [hj] using TauCeti.isSemialgebraic_eval_nonpos (p j)
    · simp [hj]

end MathlibExtTest.AlgebraicGeometry.BasicSemialgebraicSets
