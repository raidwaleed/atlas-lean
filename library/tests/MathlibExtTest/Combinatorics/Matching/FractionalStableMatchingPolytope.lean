/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matching.FractionalStableMatchingPolytope

/-! # Two-couple markets and the fractional stable matching polytope

* In the crossing market `crossingProfile`, where each man $i$ ranks woman $i$ first and each
  woman ranks the other man first, the identity matching is stable, so its incidence matrix lies
  in the polytope.
* In the same crossing market the matrix with every entry $1/2$ lies in the polytope.
* In the market where everyone ranks participant $0$ of the other side first, the swap is
  unstable, so its incidence matrix is not in the polytope.
-/

namespace MetaMathlibExt.StableMatchingSequences

open Finset

-- Man `i` ranks woman `i` first; woman `0` ranks man `1` first and woman `1` ranks man `0`
-- first.
private def crossingProfile : PreferenceProfile 2 :=
  (fun i => if i = 1 then Equiv.swap 0 1 else Equiv.refl _,
   fun j => if j = 0 then Equiv.swap 0 1 else Equiv.refl _)

-- Everyone ranks participant `0` of the other side first.
private def sameTasteProfile : PreferenceProfile 2 :=
  (fun _ => Equiv.refl _, fun _ => Equiv.refl _)

example :
    (1 : Equiv.Perm (Fin 2)).permMatrix ℝ ∈ fractionalStableMatchingPolytope crossingProfile :=
  (permMatrix_mem_fractionalStableMatchingPolytope_iff _ _).2 (by
    rw [isStableMatching_iff]
    decide)

example : (fun _ _ => (1 / 2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ∈
    fractionalStableMatchingPolytope crossingProfile := by
  refine ⟨fun _ _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, fun p r => ?_⟩
  simp only [sum_filter, Fin.sum_univ_two]
  fin_cases p <;> fin_cases r <;>
    simp [crossingProfile, manRank, womanRank] <;> norm_num

example : (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ ∉
    fractionalStableMatchingPolytope sameTasteProfile := by
  rw [permMatrix_mem_fractionalStableMatchingPolytope_iff, isStableMatching_iff]
  decide

end MetaMathlibExt.StableMatchingSequences
