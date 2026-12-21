/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Domains.Biology.CancerGenomics.ConnectedKSetLogRankMaxKSetLogRankNpHard

/-! # Tests for max k-set log-rank NP-hardness -/

open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyIsEmpty)
open Domains.Biology.CancerGenomics.ConnectedKSetLogRank
open WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted

example (L : DecisionProblem) (hL : L ∈ NP) : PolyManyOneRed L maxKSetLogRankDec :=
  maxKSetLogRank_npHard L hL

example : ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
    maxKSetLogRankDec (reduce []) = true ∧ maxKSetLogRankDec (reduce [true]) = false := by
  obtain ⟨reduce, htime, hagrees⟩ :=
    maxKSetLogRank_npHard List.isEmpty (P_subset_NP polyIsEmpty)
  exact ⟨reduce, htime, (hagrees []).symm, (hagrees [true]).symm⟩

open MetaMathlibExt.BitstringEncoding

private abbrev twoPatients (denom : ℕ) : KSetInstance :=
  ([true, false], [[true, false]], 1, false, 1, denom)

private theorem twoPatients_score (d : ℕ) :
    score (twoPatients d).mutation (twoPatients d).censoring {0} = 1 / 2 := by
  let x : Fin 2 → Bool := coverage (twoPatients d).mutation {0}
  have hx : x 0 = true := rfl
  have hc₀ : (twoPatients d).censoring 0 = true := rfl
  have hc₁ : (twoPatients d).censoring 1 = false := rfl
  have hn : mutatedCount x = 1 := rfl
  have hb : mutatedBefore x 0 = 0 := rfl
  have hv : logRank x (twoPatients d).censoring = 1 / 2 := by
    rw [logRank, Fin.sum_univ_two]
    norm_num [hc₀, hc₁, hx, hn, hb]
  change logRank x _ / Real.sqrt ((mutatedCount x : ℝ) * (2 - mutatedCount x)) = _
  rw [hv, hn]
  norm_num

example : maxKSetLogRankDec (bitEncode (twoPatients 2)) = true := by
  rw [maxKSetLogRankDec_bitEncode]
  refine ⟨by simp [KSetInstance.WellFormed], ⟨{0}, rfl, ?_⟩⟩
  rw [twoPatients_score]
  norm_num [twoPatients, KSetInstance.threshold]

example : maxKSetLogRankDec (bitEncode (twoPatients 1)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_, S, hS, hscore⟩ := (maxKSetLogRankDec_bitEncode _).mp h
  obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hS
  have hg : g = 0 := by
    apply Fin.ext
    have hlt := g.isLt
    change g.val < 1 at hlt
    change g.val = 0
    omega
  subst g
  rw [twoPatients_score] at hscore
  norm_num [twoPatients, KSetInstance.threshold] at hscore

example : maxKSetLogRankDec (bitEncode (twoPatients 0)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hform := ((maxKSetLogRankDec_bitEncode _).mp h).1.2
  exact (Nat.lt_irrefl 0) hform

example : maxKSetLogRankDec [] = false := rfl
