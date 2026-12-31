/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PrivateAlleleScore

/-! **Exact checks for the signed Hamming score.** Four cases and four controls demonstrate
threshold crossing and two-round release. A second study checks that a one-allele terminal
step can succeed when the two-allele step overshoots. The numerical examples are derived here.

Source: The roadmap account of [F. Yu and Z. Ji, *Scalable privacy-preserving data sharing
methodology for genome-wide association studies: an application to iDASH healthcare privacy
protection challenge* (Propositions 2–3 and Corollary 4)][YuJi2014] (not read; unverified).
-/

open Domains.Biology.StatisticalGenetics.PrivateAlleleScore Cslib.Crypto.Privacy MeasureTheory

namespace DomainsTest.Biology.StatisticalGenetics.PrivateAlleleScore

private def extreme : CaseTable 4 := ⟨(4, 4), by decide⟩
private def mixed : CaseTable 4 := ⟨(3, 4), by decide⟩

private theorem significant_extreme : Significant 4 4 4 extreme := by
  norm_num [Significant, allelic, alleles, extreme]

private theorem insignificant_mixed : ¬Significant 4 4 4 mixed := by
  norm_num [Significant, allelic, alleles, mixed]

private theorem admissible : ∃ v : CaseTable 4, ¬Significant 4 4 4 v := ⟨mixed, insignificant_mixed⟩

private theorem edge : Change mixed extreme := by
  exact ⟨by decide, Or.inl (by decide)⟩

example : allelic 4 4 4 (alleles extreme) = 16 / 3 ∧ allelic 4 4 4 (alleles mixed) = 144 / 55 := by
  norm_num [allelic, alleles, mixed, extreme]

example : allelic 4 4 0 0 = 0 ∧ allelic 4 4 8 8 = 0 := by norm_num [allelic]

example : minusDistance 4 4 4 mixed = 1 ∧
    graphDistance (fun v ↦ ¬Significant 4 4 4 v) extreme = 1 ∧
    hammingScore 4 4 4 admissible mixed = -1 ∧ hammingScore 4 4 4 admissible extreme = 0 :=
  boundary_scores admissible edge insignificant_mixed significant_extreme

example : |hammingScore 4 4 4 admissible mixed - hammingScore 4 4 4 admissible extreme| ≤ 1 :=
  abs_score_sub_le admissible edge

private theorem first_at {P : ℕ → Prop} {k : ℕ} (hk : P k) (hprev : ∀ j < k, ¬P j) :
    firstHit P = (k : ℕ∞) := by
  classical
  have hex : ∃ j, P j := ⟨k, hk⟩
  rw [firstHit, dite_eq_left hex, (Nat.find_eq_iff hex).mpr ⟨hk, hprev⟩]

example : firstHit (fun k ↦ Significant 4 4 4 (down k mixed)) = 4 ∧
    firstHit (fun k ↦ Significant 4 4 4 (up k mixed)) = 1 := by
  constructor
  · apply first_at (k := 4)
    · norm_num [Significant, allelic, alleles, down, mixed]
    · intro j hj
      interval_cases j <;> norm_num [Significant, allelic, alleles, down, mixed]
  · apply first_at (k := 1)
    · norm_num [Significant, allelic, alleles, up, mixed]
    · intro j hj
      interval_cases j
      exact insignificant_mixed

example : min (firstHit fun k ↦ Significant 4 4 4 (down k mixed))
    (firstHit fun k ↦ Significant 4 4 4 (up k mixed)) = 1 := by
  rw [← minusDistance_eq_walks (by decide) (by decide) (by decide) ⟨extreme, significant_extreme⟩]
  exact (boundary_scores admissible edge insignificant_mixed significant_extreme).1

example : firstHit (fun k ↦ ¬Significant 4 4 4 ((inwardStep 4 4 4)^[k] extreme)) = 1 := by
  rw [← plusDistance_eq_walk (by decide) (by decide) (by decide)]
  exact (boundary_scores admissible edge insignificant_mixed significant_extreme).2.1

example : (caseColumn (fun j : Fin 4 ↦ if j = 0 then 1 else 0)) = mixed := by decide

example : DifferentiallyPrivate ReplaceOne
    (topK 4 (fun _ : Fin 3 ↦ 4) 4 1 2 (fun _ ↦ admissible)) 1 0 :=
  topK_private _ _ _ zero_le_one _ _

example (D : Fin 4 → Fin 3 → Fin 3) :
    IsProbabilityMeasure (topK 4 (fun _ : Fin 3 ↦ 4) 4 1 2 (fun _ ↦ admissible) D) :=
  topK_probability _ _ _ _ (by decide) _ _

-- In this study only the one-allele change from $x=6$ to $x=5$ can terminate in one step.
private def start : CaseTable 3 := ⟨(3, 3), by decide⟩
private def hit : CaseTable 3 := ⟨(2, 3), by decide⟩

example : allelic 3 7 13 (alleles start) = 60 / 133 ∧
    allelic 3 7 13 (alleles hit) = 80 / 189 ∧
    allelic 3 7 13 (alleles (down 1 start)) = 2420 / 1071 := by
  norm_num [allelic, alleles, down, start, hit]

example : inwardStep 7 13 (4 / 9) start = hit := by
  classical
  have hs : Significant 7 13 (4 / 9) start := by norm_num [Significant, allelic, alleles, start]
  have hi : ¬Significant 7 13 (4 / 9) hit := by norm_num [Significant, allelic, alleles, hit]
  have he : Change start hit := ⟨by decide, Or.inr (by decide)⟩
  have hh : ∃ v, Change start v ∧ ¬Significant 7 13 (4 / 9) v := ⟨hit, he, hi⟩
  have unique (v : CaseTable 3) (hv : ¬Significant 7 13 (4 / 9) v) : v = hit := by
    have ht := v.property
    have hb : alleles v ≤ 6 := by dsimp [alleles]; omega
    have hx : alleles v = 5 := by
      unfold Significant at hv
      generalize alleles v = x at *
      interval_cases x <;> norm_num [allelic] at *
    unfold alleles at hx
    apply Subtype.ext
    apply Prod.ext <;> dsimp [hit] <;> omega
  rw [inwardStep, ite_eq_left hs, dite_eq_left hh]
  exact unique _ hh.choose_spec.2

-- All allele counts are below this threshold, so the fallback is not distance to an empty set.
example : minusDistance 4 4 10 mixed = 2 := by
  have hnone : ¬∃ v : CaseTable 4, Significant 4 4 10 v := by
    rintro ⟨v, hv⟩
    have ht := v.property
    have hb : alleles v ≤ 8 := by dsimp [alleles]; omega
    unfold Significant at hv
    generalize alleles v = x at *
    interval_cases x <;> norm_num [allelic] at hv
  rw [minusDistance_of_empty hnone]
  rfl

end DomainsTest.Biology.StatisticalGenetics.PrivateAlleleScore
