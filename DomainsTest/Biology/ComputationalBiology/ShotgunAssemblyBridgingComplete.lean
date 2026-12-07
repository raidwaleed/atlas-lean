/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingComplete

/-!
# Tests for `Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingComplete`

Nonzero positive tests for both `exists_confusable_of_unbridged_interleaved` and
`exists_confusable_of_unbridged_tripleRepeat` at read length `L = 3 > |A| + 1 = 2` (genuinely
above the critical length), plus a genuinely checked negative boundary test showing that when
bridging occurs (with all other hypotheses satisfied), no distinct confusable sequence exists.
-/

namespace DomainsTest.Biology.ComputationalBiology.ShotgunAssemblyBridgingComplete

open Cslib.Bioinformatics.Indexing.MaximalRepeats
open Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (lmer)
open WantedExt.Biology.ComputationalBiology.ShotgunAssemblyBridgingWanted

/-- Nonzero positive test for `exists_confusable_of_unbridged_interleaved` at `L = 3 > |A| + 1`:
on `s = [9, 0, 2, 1, 3, 0, 4, 1, 5]` with `A = [0]` at `1, 5`, `B = [1]` at `3, 7`, and
unbridged reads `T = [1, 3, 5]`, there is a distinct length-9 sequence carrying the exact same
3 nonempty reads `[[0, 2, 1], [1, 3, 0], [0, 4, 1]]`. -/
example :
    let s : List ℕ := [9, 0, 2, 1, 3, 0, 4, 1, 5]
    ∃ s' : List ℕ, s' ≠ s ∧ s'.length = 9 ∧
      ∃ T' : List ℕ, T'.length = 3 ∧ (∀ t' ∈ T', t' + 3 ≤ s'.length) ∧
        T'.map (fun t => lmer 3 s' t) = [[0, 2, 1], [1, 3, 0], [0, 4, 1]] := by
  intro s
  let T : List ℕ := [1, 3, 5]
  have hT : ∀ t ∈ T, t + 3 ≤ s.length := by decide
  have hpair : IsInterleavedRepeatPair s [0] [1] 1 3 5 7 := by decide
  have hb₁ : ¬ IsBridged 3 T 1 1 := by decide
  have hb₃ : ¬ IsBridged 3 T 5 1 := by decide
  have hb₂ : ¬ IsBridged 3 T 3 1 := by decide
  have hb₄ : ¬ IsBridged 3 T 7 1 := by decide
  obtain ⟨s', hne, hlen, T', hTlen, hTbd, hmap⟩ :=
    exists_confusable_of_unbridged_interleaved T (by decide) hT (by decide) (by decide)
      hpair hb₁ hb₃ hb₂ hb₄
  have hreads : T.map (fun t => lmer 3 s t) = [[0, 2, 1], [1, 3, 0], [0, 4, 1]] := by decide
  exact ⟨s', hne, hlen, T', hTlen, hTbd, hmap.trans hreads⟩

/-- Nonzero positive test for `exists_confusable_of_unbridged_tripleRepeat` at `L = 3 > |A| + 1`:
on `s = [9, 0, 2, 0, 3, 0, 4]` with `A = [0]` at `1, 3, 5` and unbridged reads `T = [1, 3]`,
there is a distinct length-7 sequence carrying the exact same 2 nonempty reads
`[[0, 2, 0], [0, 3, 0]]`. -/
example :
    let s : List ℕ := [9, 0, 2, 0, 3, 0, 4]
    ∃ s' : List ℕ, s' ≠ s ∧ s'.length = 7 ∧
      ∃ T' : List ℕ, T'.length = 2 ∧ (∀ t' ∈ T', t' + 3 ≤ s'.length) ∧
        T'.map (fun t => lmer 3 s' t) = [[0, 2, 0], [0, 3, 0]] := by
  intro s
  let T : List ℕ := [1, 3]
  have hT : ∀ t ∈ T, t + 3 ≤ s.length := by decide
  have htr : IsTripleRepeat s [0] 1 3 5 := by decide
  have hr : rightChar s [0] 1 ≠ rightChar s [0] 3 := by decide
  have hb₁ : ¬ IsBridged 3 T 1 1 := by decide
  have hb₂ : ¬ IsBridged 3 T 3 1 := by decide
  have hb₃ : ¬ IsBridged 3 T 5 1 := by decide
  obtain ⟨s', hne, hlen, T', hTlen, hTbd, hmap⟩ :=
    exists_confusable_of_unbridged_tripleRepeat T (by decide) hT (by decide)
      htr hr hb₁ hb₂ hb₃
  have hreads : T.map (fun t => lmer 3 s t) = [[0, 2, 0], [0, 3, 0]] := by decide
  exact ⟨s', hne, hlen, T', hTlen, hTbd, hmap.trans hreads⟩

/-- Negative boundary test: on the same triple-repeat sequence `s = [9, 0, 2, 0, 3, 0, 4]` with
`L = 7` and `T = [0]`, all other hypotheses of `exists_confusable_of_unbridged_tripleRepeat`
hold (`2 ≤ 7`, `∀ t ∈ T, t + 7 ≤ s.length`, `A ≠ []`, `IsTripleRepeat s [0] 1 3 5`,
`rightChar s [0] 1 ≠ rightChar s [0] 3`), only the unbridged hypotheses fail (the read bridges
all three copies), and no distinct confusable sequence exists. -/
example :
    let s : List ℕ := [9, 0, 2, 0, 3, 0, 4]
    let T : List ℕ := [0]
    (∀ t ∈ T, t + 7 ≤ s.length) ∧
      IsTripleRepeat s [0] 1 3 5 ∧
      rightChar s [0] 1 ≠ rightChar s [0] 3 ∧
      IsBridged 7 T 1 1 ∧
      ¬ ∃ s' : List ℕ, s' ≠ s ∧ s'.length = s.length ∧
          ∃ T' : List ℕ, T'.length = T.length ∧ (∀ t' ∈ T', t' + 7 ≤ s'.length) ∧
            T'.map (fun t => lmer 7 s' t) = T.map (fun t => lmer 7 s t) := by
  intro s T
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨s', hne, hlen, T', hTlen, hTbd, hmap⟩
  cases T' with
  | nil => simp [T] at hTlen
  | cons t' rest =>
    cases rest with
    | cons _ _ => simp [T] at hTlen
    | nil =>
      have ht' : t' + 7 ≤ s'.length := hTbd t' List.mem_cons_self
      have ht0 : t' = 0 := by simp [s] at hlen; omega
      subst ht0
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, T] at hmap
      unfold lmer at hmap
      simp only [List.drop_zero] at hmap
      rw [List.take_of_length_le (by simp [s] at hlen; omega),
        List.take_of_length_le (by simp [s])] at hmap
      exact hne hmap

end DomainsTest.Biology.ComputationalBiology.ShotgunAssemblyBridgingComplete
