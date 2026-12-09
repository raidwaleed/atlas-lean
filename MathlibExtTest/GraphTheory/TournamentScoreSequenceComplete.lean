/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.TournamentScoreSequenceComplete

import Mathlib.Tactic.NormNum

open MathlibExt.GraphTheory.TournamentScoreSequenceWanted

/-! ### Positive nonzero test at `d = 0`: `G_0(X) = (1 - X)⁻¹` -/

example :
    PowerSeries.mk (fun n => (tournamentCount n 0 : ℚ) / n.factorial) =
      (1 - PowerSeries.X)⁻¹ := by
  have h := tournament_egf 0
  let p0 : Nat.Partition 0 := ⟨0, fun {a} ha => by simp at ha, rfl⟩
  have huniv : (Finset.univ : Finset (Nat.Partition 0)) = {p0} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Nat.Partition.ext
    have h0 : p.parts.sum = 0 := p.parts_sum
    have hparts : p.parts = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro a ha
      have hpos : 0 < a := p.parts_pos ha
      have hle : a ≤ p.parts.sum := Multiset.le_sum_of_mem ha
      omega
    exact hparts
  rw [huniv, Finset.sum_singleton] at h
  simpa [p0] using h

/-! ### Positive nonzero test at `d = 1`: `G_1(X) = (1 - X)⁻² * A_1(X)` -/

example :
    PowerSeries.mk (fun n => (tournamentCount n 1 : ℚ) / n.factorial) =
      (1 - PowerSeries.X)⁻¹ ^ 2 * atomicGenerator 1 := by
  have h := tournament_egf 1
  let p1 : Nat.Partition 1 := ⟨{1}, fun {a} ha => by simp at ha; omega, by simp⟩
  have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {p1} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Nat.Partition.ext
    have hsum : p.parts.sum = 1 := p.parts_sum
    have hne : p.parts ≠ 0 := by intro h0; rw [h0] at hsum; simp at hsum
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have ha_pos : 0 < a := p.parts_pos ha
    have ha_le : a ≤ 1 := hsum ▸ Multiset.le_sum_of_mem ha
    have ha1 : a = 1 := by omega
    subst ha1
    have herase : (p.parts.erase 1).sum = 0 := by
      have h1 := Multiset.cons_erase ha
      have h2 := congr_arg Multiset.sum h1
      simp only [Multiset.sum_cons, hsum] at h2
      omega
    have herase0 : p.parts.erase 1 = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro b hb
      have hb_pos : 0 < b := p.parts_pos (Multiset.mem_of_mem_erase hb)
      have hb_le : b ≤ (p.parts.erase 1).sum := Multiset.le_sum_of_mem hb
      omega
    have hparts := Multiset.cons_erase ha
    rw [herase0] at hparts
    exact hparts.symm
  rw [huniv, Finset.sum_singleton] at h
  simpa [p1] using h

/-! ### Negative boundary test: omitting the `1 +` in `(1 - X)⁻¹ ^ (1 + p.parts.card)` fails -/

example :
    PowerSeries.mk (fun n => (tournamentCount n 0 : ℚ) / n.factorial) ≠
      ∑ p : Nat.Partition 0,
        ((p.parts.card.factorial : ℚ) /
            ∏ i ∈ p.parts.toFinset, ((p.parts.count i).factorial : ℚ)) •
          ((1 - PowerSeries.X)⁻¹ ^ p.parts.card *
            (p.parts.map atomicGenerator).prod) := by
  intro heq
  have h1 := congr_arg (PowerSeries.coeff 1) heq
  let p0 : Nat.Partition 0 := ⟨0, fun {a} ha => by simp at ha, rfl⟩
  have huniv : (Finset.univ : Finset (Nat.Partition 0)) = {p0} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Nat.Partition.ext
    have h0 : p.parts.sum = 0 := p.parts_sum
    have hparts : p.parts = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro a ha
      have hpos : 0 < a := p.parts_pos ha
      have hle : a ≤ p.parts.sum := Multiset.le_sum_of_mem ha
      omega
    exact hparts
  rw [huniv, Finset.sum_singleton] at h1
  have ht1 : tournamentCount 1 0 = 1 := by decide +kernel
  simp only [PowerSeries.coeff_mk, ht1, Nat.cast_one, Nat.factorial_one, div_one, p0,
    Multiset.card_zero, Nat.factorial_zero, Multiset.toFinset_zero, Finset.prod_empty,
    one_smul, pow_zero, Multiset.map_zero, Multiset.prod_zero, mul_one,
    PowerSeries.coeff_one] at h1
  norm_num at h1
