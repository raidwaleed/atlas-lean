/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.ApprovalCommitteeResolute

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

private lemma erase_inter_eq_inter_erase {C : Type*} [DecidableEq C]
    (W S : Finset C) (w : C) :
    W.erase w ∩ S = (W ∩ S).erase w := by
  ext x
  simp

private lemma harmonic_erase_diff {C : Type*} [DecidableEq C]
    (W S : Finset C) {w : C} (hw : w ∈ W) :
    harmonic (W ∩ S).card - harmonic (W.erase w ∩ S).card =
      if w ∈ S then (1 : ℚ) / (W ∩ S).card else 0 := by
  by_cases hS : w ∈ S
  · simp only [hS, ↓reduceIte]
    rw [erase_inter_eq_inter_erase]
    have hmem : w ∈ W ∩ S := Finset.mem_inter.mpr ⟨hw, hS⟩
    have hcard : (W ∩ S).card = ((W ∩ S).erase w).card + 1 :=
      (Finset.card_erase_add_one hmem).symm
    rw [hcard, harmonic_succ]
    simp [one_div]
  · simp only [hS, ↓reduceIte]
    rw [erase_inter_eq_inter_erase]
    have hnot : w ∉ W ∩ S := fun h => hS (Finset.mem_inter.mp h).2
    rw [Finset.erase_eq_of_notMem hnot, sub_self]

private lemma sum_harmonic_erase_diff {C : Type*} [DecidableEq C]
    (W S : Finset C) :
    (∑ w ∈ W, (harmonic (W ∩ S).card - harmonic (W.erase w ∩ S).card)) =
      if (S ∩ W).Nonempty then (1 : ℚ) else 0 := by
  have h1 :
      (∑ w ∈ W, (harmonic (W ∩ S).card - harmonic (W.erase w ∩ S).card)) =
        ∑ w ∈ W, if w ∈ S then (1 : ℚ) / (W ∩ S).card else 0 :=
    Finset.sum_congr rfl fun w hw => harmonic_erase_diff W S hw
  rw [h1, ← Finset.sum_filter]
  have hfilt : W.filter (fun w => w ∈ S) = W ∩ S := by
    ext x
    simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  by_cases hne : (S ∩ W).Nonempty
  · simp only [hne, ↓reduceIte]
    have hne' : (W ∩ S).Nonempty := by rwa [Finset.inter_comm]
    have hpos : (W ∩ S).card ≠ 0 := Finset.card_ne_zero.mpr hne'
    have hq : ((W ∩ S).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos
    field_simp [hq]
  · simp only [hne, ↓reduceIte]
    have hempty : W ∩ S = ∅ := by
      rw [Finset.inter_comm]
      exact Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

private lemma harmonic_insert_diff {C : Type*} [DecidableEq C]
    (W S : Finset C) {c : C} (hc : c ∉ W) :
    harmonic (insert c W ∩ S).card - harmonic (W ∩ S).card =
      if c ∈ S then (1 : ℚ) / ((S ∩ W).card + 1) else 0 := by
  by_cases hS : c ∈ S
  · simp only [hS, ↓reduceIte]
    have hins : insert c W ∩ S = insert c (W ∩ S) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxW, hxS⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxW, hxS⟩
      · rintro (rfl | ⟨hxW, hxS⟩)
        · exact ⟨Or.inl rfl, hS⟩
        · exact ⟨Or.inr hxW, hxS⟩
    have hnot : c ∉ W ∩ S := fun h => hc (Finset.mem_inter.mp h).1
    rw [hins, Finset.card_insert_of_notMem hnot, harmonic_succ, Finset.inter_comm W S]
    simp [one_div]
  · simp only [hS, ↓reduceIte]
    have hins : insert c W ∩ S = W ∩ S := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxW, hxS⟩
        · exact (hS hxS).elim
        · exact ⟨hxW, hxS⟩
      · rintro ⟨hxW, hxS⟩
        exact ⟨Or.inr hxW, hxS⟩
    rw [hins, sub_self]

/-- **Marginal contributions under proportional approval voting.** In a finite approval
election with ballots `A` and committee size `1 ≤ k ≤ |C|`, every committee `W` of size `k`
has total removal contribution equal to the number of voters approving at least one member
of `W`, which is at most the number of voters. Adding any candidate `c ∉ W` increases the
PAV score by the sum, over voters approving `c`, of `1 / (|A i ∩ W| + 1)`.

The score is the existing rational-valued `pavScore`, using harmonic numbers. The electorate
is the finite type `V`, so `n = Fintype.card V`; ballots may be empty.

Sources: H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh,
*Justified Representation in Approval-Based Committee Voting*, Social Choice and Welfare
48(2) (2017) 461–485, Theorem 6 and its proof, p. 471 (the removal contributions; also
arXiv:1407.8269v4, pp. 10–11); M. Lackner and P. Skowron, *Multi-Winner Voting with Approval
Preferences*, SpringerBriefs in Intelligent Systems (2023), Section 4.2, proof of Theorem 4.3
(the addition formula), arXiv:2007.01795v5, p. 61. -/
public theorem pavScore_marginal_contributions {V C : Type*} [Fintype V]
    [Fintype C] [DecidableEq C] (A : V → Finset C) (k : ℕ)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ Fintype.card C) (W : Finset C) (hW : W.card = k) :
    (∑ w ∈ W, (pavScore A W - pavScore A (W.erase w))) =
        ((Finset.univ.filter fun i => (A i ∩ W).Nonempty).card : ℚ) ∧
      (Finset.univ.filter fun i => (A i ∩ W).Nonempty).card ≤ Fintype.card V ∧
      ∀ c : C, c ∉ W →
        pavScore A (insert c W) - pavScore A W =
          ∑ i ∈ Finset.univ.filter (fun i => c ∈ A i),
            (1 : ℚ) / ((A i ∩ W).card + 1) := by
  have _ : 1 ≤ k ∧ k ≤ Fintype.card C ∧ W.card = k := ⟨hk_pos, hk_le, hW⟩
  refine ⟨?_, ?_, ?_⟩
  · calc
      (∑ w ∈ W, (pavScore A W - pavScore A (W.erase w)))
          = ∑ w ∈ W, ∑ i : V,
              (harmonic (W ∩ A i).card - harmonic (W.erase w ∩ A i).card) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            simp [pavScore, Finset.sum_sub_distrib]
      _ = ∑ i : V, ∑ w ∈ W,
              (harmonic (W ∩ A i).card - harmonic (W.erase w ∩ A i).card) :=
            Finset.sum_comm
      _ = ∑ i : V, if (A i ∩ W).Nonempty then (1 : ℚ) else 0 :=
            Finset.sum_congr rfl fun i _ => sum_harmonic_erase_diff W (A i)
      _ = ((Finset.univ.filter fun i => (A i ∩ W).Nonempty).card : ℚ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  · exact (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ
  · intro c hc
    calc
      pavScore A (insert c W) - pavScore A W
          = ∑ i : V, (harmonic (insert c W ∩ A i).card - harmonic (W ∩ A i).card) := by
            simp [pavScore, Finset.sum_sub_distrib]
      _ = ∑ i : V, if c ∈ A i then (1 : ℚ) / ((A i ∩ W).card + 1) else 0 :=
            Finset.sum_congr rfl fun i _ => harmonic_insert_diff W (A i) hc
      _ = ∑ i ∈ Finset.univ.filter (fun i => c ∈ A i),
            (1 : ℚ) / ((A i ∩ W).card + 1) := by
            rw [← Finset.sum_filter]

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
