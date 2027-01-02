/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

open Finset Polynomial

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

-- Choose the last coordinate first, leaving the unused weight for the others.
open Classical in
private noncomputable def vectors : ℕ → ℕ → Finset (ℕ → ℤ)
  | 0, _ => {0}
  | h + 1, s => (Icc (-(s : ℤ)) s).biUnion fun a =>
      (vectors h (s - a.natAbs)).image (fun v => Function.update v (h + 1) a)

private lemma vectors_spec {h s : ℕ} {v : ℕ → ℤ} (hv : v ∈ vectors h s) :
    (∀ i ∉ Icc 1 h, v i = 0) ∧ ∑ i ∈ Icc 1 h, (v i).natAbs ≤ s := by
  classical
  induction h generalizing s v with
  | zero =>
    simp only [vectors, mem_singleton] at hv
    simp [hv]
  | succ h ih =>
    rw [vectors, mem_biUnion] at hv
    obtain ⟨a, ha, hv⟩ := hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨hw0, hw1⟩ := ih hw
    have hint : Icc 1 (h + 1) = insert (h + 1) (Icc 1 h) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hint]
    constructor
    · intro i hi
      simp only [mem_insert, not_or] at hi
      rw [Function.update_of_ne hi.1, hw0 i hi.2]
    · rw [sum_insert (by simp), Function.update_self]
      have he (i) (hi : i ∈ Icc 1 h) : (Function.update w (h + 1) a i).natAbs = (w i).natAbs := by
        rw [Function.update_of_ne (show i ≠ h + 1 by have := (mem_Icc.mp hi).2; omega)]
      rw [sum_congr rfl he]
      obtain ⟨_, _⟩ := mem_Icc.mp ha
      omega

private lemma sum_signed (s : ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ Icc (-(s : ℤ)) s, f (s - a.natAbs) = f s + 2 * ∑ i ∈ range s, f i := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    have he : Icc (-((s + 1 : ℕ) : ℤ)) ((s + 1 : ℕ) : ℤ) =
        insert ((s + 1 : ℕ) : ℤ) (insert (-((s + 1 : ℕ) : ℤ)) (Icc (-(s : ℤ)) s)) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have hs (a : ℤ) (ha : a ∈ Icc (-(s : ℤ)) s) :
        f (s + 1 - a.natAbs) = f (s - a.natAbs + 1) := by
      obtain ⟨_, _⟩ := mem_Icc.mp ha
      congr 1
      omega
    rw [he, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), sum_congr rfl hs, ih (fun i => f (i + 1)),
      sum_range_succ' f]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, Nat.sub_self]
    omega

private lemma card_step (h s : ℕ) :
    (vectors (h + 1) s).card = (vectors h s).card + 2 * ∑ i ∈ range s, (vectors h i).card := by
  classical
  let block (a : ℤ) :=
    (vectors h (s - a.natAbs)).image (fun v => Function.update v (h + 1) a)
  have last {a : ℤ} {v : ℕ → ℤ} (hv : v ∈ block a) : v (h + 1) = a := by
    obtain ⟨w, _, rfl⟩ := mem_image.mp hv
    exact Function.update_self _ _ _
  have hdis : Set.PairwiseDisjoint (↑(Icc (-(s : ℤ)) s) : Set ℤ) block := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun _ h₁ h₂ => hne ((last h₁).symm.trans (last h₂))
  have card (a : ℤ) : (block a).card = (vectors h (s - a.natAbs)).card := by
    apply card_image_iff.mpr
    intro u hu v hv he
    funext i
    by_cases hi : i = h + 1
    · subst i
      rw [(vectors_spec hu).1 _ (by simp), (vectors_spec hv).1 _ (by simp)]
    · simpa only [Function.update_of_ne hi] using congrFun he i
  change ((Icc (-(s : ℤ)) s).biUnion block).card = _
  rw [card_biUnion hdis, ← sum_signed s (fun i => (vectors h i).card)]
  exact sum_congr rfl fun a _ => card a

-- Retaining just the contributions of at most two nonzero coordinates suffices.
private lemma card_lower (h s : ℕ) :
    1 + 2 * s * h + s * (s - 1) * h * (h - 1) ≤ (vectors h s).card := by
  induction h generalizing s with
  | zero => simp [vectors]
  | succ h ih =>
    have hsum : ∑ i ∈ range s, (1 + 2 * i * h) ≤ ∑ i ∈ range s, (vectors h i).card :=
      sum_le_sum fun i _ => (Nat.le_add_right _ _).trans (ih i)
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, ← sum_mul, ← mul_sum,
      mul_comm 2 (∑ i ∈ range s, i), sum_range_id_mul_two] at hsum
    rw [card_step]
    refine le_trans ?_ (Nat.add_le_add (ih s) (Nat.mul_le_mul_left 2 hsum))
    apply le_of_eq
    cases h <;> simp
    ring

public lemma packed_relation {l h s : ℕ} (hl : 0 < l) (ω : ℕ → ℂ)
    (hω : ∀ i ∈ Icc 1 h, ω i ^ l = 1)
    (hcard : l < 1 + 2 * s * h + s * (s - 1) * h * (h - 1)) :
    ∃ a : ℕ → ℤ, (∃ i ∈ Icc 1 h, a i ≠ 0) ∧ (∑ i ∈ Icc 1 h, (a i).natAbs) ≤ 2 * s ∧
      ∏ i ∈ Icc 1 h, ω i ^ a i = 1 := by
  let f (v : ℕ → ℤ) := ∏ i ∈ Icc 1 h, ω i ^ v i
  have hmem : Set.MapsTo f (vectors h s) (nthRootsFinset l (1 : ℂ)) := by
    intro v _
    apply (mem_nthRootsFinset hl _).mpr
    rw [show f v = _ from rfl, ← prod_pow]
    apply prod_eq_one
    intro i hi
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω i hi, one_zpow]
  have hc := (Complex.isPrimitiveRoot_exp l hl.ne').card_nthRootsFinset.trans_lt
    (hcard.trans_le (card_lower h s))
  obtain ⟨u, hu, v, hv, huv, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hmem
  obtain ⟨hu0, hu1⟩ := vectors_spec hu
  obtain ⟨hv0, hv1⟩ := vectors_spec hv
  refine ⟨fun i => u i - v i, ?_, ?_, ?_⟩
  · by_contra! hn
    apply huv
    funext i
    by_cases hi : i ∈ Icc 1 h
    · exact sub_eq_zero.mp (hn i hi)
    · rw [hu0 i hi, hv0 i hi]
  · refine (sum_le_sum fun i _ => Int.natAbs_sub_le (u i) (v i)).trans ?_
    rw [sum_add_distrib, two_mul]
    exact Nat.add_le_add hu1 hv1
  · have hn (i) (hi : i ∈ Icc 1 h) : ω i ≠ 0 := by
      intro heq
      have hi' := hω i hi
      rw [heq, zero_pow hl.ne'] at hi'
      exact zero_ne_one hi'
    rw [prod_congr rfl (fun i hi => zpow_sub₀ (hn i hi) (u i) (v i)), prod_div_distrib]
    change f u / f v = 1
    rw [he, div_self (prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hn i hi))]

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
