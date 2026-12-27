/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics.GoodCodes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# From one apart pair to all pairs

For at least one leaf, a prescribed pair stays apart when new marks are inserted. The
insertion multiplier is exactly the ratio of successive total counts, so a union bound
suffices for fixed arity.
-/

@[expose] public noncomputable section
namespace Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
open FewReticulationNetworkCounts Finset

/-- The total number of regular codes on `2ℓ + r - 1` labels with `r` marks. -/
def totalCodes (ℓ r : ℕ) := Nat.card (Code (Fin (2 * ℓ + r - 1)) (Fin r))

/-- Twice the one-reticulation normal count on `2ℓ + 1` labels. -/
def pairLower (ℓ : ℕ) := vertexLabelledNormalCount 1 (2 * ℓ + 1) * 2

/-- The regular codes with some comparable pair or some pair with equal parents. -/
abbrev Bad (V I : Type) := {c : Code V I // ¬ Good c}

variable {I : Type} [Fintype I] {ℓ n r : ℕ}

/-- The count for finite label and mark sets satisfying `n + 1 = 2ℓ + r`, `ℓ ≥ 1`,
multiplied by `ℓ! (ℓ - 1)! 2^(ℓ - 1)`, is `n! (n - 1)!`. -/
theorem codes_factorial (hℓ : 1 ≤ ℓ) (hn : n + 1 = 2 * ℓ + Fintype.card I) :
    Nat.card (Code (Fin n) I) * (ℓ.factorial * (ℓ - 1).factorial * 2 ^ (ℓ - 1)) =
      n.factorial * (n - 1).factorial := by
  have h := card_codes (V := Fin n) (I := I) (ℓ := ℓ) (by simpa using hn)
  rw [Fintype.card_fin] at h
  have hd := Nat.factorial_mul_descFactorial (show Fintype.card I ≤ n - ℓ by omega)
  rw [show n - ℓ - Fintype.card I = ℓ - 1 by omega] at hd
  calc
    _ = Nat.card (Code (Fin n) I) * 2 ^ (ℓ - 1) * ℓ.factorial * (ℓ - 1).factorial := by ring
    _ = n.choose ℓ * ℓ.factorial * ((ℓ - 1).factorial * (n - ℓ).descFactorial (Fintype.card I)) *
        (n - 1).factorial := by rw [h]; ring
    _ = _ := by rw [hd, Nat.choose_mul_factorial_mul_factorial (by omega)]

/-- With `ℓ ≥ 1` and `n + 1 = 2ℓ + |I|` for finite `I`, the regular count on `n`
labels with mark set `I` is `totalCodes ℓ |I|`. -/
theorem codes_eq (hℓ : 1 ≤ ℓ) (hn : n + 1 = 2 * ℓ + Fintype.card I) :
    Nat.card (Code (Fin n) I) = totalCodes ℓ (Fintype.card I) := by
  have hs := codes_factorial (I := Fin (Fintype.card I)) (n := n) hℓ (by simpa using hn)
  unfold totalCodes
  rw [show 2 * ℓ + Fintype.card I - 1 = n by omega]
  exact Nat.mul_right_cancel (by positivity) ((codes_factorial hℓ hn).trans hs.symm)

/-- The total code count is positive for at least one leaf and any number of marks. -/
theorem total_pos (hℓ : 1 ≤ ℓ) (r : ℕ) : 0 < totalCodes ℓ r := by
  have h := codes_factorial (I := Fin r) (n := 2 * ℓ + r - 1) hℓ (by rw [Fintype.card_fin]; omega)
  apply Nat.pos_of_ne_zero
  intro hz
  unfold totalCodes at hz
  rw [hz, zero_mul] at h
  exact (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne h

private theorem step (hℓ : 1 ≤ ℓ) {J : Type} [Fintype J]
    (hn : n + 1 = 2 * ℓ + Fintype.card I) (hj : Fintype.card J = Fintype.card I + 1) :
    Nat.card (Code (Fin (n + 1)) J) = Nat.card (Code (Fin n) I) * (n * (n + 1)) := by
  apply Nat.mul_right_cancel (show 0 < ℓ.factorial * (ℓ - 1).factorial * 2 ^ (ℓ - 1) by positivity)
  have hn' : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ n => exact Nat.factorial_succ n
  rw [codes_factorial hℓ (by omega), Nat.factorial_succ, Nat.add_sub_cancel,
    mul_right_comm (Nat.card _), codes_factorial hℓ hn]
  conv_lhs => rhs; rw [hn']
  ring

private theorem apart_bound (hℓ : 1 ≤ ℓ) (hn : n + 1 = 2 * ℓ + Fintype.card I)
    (a b : I) (hab : a ≠ b) :
    pairLower ℓ * Nat.card (Code (Fin n) I) ≤ Nat.card (ApartAt (Fin n) a b) * totalCodes ℓ 2 := by
  classical
  induction n generalizing I with
  | zero => omega
  | succ n ih =>
    have htwo : ({a, b} : Finset I).card = 2 := by simp [hab]
    by_cases he : Fintype.card I = 2
    · have hsize : n + 1 = 2 * ℓ + 1 := by omega
      have hlow := normal_le_apart he a b hab (n + 1)
      rw [hsize] at hlow
      rw [codes_eq hℓ hn, he, hsize]
      exact Nat.mul_le_mul_right _ hlow
    have hmore : 2 < Fintype.card I := by
      have := card_le_univ ({a, b} : Finset I)
      omega
    obtain ⟨x, hx⟩ : ∃ x : I, x ∉ ({a, b} : Finset I) := by
      by_contra! h
      have := card_le_card (show univ ⊆ ({a, b} : Finset I) from fun i _ => h i)
      rw [card_univ] at this
      omega
    have ha : a ≠ x := fun h => hx (by rw [← h]; simp)
    have hb : b ≠ x := fun h => hx (by rw [← h]; simp)
    let J := {i : I // i ≠ x}
    let f : Option J ≃ I := Equiv.optionSubtypeNe x
    have hj : Fintype.card I = Fintype.card J + 1 :=
      (Fintype.card_congr f).symm.trans Fintype.card_option
    have hs : n + 1 = 2 * ℓ + Fintype.card J := by omega
    let i : J := ⟨a, ha⟩
    let j : J := ⟨b, hb⟩
    have old := ih hs i j (fun e => hab (congrArg Subtype.val e))
    rw [step hℓ hs hj, ← mul_assoc]
    refine (Nat.mul_le_mul_right _ old).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (apart_insert n f i j)

private abbrev Failure (n : ℕ) {I : Type} (a b : I) :=
  {c : Code (Fin n) I // a ≠ b ∧ ¬ Apart c.val.2 (c.val.1 a) (c.val.1 b)}

private theorem failure_bound (hℓ : 1 ≤ ℓ) (hn : n + 1 = 2 * ℓ + Fintype.card I) (a b : I) :
    Nat.card (Failure n a b) * totalCodes ℓ 2 ≤
      Nat.card (Code (Fin n) I) * (totalCodes ℓ 2 - pairLower ℓ) := by
  classical
  by_cases h : a = b
  · have he : IsEmpty (Failure n a b) := ⟨fun c => c.property.1 h⟩
    simp
  have hsplit : Nat.card (ApartAt (Fin n) a b) + Nat.card (Failure n a b) =
      Nat.card (Code (Fin n) I) := by
    let P := fun c : Code (Fin n) I => Apart c.val.2 (c.val.1 a) (c.val.1 b)
    rw [← Nat.card_sum]
    exact Nat.card_congr ((Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight
      fun _ => and_iff_right h)).trans (Equiv.sumCompl P))
  have hb := apart_bound hℓ hn a b h
  rw [mul_comm (pairLower ℓ)] at hb
  rw [Nat.mul_sub]
  have hs := congrArg (· * totalCodes ℓ 2) hsplit
  rw [add_mul] at hs
  omega

private theorem union_bound (n : ℕ) : Nat.card (Bad (Fin n) I) ≤
    ∑ a : I, ∑ b : I, Nat.card (Failure n a b) := by
  classical
  let F := fun x : Σ a : I, Σ b : I, Failure n a b =>
    (⟨x.2.2.val, fun h => x.2.2.property.2 (h x.1 x.2.1 x.2.2.property.1)⟩ : Bad (Fin n) I)
  have hs : Function.Surjective F := by
    rintro ⟨c, hc⟩
    unfold Good at hc
    push Not at hc
    obtain ⟨a, b, hab, he⟩ := hc
    exact ⟨⟨a, b, c, hab, he⟩, rfl⟩
  have h := Nat.card_le_card_of_surjective F hs
  simp only [Nat.card_sigma] at h
  exact h

/-- For `ℓ ≥ 1` and `n + 1 = 2ℓ + |I|` with `I` finite, the bad fraction is at most
`|I|²` times the relative shortfall in the two-mark lower bound, with denominators cleared. -/
theorem bad_bound (hℓ : 1 ≤ ℓ) (hn : n + 1 = 2 * ℓ + Fintype.card I) :
    Nat.card (Bad (Fin n) I) * totalCodes ℓ 2 ≤
      Fintype.card I ^ 2 * Nat.card (Code (Fin n) I) * (totalCodes ℓ 2 - pairLower ℓ) := by
  refine (Nat.mul_le_mul_right _ (union_bound (I := I) n)).trans ?_
  calc
    _ ≤ ∑ _a : I, ∑ _b : I, Nat.card (Code (Fin n) I) * (totalCodes ℓ 2 - pairLower ℓ) := by
      rw [sum_mul]
      refine sum_le_sum fun a _ => ?_
      rw [sum_mul]
      exact sum_le_sum fun b _ => failure_bound hℓ hn a b
    _ = _ := by simp only [sum_const, card_univ, smul_eq_mul]; ring

end Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
