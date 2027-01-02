/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two cofactors at an odd prime-power threshold

In odd characteristic, intersect a sufficiently large set of residues with its
reflection in the target; at most one point in the intersection can be fixed.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

private theorem two_distinct {K : Type*} [Field K] [Fintype K] (A : Finset K)
    (hA : Fintype.card K + 1 < 2 * A.card) (h₂ : (2 : K) ≠ 0) (a : K) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x + y = a := by
  classical
  let B := A.image (fun y ↦ a - y)
  have hc : B.card = A.card := card_image_of_injective _ (fun _ _ h ↦ sub_right_injective h)
  have hi : 1 < (A ∩ B).card := by
    have h := card_union_add_card_inter A B
    have hu := card_le_univ (A ∪ B)
    omega
  obtain ⟨x, hx, hne⟩ : ∃ x ∈ A ∩ B, x ≠ a / 2 := by
    by_contra! h
    have hs : A ∩ B ⊆ {a / 2} := fun t ht ↦ mem_singleton.mpr (h t ht)
    simpa using (not_le_of_gt hi) ((card_le_card hs).trans (by simp))
  obtain ⟨y, hy, hyx⟩ := mem_image.mp (mem_inter.mp hx).2
  refine ⟨x, (mem_inter.mp hx).1, y, hy, ?_, ?_⟩
  · rintro rfl
    exact hne ((eq_div_iff h₂).mpr (by simpa [mul_two] using (sub_eq_iff_eq_add.mp hyx).symm))
  · rw [← hyx, sub_add_cancel]

private def GoodOffset (q p i : ℕ) : Prop := 0 < i ∧ i < q ∧ 2 * i ≤ q + 3 ∧ ¬p ∣ i

private theorem offsets_large {p q : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hpq : p ≤ q) (a : ZMod p) :
    ∃ i j : ℕ, GoodOffset q p i ∧ GoodOffset q p j ∧ i ≠ j ∧
      (-(i : ZMod p))⁻¹ + (-(j : ZMod p))⁻¹ = a := by
  let t := (p + 3) / 2
  let I := Icc 1 t
  let f := fun i : ℕ ↦ (-(i : ZMod p))⁻¹
  let A := I.image f
  have ht : t < p := by dsimp [t]; omega
  have hI {i : ℕ} (hi : i ∈ I) : i < p := (mem_Icc.mp hi).2.trans_lt ht
  have hcard : A.card = t := by
    calc
      _ = I.card := card_image_of_injOn fun i hi j hj he ↦
        ((ZMod.natCast_eq_natCast_iff i j p).mp (neg_injective (inv_injective he))).eq_of_lt_of_lt
          (hI hi) (hI hj)
      _ = t := by simp [I]
  have hc : Fintype.card (ZMod p) + 1 < 2 * A.card := by rw [ZMod.card, hcard]; dsimp [t]; omega
  have h₂ : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast ((ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide)
      (by omega)))
  obtain ⟨x, hx, y, hy, hxy, hsum⟩ := two_distinct A hc h₂ a
  obtain ⟨i, hi, hix⟩ := mem_image.mp hx
  obtain ⟨j, hj, hjy⟩ := mem_image.mp hy
  have good {k : ℕ} (hk : k ∈ I) : GoodOffset q p k := by
    obtain ⟨hk₁, hkt⟩ := mem_Icc.mp hk
    refine ⟨hk₁, (hI hk).trans_le hpq, ?_, Nat.not_dvd_of_pos_of_lt hk₁ (hI hk)⟩
    dsimp [t] at hkt; omega
  exact ⟨i, j, good hi, good hj, fun h ↦ hxy (hix.symm.trans ((congrArg f h).trans hjy)),
    by change f i + f j = a; rw [hix, hjy]; exact hsum⟩

private theorem offsets_three {q : ℕ} (hq : 7 ≤ q) (a : ZMod 3) :
    ∃ i j : ℕ, GoodOffset q 3 i ∧ GoodOffset q 3 j ∧ i ≠ j ∧
      (-(i : ZMod 3))⁻¹ + (-(j : ZMod 3))⁻¹ = a := by
  let I : Finset ℕ := {1, 2, 4, 5}
  have small : ∀ z : ZMod 3, ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧
      (-(i : ZMod 3))⁻¹ + (-(j : ZMod 3))⁻¹ = z := by decide +kernel
  obtain ⟨i, hi, j, hj, hij, hs⟩ := small a
  have good {k : ℕ} (hk : k ∈ I) : GoodOffset q 3 k := by
    simp only [I, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> unfold GoodOffset <;> omega
  exact ⟨i, j, good hi, good hj, hij, hs⟩

/-- For an odd `q ≥ 5` and a prime divisor `p`, each residue modulo `p` is the sum
of the inverses of two distinct cofactors `m`, with `q ≤ 2m + 3`, `m < q`, and `p ∤ m`.
Martin proves the case `q = p^ν`; the extension to every odd `q ≥ 5` divisible by `p` is
proved here.

Source: [G. Martin, *Denser Egyptian fractions* (p. 249, Lemma 14)][martin2000denser]. -/
public theorem exists_two_cofactors {q p : ℕ} (hq : 5 ≤ q) (ho : Odd q) (hp : p.Prime)
    (hpq : p ∣ q) (a : ZMod p) : ∃ U : Finset ℕ, U.card = 2 ∧
      (∀ m ∈ U, q ≤ 2 * m + 3 ∧ m < q ∧ ¬p ∣ m) ∧ ∑ m ∈ U, (m : ZMod p)⁻¹ = a := by
  let primeMod : Fact p.Prime := ⟨hp⟩
  have hq₀ : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hpq
  have off : ∃ i j : ℕ, GoodOffset q p i ∧ GoodOffset q p j ∧ i ≠ j ∧
      (-(i : ZMod p))⁻¹ + (-(j : ZMod p))⁻¹ = a := by
    obtain ⟨s, hs⟩ := ho
    by_cases hp₃ : p = 3
    · subst p
      exact offsets_three (by omega) a
    · have h₄ : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
      have h₂ : p ≠ 2 := by rintro rfl; omega
      exact offsets_large (by have h := hp.two_le; omega) (Nat.le_of_dvd (by omega) hpq) a
  obtain ⟨i, j, hi, hj, hij, hs⟩ := off
  have cond {k : ℕ} (hk : GoodOffset q p k) :
      (q ≤ 2 * (q - k) + 3 ∧ q - k < q ∧ ¬p ∣ q - k) ∧ ((q - k : ℕ) : ZMod p) = -k := by
    obtain ⟨hk₁, hkq, h₂, hnd⟩ := hk
    have hcast : ((q - k : ℕ) : ZMod p) = -k := by rw [Nat.cast_sub hkq.le, hq₀, zero_sub]
    refine ⟨⟨by omega, by omega, ?_⟩, hcast⟩
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [hcast, neg_eq_zero] at hz
    exact hnd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hne : q - i ≠ q - j := by obtain ⟨_, hiq, _⟩ := hi; obtain ⟨_, hjq, _⟩ := hj; omega
  refine ⟨{q - i, q - j}, by simp [hne], ?_, ?_⟩
  · intro m hm
    rcases mem_insert.mp hm with rfl | hm
    · exact (cond hi).1
    · simpa only [mem_singleton.mp hm] using (cond hj).1
  · simpa [sum_insert, hne, (cond hi).2, (cond hj).2] using hs

end MathlibExt.NumberTheory.DenseEgyptian
