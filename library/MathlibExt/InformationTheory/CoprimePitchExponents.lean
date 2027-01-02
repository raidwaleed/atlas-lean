/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.LinearCombination

/-!
# Coprime pitch and position residues index the exponents bijectively

Throughout: `m > n ≥ 2` are coprime natural numbers.

`exists_equiv_sub_mul` gives a bijection from `ℤ / m ℤ × ℤ / n ℤ` to `ℤ / (n m) ℤ` that sends the
classes of integers `k` and `j` to the class of `n k - m j`, and a formula for the first coordinate
of its inverse.

The map is injective because `m` and `n` are coprime, and the two sets have the same size.
-/

public section

namespace MathlibExt.InformationTheory.CoprimeResidues

/-- **Coprime pitch and position residues index the exponents bijectively.** Let `m > n ≥ 2` be
coprime natural numbers. The map `(k, j) ↦ n k - m j` is well defined and is a bijection from
`ℤ / m ℤ × ℤ / n ℤ` to `ℤ / (n m) ℤ`: there is an equivalence `e` with `e (k, j) = n k - m j` for
all integers `k` and `j`. If `f` is the inverse of `n` modulo `m`, then the first coordinate of the
inverse of `e` at the class of an integer `r` is `f r` modulo `m`.

Source: E. Amiot, *Discrete Fourier transform and Bach's good temperament*, Music Theory Online 15
(2009), Section 3.2 (not read; unverified). The proof is derived here. -/
theorem exists_equiv_sub_mul {m n : ℕ} (hn : 2 ≤ n) (hnm : n < m) (h : m.Coprime n) :
    ∃ e : ZMod m × ZMod n ≃ ZMod (n * m),
      (∀ k j : ℤ, e ((k : ZMod m), (j : ZMod n)) = ((n * k - m * j : ℤ) : ZMod (n * m))) ∧
      ∀ f : ZMod m, f * n = 1 → ∀ r : ℤ, (e.symm (r : ZMod (n * m))).1 = f * r := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n * m) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let φ : ZMod m × ZMod n → ZMod (n * m) := fun x =>
    ((n * x.1.val - m * x.2.val : ℤ) : ZMod (n * m))
  have hφ (k j : ℤ) : φ ((k : ZMod m), (j : ZMod n)) = ((n * k - m * j : ℤ) : ZMod (n * m)) := by
    simp only [φ]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have h1 : (m : ℤ) ∣ k - ((k : ZMod m).val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp
    have h2 : (n : ℤ) ∣ j - ((j : ZMod n).val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    refine ⟨a - b, ?_⟩
    push_cast
    linear_combination (n : ℤ) * ha - (m : ℤ) * hb
  have hinj : Function.Injective φ := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨k', rfl⟩ := ZMod.intCast_surjective x'
    obtain ⟨j', rfl⟩ := ZMod.intCast_surjective y'
    rw [hφ, hφ, ZMod.intCast_eq_intCast_iff_dvd_sub] at hxy
    obtain ⟨c, hc⟩ := hxy
    push_cast at hc
    have hco : IsCoprime (m : ℤ) n := Nat.isCoprime_iff_coprime.mpr h
    refine Prod.ext ?_ ?_
    · refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ?_
      refine hco.dvd_of_dvd_mul_left (y := (n : ℤ)) ⟨n * c + (j' - j), ?_⟩
      linear_combination hc
    · refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ?_
      refine hco.symm.dvd_of_dvd_mul_left (y := (m : ℤ)) ⟨-(m * c) + (k' - k), ?_⟩
      linear_combination -hc
  have hbij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, ?_⟩
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, mul_comm]
  refine ⟨Equiv.ofBijective φ hbij, hφ, fun f hf r => ?_⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := hbij.2 (r : ZMod (n * m))
  have hs : (Equiv.ofBijective φ hbij).symm (r : ZMod (n * m)) = (x, y) := by
    rw [Equiv.symm_apply_eq]
    exact hxy.symm
  rw [hs]
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
  rw [hφ, ZMod.intCast_eq_intCast_iff_dvd_sub] at hxy
  obtain ⟨c, hc⟩ := hxy
  have hr : (r : ZMod m) = n * k := by
    have := congrArg (Int.cast : ℤ → ZMod m) (show r = n * k - m * j + (n * m : ℕ) * c by omega)
    rw [this]
    push_cast
    simp
  rw [hr, ← mul_assoc, hf, one_mul]

end MathlibExt.InformationTheory.CoprimeResidues
