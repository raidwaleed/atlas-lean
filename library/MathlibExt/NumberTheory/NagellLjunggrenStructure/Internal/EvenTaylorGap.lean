/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenBinomial
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenTaylor
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- For prime l, this exponent clears the first k + 1 binomial coefficients at p/l.
@[expose] public noncomputable def scaleExp (l k : ℕ) : ℕ := k + multiplicity l k.factorial

public theorem scaleExp_strict {l : ℕ} (hl : l.Prime) : StrictMono (scaleExp l) := by
  intro i j hij
  have hle := (Nat.pow_dvd_iff_le_multiplicity hl.ne_one (Nat.factorial_ne_zero j)).mp
    ((pow_multiplicity_dvd l i.factorial).trans (Nat.factorial_dvd_factorial hij.le))
  exact Nat.add_lt_add_of_lt_of_le hij hle

-- With center A^l and degree s < p/l, clearing the denominators leaves a
-- multiple of A. Only the term of degree s survives modulo l.
private theorem clear_expansion {p l A s : ℕ} (hl : l.Prime) (hp : ¬l ∣ p)
    (ha : ¬l ∣ A) (hs : l * s < p) :
    ∃ T : ℤ, (l : ℝ) ^ scaleExp l s * (∑ k ∈ range (s + 1),
      (descPochhammer ℝ k).eval ((p : ℝ) / l) / k.factorial * (-1) ^ k *
        ((A : ℝ) ^ l) ^ ((p : ℝ) / l - k)) = T ∧ (A : ℤ) ∣ T ∧ ¬(l : ℤ) ∣ T := by
  obtain ⟨b, h⟩ := Classical.axiomOfChoice (binomial_clear hl p)
  let t (k : ℕ) := (l : ℤ) ^ (scaleExp l s - scaleExp l k) * b k * (-1) ^ k *
    (A : ℤ) ^ (p - l * k)
  have hk (k : ℕ) (hks : k ∈ range (s + 1)) : l * k < p :=
    (Nat.mul_le_mul_left l (Nat.le_of_lt_succ (mem_range.mp hks))).trans_lt hs
  refine ⟨∑ k ∈ range (s + 1), t k, ?_, ?_, ?_⟩
  · rw [mul_sum, Int.cast_sum]
    refine sum_congr rfl fun k hks => ?_
    have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne_zero
    have he : (l : ℝ) * ((p : ℝ) / l - k) = ((p - l * k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hk k hks).le, Nat.cast_mul, mul_sub, mul_div_cancel₀ _ hl0]
    have hd := (scaleExp_strict hl).monotone (Nat.le_of_lt_succ (mem_range.mp hks))
    unfold t
    push_cast
    rw [← Real.rpow_natCast_mul (by positivity), he, Real.rpow_natCast, ← (h k).1]
    have hpow : (l : ℝ) ^ scaleExp l s =
        (l : ℝ) ^ (scaleExp l s - scaleExp l k) * (l : ℝ) ^ scaleExp l k := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    rw [hpow]
    unfold scaleExp
    ring
  · exact dvd_sum fun k hks => dvd_mul_of_dvd_right
      (dvd_pow_self _ (Nat.sub_ne_zero_of_lt (hk k hks))) _
  · rw [sum_range_succ]
    have hsum : (l : ℤ) ∣ ∑ k ∈ range s, t k := by
      refine dvd_sum fun k hks => ?_
      have hne := Nat.sub_ne_zero_of_lt (scaleExp_strict hl (mem_range.mp hks))
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_pow_self _ hne) _) _) _
    rw [dvd_add_right hsum]
    simp only [t, Nat.sub_self, pow_zero, one_mul]
    have hl' := Nat.prime_iff_prime_int.mp hl
    intro hd
    rcases hl'.dvd_or_dvd hd with hleft | hright
    · rcases hl'.dvd_or_dvd hleft with hb | hu
      · exact (h s).2 hp hb
      · exact hl'.not_dvd_one (by simpa using hl'.dvd_of_dvd_pow hu)
    · exact ha (by exact_mod_cast hl'.dvd_of_dvd_pow hright)

private theorem power_close {X v p l : ℕ} (hl : 0 < l) (hv : X ^ p + 1 = v ^ l) :
    |(v : ℝ) - (X : ℝ) ^ ((p : ℝ) / l)| ≤ 1 := by
  let y := (X : ℝ) ^ ((p : ℝ) / l)
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ^ l + 1 = (v : ℝ) ^ l := by
    have hl0 : (l : ℝ) ≠ 0 := by positivity
    unfold y
    rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hl0, Real.rpow_natCast]
    exact_mod_cast hv
  have hle : y ≤ (v : ℝ) :=
    (pow_le_pow_iff_left₀ hy (by positivity) hl.ne').mp (by linarith)
  have hge : (v : ℝ) ≤ y + 1 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hl.ne').mp
    rw [← hy']
    simpa only [one_pow] using pow_add_pow_le hy (zero_le_one' ℝ) hl.ne'
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact sub_le_iff_le_add'.mpr hge

-- The approximation and v are too close to be distinct multiples of A after
-- scaling. They cannot be equal either, by reduction modulo l.
public theorem even_taylor_gap {X v p l A s : ℕ} (hx : 2 ≤ X) (hl : l.Prime)
    (hp : ¬l ∣ p) (ha : ¬l ∣ A) (hs : 0 < s) (hs₁ : l * s < p) (hs₂ : p ≤ l * (s + 1))
    (hb : l ^ (2 * s) < A) (he : X + 1 = A ^ l) (hd : A ∣ v)
    (hv : X ^ p + 1 = v ^ l) : False := by
  have : Fact l.Prime := ⟨hl⟩
  have hm : multiplicity l s.factorial < s := multiplicity_factorial_lt_of_ne_zero l hs.ne'
  have hscale : 2 * l ^ scaleExp l s < A := by
    refine lt_of_le_of_lt ?_ hb
    calc
      _ ≤ l * l ^ scaleExp l s := Nat.mul_le_mul_right _ hl.two_le
      _ = l ^ (scaleExp l s + 1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hl.pos (by unfold scaleExp; omega)
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast hl.pos
  have ha₁ : (s : ℝ) ≤ (p : ℝ) / l := by
    rw [le_div_iff₀ hl0, mul_comm]; exact_mod_cast hs₁.le
  have ha₂ : (p : ℝ) / l ≤ (s + 1 : ℕ) := by
    rw [div_le_iff₀ hl0, mul_comm]; exact_mod_cast hs₂
  have hx' : 1 ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have ht := rpow_expansion_bound hx' ha₁ ha₂
  rw [show (X : ℝ) + 1 = (A : ℝ) ^ l by exact_mod_cast he] at ht
  obtain ⟨T, hT, hAT, hlT⟩ := clear_expansion hl hp ha hs₁
  have hdiff := (abs_sub_le _ _ _).trans (add_le_add (power_close hl.pos hv) ht)
  have hreal : |(l : ℝ) ^ scaleExp l s * v - T| < (A : ℝ) := by
    rw [← hT, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l : ℝ) ^ scaleExp l s)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdiff (by positivity))
    rw [one_add_one_eq_two, mul_comm]
    exact_mod_cast hscale
  have hint : |(l : ℤ) ^ scaleExp l s * v - T| < (A : ℤ) := by exact_mod_cast hreal
  have hd' : (A : ℤ) ∣ (l : ℤ) ^ scaleExp l s * v - T :=
    dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast hd) _) hAT
  have heq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' (by
    rw [Int.natAbs_natCast, ← Int.ofNat_lt, Int.natCast_natAbs]
    exact hint)
  apply hlT
  rw [← sub_eq_zero.mp heq]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by unfold scaleExp; omega)) _

end MetaMathlibExt.NagellLjunggrenStructure.Internal
