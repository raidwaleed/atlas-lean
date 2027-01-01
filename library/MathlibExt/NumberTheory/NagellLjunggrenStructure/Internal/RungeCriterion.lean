/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenTaylorGap
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenTaylor
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Finset
noncomputable section
namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private def atInv (P : Polynomial ℕ) (x : ℕ) : ℝ := P.eval₂ (Nat.castRingHom ℝ) (x : ℝ)⁻¹

private theorem inv_bounds (P : Polynomial ℕ) {B x : ℕ} (hB : 0 < B) (hx : B ≤ x) :
    0 ≤ atInv P x ∧ atInv P x ≤ atInv P B := by
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  have hx' : (B : ℝ) ≤ x := by exact_mod_cast hx
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    unfold atInv at *
    rw [eval₂_add, eval₂_add]
    exact ⟨add_nonneg hp.1 hq.1, add_le_add hp.2 hq.2⟩
  | monomial n a =>
    simp only [atInv, eval₂_monomial, show (Nat.castRingHom ℝ) a = (a : ℝ) from rfl]
    refine ⟨by positivity, ?_⟩
    gcongr

-- Discard all powers of 1/x smaller than x^(-d), without estimating their individual
-- coefficients. Positivity lets us estimate them by the value of the polynomial at 1/B.
private theorem truncate (P : Polynomial ℕ) {B x : ℕ} (hB : 0 < B) (hx : B ≤ x) (d : ℕ) :
    ∃ N : ℕ, (d = 0 → N = P.eval 0) ∧
      |(x : ℝ)^d * atInv P x - N| ≤ (B : ℝ)^(d+1) / x * atInv P B := by
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  have hx' : (B : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 := hb.trans_le hx'
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨M, hm, hm'⟩ := hp
    obtain ⟨N, hn, hn'⟩ := hq
    refine ⟨M + N, fun h => by rw [hm h, hn h, eval_add], ?_⟩
    unfold atInv at *
    rw [eval₂_add, eval₂_add, Nat.cast_add, mul_add, mul_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hm' hn')
  | monomial n a =>
    simp only [atInv, eval₂_monomial, eval_monomial, show (Nat.castRingHom ℝ) a = (a : ℝ) from rfl]
    by_cases h : n ≤ d
    · refine ⟨a * x ^ (d-n), fun he => ?_, ?_⟩
      · subst d
        simp [show n = 0 by omega]
      · have he : (x : ℝ)^d = (x : ℝ)^(d-n) * (x : ℝ)^n := by
          rw [← pow_add, Nat.sub_add_cancel h]
        push_cast
        rw [he, inv_pow, show (x : ℝ) ^ (d - n) * x ^ n * (a * ((x : ℝ) ^ n)⁻¹) =
          a * (x : ℝ) ^ (d - n) by field_simp, sub_self, abs_zero]
        positivity
    · refine ⟨0, fun _ => by simp [zero_pow (show n ≠ 0 by omega)], ?_⟩
      have hn : d+1 ≤ n := by omega
      have hi := pow_le_pow_of_le_one (div_nonneg hb.le hx0.le)
        ((div_le_one hx0).mpr hx') hn
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at hi
      rw [Nat.cast_zero, sub_zero, abs_of_nonneg (by positivity), inv_pow, inv_pow]
      field_simp
      rw [pow_succ] at hi
      linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) a)]

private def bin (l k : ℕ) : ℝ := (descPochhammer ℝ k).eval (1 / (l : ℝ)) / k.factorial

private theorem bin_bound {l : ℕ} (hl : 1 ≤ l) (k : ℕ) : |bin l k| ≤ 1 := by
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have h0 : 0 ≤ 1 / (l : ℝ) := by positivity
  have h1 : 1 / (l : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hl'
  rw [bin, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial),
    div_le_one (by positivity),
    descPochhammer_eval_eq_prod_range, Finset.abs_prod, Nat.factorial_eq_prod_range_add_one,
    Nat.cast_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro i hi
  push_cast
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) i)]

private theorem taylor {l : ℕ} (hl : 1 ≤ l) (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    |(1 + a) ^ (1 / (l : ℝ)) - ∑ k ∈ range (j+1), bin l k * a ^ k| ≤ a ^ (j+1) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp [Finset.sum_range_succ', bin, zero_pow]
  obtain ⟨t, ht, he⟩ := rpow_expansion (x := 1 + a) (y := 1) (by linarith) zero_lt_one
    (by linarith) (1 / (l : ℝ)) j
  rw [Set.uIoo_of_le (by linarith : 1 ≤ 1 + a)] at ht
  simp only [show 1 + a - 1 = a by ring, Real.one_rpow, mul_one] at he
  unfold bin
  rw [he, abs_mul, abs_mul, abs_pow, abs_of_nonneg ha,
    abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1] : 0 ≤ t) _)]
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have h₁ : 1 / (l : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hl'
  have h₂ := Real.rpow_le_one_of_one_le_of_nonpos ht.1.le
    (show 1 / (l : ℝ) - ((j + 1 : ℕ) : ℝ) ≤ 0 by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
  exact (mul_le_of_le_one_right (by positivity) h₂).trans (mul_le_of_le_one_left
    (by positivity) (bin_bound hl _))

private theorem power_round (P : Polynomial ℕ) {B x j k : ℕ} (hB : 0 < B) (hx : B ≤ x)
    (hP : atInv P B ≤ B) (hk : k ≤ j) :
    ∃ N : ℕ, (k = j → N = P.eval 0 ^ j) ∧
      |(x : ℝ)^j * ((x : ℝ)⁻¹ * atInv P x)^k - N| ≤ (B : ℝ)^(j+1) / x := by
  have hx0 : 0 < x := hB.trans_le hx
  obtain ⟨N, hN, hE⟩ := truncate (P ^ k) hB hx (j-k)
  refine ⟨N, fun h => ?_, ?_⟩
  · subst k
    rw [hN (Nat.sub_self _), eval_pow]
  have hi : ∀ a, atInv (P ^ k) a = (atInv P a)^k := fun a => eval₂_pow _ _ _
  have hxp : (x : ℝ)^j * ((x : ℝ)⁻¹ * atInv P x)^k = (x : ℝ)^(j-k) * atInv (P^k) x := by
    rw [hi, mul_pow, inv_pow, pow_sub₀ _ (by positivity) hk]
    ring
  rw [hxp]
  apply hE.trans
  rw [hi]
  calc
    _ ≤ (B : ℝ) ^ (j-k+1) / x * B ^ k := by
      have hb := (inv_bounds P hB le_rfl).1
      gcongr
    _ = (B : ℝ) ^ (j+1) / x := by
      rw [div_mul_eq_mul_div, ← pow_add, show j-k+1+k = j+1 by omega]

private theorem clear_bin {l j : ℕ} (hl : l.Prime) :
    ∃ b : ℕ → ℤ, (∀ k ≤ j, (l : ℝ) ^ scaleExp l j * bin l k = b k) ∧
      (∀ k < j, (l : ℤ) ∣ b k) ∧ ¬(l : ℤ) ∣ b j := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (binomial_clear hl 1)
  refine ⟨fun k => (l : ℤ) ^ (scaleExp l j - scaleExp l k) * f k, ?_, ?_, ?_⟩
  · intro k hk
    have hfk : (l : ℝ) ^ scaleExp l k * bin l k = f k := by
      simpa only [scaleExp, bin, Nat.cast_one] using (hf k).1
    push_cast
    rw [← hfk, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ((scaleExp_strict hl).monotone hk)]
  · exact fun k hk => dvd_mul_of_dvd_left
      (dvd_pow_self _ (Nat.sub_ne_zero_of_lt (scaleExp_strict hl hk))) _
  · simpa only [Nat.sub_self, pow_zero, one_mul] using (hf j).2 hl.not_dvd_one

private theorem integer_approx (P : Polynomial ℕ) {B x l j : ℕ} (hl : l.Prime)
    (hB : 0 < B) (hx : B ≤ x) (hP : atInv P B ≤ B) (hn : ¬l ∣ P.eval 0) :
    ∃ T : ℤ, ¬(l : ℤ) ∣ T ∧
      |(l : ℝ)^scaleExp l j * ((x : ℝ)^j *
        (1 + (x : ℝ)⁻¹ * atInv P x) ^ (1 / (l : ℝ))) - T| ≤
          (j + 2 : ℝ) * l^scaleExp l j * ((B : ℝ)^(j+1) / x) := by
  let z := (x : ℝ)⁻¹ * atInv P x
  let D := (l : ℝ)^scaleExp l j
  let E := (B : ℝ)^(j+1) / x
  have hD : 0 ≤ D := by unfold D; positivity
  have hx' : 0 < x := hB.trans_le hx
  have hz : 0 ≤ z := mul_nonneg (by positivity) (inv_bounds P hB hx).1
  have hz' : z ≤ (x : ℝ)⁻¹ * B :=
    mul_le_mul_of_nonneg_left ((inv_bounds P hB hx).2.trans hP) (by positivity)
  have htail : (x : ℝ)^j * z^(j+1) ≤ E := by
    calc
      _ ≤ (x : ℝ)^j * ((x : ℝ)⁻¹ * B)^(j+1) := by gcongr
      _ = E := by
        unfold E
        rw [mul_pow, inv_pow, pow_succ (x : ℝ)]
        field_simp
  obtain ⟨b, hb, hb₁, hb₂⟩ := clear_bin (j := j) hl
  choose N hN he using fun k (hk : k ≤ j) => power_round P hB hx hP hk
  let n (k : ℕ) := if h : k ≤ j then N k h else 0
  let T := ∑ k ∈ range (j+1), b k * (n k : ℤ)
  refine ⟨T, ?_, ?_⟩
  · unfold T
    rw [sum_range_succ]
    have hs : (l : ℤ) ∣ ∑ k ∈ range j, b k * (n k : ℤ) :=
      dvd_sum fun k hk => dvd_mul_of_dvd_left (hb₁ k (mem_range.mp hk)) _
    rw [dvd_add_right hs, show n j = P.eval 0 ^ j by simp [n, hN j le_rfl rfl]]
    intro hd
    rcases (Nat.prime_iff_prime_int.mp hl).dvd_or_dvd hd with h | h
    · exact hb₂ h
    · exact hn (hl.dvd_of_dvd_pow (by exact_mod_cast h : l ∣ P.eval 0 ^ j))
  let R := ∑ k ∈ range (j+1), bin l k * z ^ k
  have ht : |D * ((x : ℝ)^j * (1 + z)^(1 / (l : ℝ))) - D * (x^j * R)| ≤ D * E := by
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hD, abs_of_nonneg (by positivity :
      0 ≤ (x : ℝ)^j)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (taylor hl.one_le j hz)
      (by positivity : 0 ≤ (x : ℝ)^j)).trans htail) hD
  have hp : |D * ((x : ℝ)^j * R) - (T : ℝ)| ≤ (j+1 : ℕ) * (D * E) := by
    unfold R T
    rw [Int.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ range (j+1), D * E := by
        apply sum_le_sum
        intro k hk
        have hkj := Nat.le_of_lt_succ (mem_range.mp hk)
        rw [Int.cast_mul, Int.cast_natCast, ← hb k hkj,
          show D * ((x : ℝ)^j * (bin l k * z^k)) = D * bin l k * (x^j * z^k) by ring,
          ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hD]
        have hne : |(x : ℝ)^j * z^k - n k| ≤ E := by
          rw [show n k = N k hkj by simp [n, hkj]]
          exact he k hkj
        exact mul_le_mul (mul_le_of_le_one_right hD (bin_bound hl.one_le k)) hne
          (abs_nonneg _) hD
      _ = _ := by simp
  exact (abs_sub_le _ _ _).trans ((add_le_add ht hp).trans (by
    push_cast
    unfold D E
    exact le_of_eq (by ring)))

private theorem runge_error_lt {l j x B M : ℕ} (hl : l.Prime) (hj : 1 ≤ j)
    (hlM : l ≤ M) (hb₁ : B ≤ M ^ 2) (hb₂ : B ≤ 4 * M)
    (hs : (2 * (j + 2) ^ 4 * M ^ (2 * j)) ^ 2 < x) :
    (j + 2) * l ^ scaleExp l j * B ^ (j + 1) < x := by
  have : Fact l.Prime := ⟨hl⟩
  have hm := multiplicity_factorial_lt_of_ne_zero l (show j ≠ 0 by omega)
  have h1 : j + 2 ≤ (j + 2) ^ 8 := Nat.le_pow (by decide)
  calc
    _ ≤ (j + 2) ^ 8 * M ^ scaleExp l j * ((4 * M) * (M ^ 2) ^ j) := by
      rw [pow_succ' B]
      gcongr
    _ = 4 * (j + 2) ^ 8 * M ^ (scaleExp l j + 1 + 2 * j) := by
      rw [pow_add, pow_add, pow_mul]
      ring
    _ ≤ 4 * (j + 2) ^ 8 * M ^ (2 * j * 2) := by
      have hl1 := hl.one_le.trans hlM
      gcongr
      unfold scaleExp
      omega
    _ = (2 * (j + 2) ^ 4 * M ^ (2 * j)) ^ 2 := by rw [pow_mul M (2 * j) 2]; ring
    _ < x := hs

-- After scaling, the constant term of the truncation is nonzero modulo l.
-- The error is less than one, so an integral root would make the truncation divisible by l.
public theorem runge_criterion {l x j Y B M : ℕ} (P : Polynomial ℕ) (hl : l.Prime) (hj : 1 ≤ j)
    (hlM : l ≤ M) (hb : 0 < B) (hb₁ : B ≤ M ^ 2) (hb₂ : B ≤ 4 * M) (hx : B ≤ x)
    (hn : ¬l ∣ P.eval 0) (hP : P.eval₂ (Nat.castRingHom ℝ) (B : ℝ)⁻¹ ≤ B)
    (hs : (2 * (j + 2) ^ 4 * M ^ (2 * j)) ^ 2 < x) :
    (Y : ℝ) ^ l ≠ ((x : ℝ) ^ j) ^ l *
      (1 + (x : ℝ)⁻¹ * P.eval₂ (Nat.castRingHom ℝ) ((x : ℝ)⁻¹)) := by
  intro h
  have hl0 := hl.pos
  have hx0 := hb.trans_le hx
  let U := 1 + (x : ℝ)⁻¹ * atInv P x
  have hU : 0 < U := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by positivity) (inv_bounds P hb hx).1)
  have hroot : (Y : ℝ) = (x : ℝ) ^ j * U ^ (1 / (l : ℝ)) := by
    apply (pow_left_inj₀ (by positivity) (by positivity) hl.ne_zero).mp
    rw [mul_pow, ← Real.rpow_mul_natCast hU.le, one_div, inv_mul_cancel₀ (by positivity),
      Real.rpow_one]
    exact h
  obtain ⟨T, hT, hclose⟩ := integer_approx (j := j) P hl hb hx hP hn
  rw [← hroot] at hclose
  have hlt : |(l : ℝ) ^ scaleExp l j * Y - T| < 1 := by
    apply hclose.trans_lt
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    exact_mod_cast runge_error_lt hl hj hlM hb₁ hb₂ hs
  have hi : |(l : ℤ) ^ scaleExp l j * Y - T| < 1 := by exact_mod_cast hlt
  rw [abs_lt] at hi
  have he : (l : ℤ) ^ scaleExp l j * Y = T := by omega
  exact hT (he ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by unfold scaleExp; omega)) _)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
