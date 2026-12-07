/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import MathlibExt.Algebra.Polynomial.ReciprocalEvenOddDecomposition
public import MathlibExt.Algebra.Polynomial.ReciprocalZeroOneEvenOdd
public import MathlibExt.Algebra.Polynomial.ReciprocalZeroOneFirstOddExponent
public import MathlibExt.Algebra.Polynomial.ZeroOneFourthComposition
public import MathlibExt.Algebra.Polynomial.ZeroOneSquareComposition
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Complete irreducibility results for palindromic non-cyclotomic `0,1`-polynomials

This module proves the remaining results from Pradipto Banerjee and Amit Kundu,
"On an Irreducibility Question Concerning Palindromic Non-cyclotomic 0,1-Polynomials",
*INTEGERS* 24 (2024), Article A71 (<https://math.colgate.edu/~integers/vol24.html>):
Lemma 4 (`eval_neg_one_modEq_zero_sixteen`), Lemma 5 (`existsUnique_reciprocal_split`),
Theorem 1.2 (`not_irreducible_comp_pow_iff`, Capelli's theorem for $f(x^r)$), and
Theorem 1.1 (`irreducible_comp_pow_two_pow_of_card_lt`).
-/

set_option autoImplicit false

@[expose] public section

open Polynomial Finset

namespace MathlibExt.Algebra.PalindromicZeroOneWanted

/-! ### Helper lemmas for reciprocal polynomials -/

private theorem reverse_natDegree_le_self (p : ℤ[X]) : p.reverse.natDegree ≤ p.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeff_reverse, revAt_eq_self_of_lt hi, coeff_eq_zero_of_natDegree_lt hi]

private theorem eval_neg_one_reverse (p : ℤ[X]) :
    p.reverse.eval (-1) = (-1) ^ p.natDegree * p.eval (-1) := by
  have hle : p.reverse.natDegree ≤ p.natDegree := reverse_natDegree_le_self p
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hle), eval_eq_sum_range]
  rw [← Finset.sum_range_reflect (fun i => p.coeff i * (-1) ^ i) (p.natDegree + 1)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_reverse, revAt_le hi', show p.natDegree + 1 - 1 - i = p.natDegree - i by omega]
  have hpow : (-1 : ℤ) ^ p.natDegree * (-1) ^ (p.natDegree - i) = (-1) ^ i := by
    rw [← pow_add, show p.natDegree + (p.natDegree - i) = i + 2 * (p.natDegree - i) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  calc
    p.coeff (p.natDegree - i) * (-1) ^ i
        = p.coeff (p.natDegree - i) * ((-1) ^ p.natDegree * (-1) ^ (p.natDegree - i)) := by
          rw [hpow]
    _ = (-1) ^ p.natDegree * (p.coeff (p.natDegree - i) * (-1) ^ (p.natDegree - i)) := by ring

private theorem eval_one_reverse (p : ℤ[X]) : p.reverse.eval 1 = p.eval 1 := by
  have hle : p.reverse.natDegree ≤ p.natDegree := reverse_natDegree_le_self p
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hle), eval_eq_sum_range]
  rw [← Finset.sum_range_reflect (fun i => p.coeff i * 1 ^ i) (p.natDegree + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_reverse, revAt_le hi', show p.natDegree + 1 - 1 - i = p.natDegree - i by omega]
  simp

private theorem eval_neg_one_eq_zero_of_reciprocal_odd {p : ℤ[X]}
    (hrec : IsReciprocalPoly p) (hodd : Odd p.natDegree) :
    p.eval (-1) = 0 := by
  have h := eval_neg_one_reverse p
  rw [(isReciprocalPoly_iff p).mp hrec, hodd.neg_one_pow, neg_one_mul] at h
  omega

private theorem sum_range_symm_split (f : ℕ → ℤ) (k : ℕ)
    (hsymm : ∀ i ≤ 2 * k, f (2 * k - i) = f i) :
    ∑ i ∈ Finset.range (2 * k + 1), f i = 2 * (∑ i ∈ Finset.range k, f i) + f k := by
  have h1 : ∑ i ∈ Finset.range (2 * k + 1), f i =
      (∑ i ∈ Finset.range k, f i) + ∑ i ∈ Finset.Ico k (2 * k + 1), f i := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ 2 * k + 1)]
  have h2 : ∑ i ∈ Finset.Ico k (2 * k + 1), f i =
      f k + ∑ i ∈ Finset.Ico (k + 1) (2 * k + 1), f i := by
    rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : k < 2 * k + 1)]
  have h3 : ∑ i ∈ Finset.Ico (k + 1) (2 * k + 1), f i = ∑ i ∈ Finset.range k, f i := by
    refine Finset.sum_nbij (fun i => 2 * k - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
      omega
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_Ico] at hi hj
      dsimp only at hij
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨2 * k - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only
      omega
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      exact (hsymm i (by omega)).symm
  rw [h1, h2, h3]
  ring

private theorem eval_neg_one_modEq_zero_four_of_reciprocal {p : ℤ[X]}
    (hrec : IsReciprocalPoly p) (h4 : p.eval 1 ≡ 0 [ZMOD 4]) :
    p.eval (-1) ≡ 0 [ZMOD 4] := by
  rcases Nat.even_or_odd p.natDegree with ⟨k, hk⟩ | hodd
  · have hdeg : p.natDegree = 2 * k := by omega
    have hsymm (i : ℕ) (hi : i ≤ 2 * k) : p.coeff (2 * k - i) = p.coeff i := by
      rw [← revAt_le hi, ← hdeg, ← coeff_reverse, (isReciprocalPoly_iff p).mp hrec]
    have heval1 : p.eval 1 = 2 * (∑ i ∈ Finset.range k, p.coeff i) + p.coeff k := by
      rw [eval_eq_sum_range, hdeg]
      simpa only [one_pow, mul_one] using sum_range_symm_split (fun i => p.coeff i) k hsymm
    have hevalm1 : p.eval (-1) =
        2 * (∑ i ∈ Finset.range k, p.coeff i * (-1) ^ i) + p.coeff k * (-1) ^ k := by
      rw [eval_eq_sum_range, hdeg]
      refine sum_range_symm_split (fun i => p.coeff i * (-1) ^ i) k fun i hi => ?_
      rw [hsymm i hi]
      congr 1
      have hpow : (-1 : ℤ) ^ (2 * k - i) = (-1) ^ i := by
        rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have h1 : Even (2 * k - (j + j)) := ⟨k - j, by omega⟩
          have h2 : Even (j + j) := ⟨j, rfl⟩
          rw [h1.neg_one_pow, h2.neg_one_pow]
        · have h1 : Odd (2 * k - (2 * j + 1)) := ⟨k - j - 1, by omega⟩
          have h2 : Odd (2 * j + 1) := ⟨j, rfl⟩
          rw [h1.neg_one_pow, h2.neg_one_pow]
      exact hpow
    have hdvd4 : (4 : ℤ) ∣ p.eval 1 := by
      simpa [Int.modEq_zero_iff_dvd] using h4
    have hpk_even : (2 : ℤ) ∣ p.coeff k := by
      obtain ⟨q, hq⟩ := hdvd4
      refine ⟨2 * q - ∑ i ∈ Finset.range k, p.coeff i, ?_⟩
      omega
    have hdiff : p.eval 1 - p.eval (-1) =
        2 * (∑ i ∈ Finset.range k, p.coeff i * (1 - (-1) ^ i)) +
          p.coeff k * (1 - (-1) ^ k) := by
      rw [heval1, hevalm1]
      have hsub : (∑ i ∈ Finset.range k, p.coeff i) -
          ∑ i ∈ Finset.range k, p.coeff i * (-1) ^ i =
          ∑ i ∈ Finset.range k, p.coeff i * (1 - (-1) ^ i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hterm1 : (2 : ℤ) ∣ ∑ i ∈ Finset.range k, p.coeff i * (1 - (-1) ^ i) := by
      refine Finset.dvd_sum fun i _ => ?_
      rcases Nat.even_or_odd i with hi | hi
      · rw [hi.neg_one_pow, sub_self, mul_zero]; exact dvd_zero 2
      · rw [hi.neg_one_pow]; exact ⟨p.coeff i, by ring⟩
    have hterm2 : (4 : ℤ) ∣ p.coeff k * (1 - (-1) ^ k) := by
      obtain ⟨c, hc⟩ := hpk_even
      rw [hc]
      rcases Nat.even_or_odd k with hk' | hk'
      · rw [hk'.neg_one_pow, sub_self, mul_zero]; exact dvd_zero 4
      · rw [hk'.neg_one_pow]; exact ⟨c, by ring⟩
    have hdvd_diff : (4 : ℤ) ∣ p.eval 1 - p.eval (-1) := by
      rw [hdiff]
      obtain ⟨s, hs⟩ := hterm1
      exact dvd_add ⟨s, by omega⟩ hterm2
    have hdvd_neg : (4 : ℤ) ∣ p.eval (-1) := by
      have := dvd_sub hdvd4 hdvd_diff
      simpa using this
    exact Int.modEq_zero_iff_dvd.mpr hdvd_neg
  · rw [eval_neg_one_eq_zero_of_reciprocal_odd hrec hodd]

/-! ### Lemma 4 -/

/-- **Lemma 4**: in the setting of Section 3, let
`f(x^2) = g(x) g(-x)` with
`g(x) = g_e(x^2) + x^ℓ g_o(x^2)`, `ℓ` odd and `g_e, g_o`
reciprocal, and let `{g₁, g₂} = {g_e, g_o}` with
`deg g₁` odd. If `g₂(1) ≡ 0 (mod 4)` then
`f(-1) ≡ 0 (mod 16)`. The paper also assumes
`f(1) ≡ ±4 (mod 16)` and that `f` is an irreducible
reciprocal `0,1`-polynomial; the proof does not use
these, and they are dropped.

Source: Pradipto Banerjee and Amit Kundu, "On an
Irreducibility Question Concerning Palindromic
Non-cyclotomic 0,1-Polynomials", INTEGERS 24 (2024),
Article A71, Lemma 4. -/
theorem eval_neg_one_modEq_zero_sixteen (f g ge go g₁ g₂ : ℤ[X]) (ℓ : ℕ)
    (hfg : f.comp (X ^ 2) = g * g.comp (-X))
    (hg : g = ge.comp (X ^ 2) + X ^ ℓ * go.comp (X ^ 2)) (hℓ : Odd ℓ)
    (hge : IsReciprocalPoly ge) (hgo : IsReciprocalPoly go)
    (h12 : (g₁ = ge ∧ g₂ = go) ∨ (g₁ = go ∧ g₂ = ge)) (hodd : Odd g₁.natDegree)
    (h4 : g₂.eval 1 ≡ 0 [ZMOD 4]) :
    f.eval (-1) ≡ 0 [ZMOD 16] := by
  have hgneg : g.comp (-X) = ge.comp (X ^ 2) - X ^ ℓ * go.comp (X ^ 2) := by
    rw [hg, add_comp, mul_comp, comp_assoc, comp_assoc, pow_comp, X_comp, neg_sq,
      pow_comp, X_comp, hℓ.neg_pow]
    ring
  have hf_eq : f = ge ^ 2 - X ^ ℓ * go ^ 2 := by
    apply expand_injective (R := ℤ) two_pos
    rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, hfg, hgneg, hg]
    simp only [sub_comp, pow_comp, mul_comp, X_comp]
    ring
  have hf_neg1 : f.eval (-1) = g₁.eval (-1) ^ 2 + g₂.eval (-1) ^ 2 := by
    rw [hf_eq]
    simp only [eval_sub, eval_pow, eval_mul, eval_X, hℓ.neg_one_pow]
    rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have hrec1 : IsReciprocalPoly g₁ := by
    rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hrec2 : IsReciprocalPoly g₂ := by
    rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hg1 : g₁.eval (-1) = 0 := eval_neg_one_eq_zero_of_reciprocal_odd hrec1 hodd
  have hg2 : (4 : ℤ) ∣ g₂.eval (-1) :=
    Int.modEq_zero_iff_dvd.mp (eval_neg_one_modEq_zero_four_of_reciprocal hrec2 h4)
  rw [hf_neg1, hg1, zero_pow two_ne_zero, zero_add]
  obtain ⟨c, hc⟩ := hg2
  rw [hc, Int.modEq_zero_iff_dvd]
  exact ⟨c ^ 2, by ring⟩

/-! ### Lemma 5 -/

/-- **Lemma 5** (corrected reading of the parity
clause): let `h(x) ∈ ℤ[x]` be reciprocal of degree
`n > 0` and `d = ⌊n/2⌋`. There are unique `u(x) ∈ ℤ[x]`
with `deg u < n/2` and integers `M > n/2` and `a` with
`h(x) = x^M ũ(x) + a x^d + u(x)`, where
`ũ(x) = x^{deg u} u(1/x)` (`Polynomial.reverse`); `a = 0`
if `n` is odd; and `a = 0` if `h(1)` is even and `h` is
a `0,1`-polynomial. Over `ℤ[x]` the parity clause fails:
`h = x^2 + 2x + 1` has `u = 1`, `M = 2`, `a = 2` with
`h(1) = 4`; the paper applies it only to
`0,1`-polynomials. "Reciprocal" is `h̃ = h` (the plus
sign), which the proof's symmetric coefficients use.

Source: Pradipto Banerjee and Amit Kundu, "On an
Irreducibility Question Concerning Palindromic
Non-cyclotomic 0,1-Polynomials", INTEGERS 24 (2024),
Article A71, Lemma 5. -/
theorem existsUnique_reciprocal_split (h : ℤ[X]) (hrec : IsReciprocalPoly h)
    (hn : 0 < h.natDegree) :
    let P : ℤ[X] × ℕ × ℤ → Prop := fun t =>
      2 * t.1.natDegree < h.natDegree ∧ h.natDegree < 2 * t.2.1 ∧
        h = X ^ t.2.1 * t.1.reverse + C t.2.2 * X ^ (h.natDegree / 2) + t.1
    (∃! t, P t) ∧ (∀ t, P t → Odd h.natDegree → t.2.2 = 0) ∧
      (∀ t, P t → IsZeroOnePoly h → Even (h.eval 1) → t.2.2 = 0) := by
  intro P
  set n := h.natDegree with hn_def
  have hne : h ≠ 0 := by
    intro hz
    rw [hn_def, hz, natDegree_zero] at hn
    exact Nat.lt_irrefl 0 hn
  have hsymm (i : ℕ) (hi : i ≤ n) : h.coeff (n - i) = h.coeff i := by
    rw [← revAt_le hi, hn_def, ← coeff_reverse, (isReciprocalPoly_iff h).mp hrec]
  have htop : h.coeff n ≠ 0 := by
    rw [hn_def, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hne
  have h0 : h.coeff 0 ≠ 0 := by
    simpa [Nat.sub_zero] using hsymm 0 (Nat.zero_le n) ▸ htop
  -- Canonical witness `u0, M0, a0`.
  let u0 : ℤ[X] := ∑ i ∈ Finset.range ((n + 1) / 2), monomial i (h.coeff i)
  have hu0_coeff (i : ℕ) : u0.coeff i = if 2 * i < n then h.coeff i else 0 := by
    simp only [u0, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs <;> first | rfl | omega
  have hu0_ne : u0 ≠ 0 := by
    intro hz
    have := congrArg (fun p : ℤ[X] => p.coeff 0) hz
    rw [hu0_coeff, ite_eq_left (by omega : 2 * 0 < n), coeff_zero] at this
    exact h0 this
  have hu0_deg : 2 * u0.natDegree < n := by
    have hlead : u0.coeff u0.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hu0_ne
    rw [hu0_coeff] at hlead
    by_contra hge
    rw [ite_eq_right hge] at hlead
    exact hlead rfl
  let M0 : ℕ := n - u0.natDegree
  let a0 : ℤ := if Odd n then 0 else h.coeff (n / 2)
  have hM0 : n < 2 * M0 := by omega
  have hP0 : P (u0, M0, a0) := by
    refine ⟨hu0_deg, hM0, ?_⟩
    ext i
    rw [coeff_add, coeff_add, coeff_X_pow_mul', coeff_C_mul_X_pow, hu0_coeff]
    by_cases hlt : 2 * i < n
    · rw [ite_eq_right (by omega : ¬ M0 ≤ i), ite_eq_left hlt]
      by_cases hi : i = n / 2
      · have hodd : Odd n := by
          rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
          · omega
          · exact hodd
        rw [ite_eq_left hi, show a0 = 0 from ite_eq_left hodd]
        ring
      · rw [ite_eq_right hi]
        ring
    · rw [ite_eq_right hlt]
      by_cases heq : 2 * i = n
      · have heven : ¬ Odd n := by
          rintro ⟨k, hk⟩
          omega
        have hi : i = n / 2 := by omega
        rw [ite_eq_right (by omega : ¬ M0 ≤ i), ite_eq_left hi,
          show a0 = h.coeff (n / 2) from ite_eq_right heven, ← hi]
        ring
      · have hgt : n < 2 * i := by omega
        rw [ite_eq_right (by omega : i ≠ n / 2)]
        by_cases hle : i ≤ n
        · by_cases hMi : M0 ≤ i
          · rw [ite_eq_left hMi, coeff_reverse]
            have hrev : i - M0 ≤ u0.natDegree := by omega
            rw [revAt_le hrev, hu0_coeff, show u0.natDegree - (i - M0) = n - i by omega,
              ite_eq_left (by omega : 2 * (n - i) < n), hsymm i hle]
            ring
          · rw [ite_eq_right hMi]
            have hni : u0.natDegree < n - i := by omega
            have hz : u0.coeff (n - i) = 0 := coeff_eq_zero_of_natDegree_lt hni
            rw [hu0_coeff, ite_eq_left (by omega : 2 * (n - i) < n)] at hz
            rw [← hsymm i hle, hz]
            ring
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < i)]
          split_ifs with hMi
          · have hrev : u0.natDegree < i - M0 := by omega
            rw [coeff_reverse, revAt_eq_self_of_lt hrev, coeff_eq_zero_of_natDegree_lt hrev]
            ring
          · ring
  -- Uniqueness and the parity properties.
  have huniq : ∀ t, P t → t = (u0, M0, a0) := by
    rintro ⟨u, M, a⟩ ⟨hu_deg, hM, heq⟩
    dsimp only at hu_deg hM heq
    have hu_rev_le : u.reverse.natDegree ≤ u.natDegree := reverse_natDegree_le_self u
    have hcoeff_top : h.coeff n = (X ^ M * u.reverse).coeff n := by
      have hc := congrArg (fun p : ℤ[X] => p.coeff n) heq
      rw [coeff_add, coeff_add, coeff_C_mul_X_pow, ite_eq_right (by omega : n ≠ n / 2),
        coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < n)] at hc
      simpa using hc
    have hu_rev_ne : u.reverse ≠ 0 := by
      intro hz
      rw [hz, mul_zero, coeff_zero] at hcoeff_top
      exact htop hcoeff_top
    have hMn_le : M ≤ n := by
      by_contra hgt
      rw [coeff_X_pow_mul', ite_eq_right hgt] at hcoeff_top
      exact htop hcoeff_top
    have hdeg_rev_ge : n - M ≤ u.reverse.natDegree := by
      rw [coeff_X_pow_mul', ite_eq_left hMn_le] at hcoeff_top
      exact le_natDegree_of_ne_zero (hcoeff_top ▸ htop)
    have hdeg_sum_le : M + u.reverse.natDegree ≤ n := by
      by_contra hgt
      have hc := congrArg (fun p : ℤ[X] => p.coeff (M + u.reverse.natDegree)) heq
      rw [coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < M + u.reverse.natDegree),
        coeff_add, coeff_add, coeff_X_pow_mul', ite_eq_left (Nat.le_add_right M _),
        Nat.add_sub_cancel_left, coeff_natDegree,
        coeff_C_mul_X_pow, ite_eq_right (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < M + u.reverse.natDegree),
        add_zero, add_zero] at hc
      exact leadingCoeff_ne_zero.mpr hu_rev_ne hc.symm
    have hM_rev : M + u.reverse.natDegree = n := by omega
    have hu_c0 : u.coeff 0 ≠ 0 := by
      rcases (show n = 1 ∨ 2 ≤ n by omega) with hn1 | hn2
      · have hud0 : u.natDegree = 0 := by omega
        intro hz
        apply hu_rev_ne
        have hu0' : u = 0 := by
          rw [eq_C_of_natDegree_eq_zero hud0, hz, map_zero]
        simp [hu0']
      · have hc0 := congrArg (fun p : ℤ[X] => p.coeff 0) heq
        rw [coeff_add, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega : ¬ M ≤ 0),
          coeff_C_mul_X_pow, ite_eq_right (by omega : 0 ≠ n / 2), zero_add, zero_add] at hc0
        exact hc0 ▸ h0
    have hu_rev_deg : u.reverse.natDegree = u.natDegree := by
      apply le_antisymm hu_rev_le
      apply le_natDegree_of_ne_zero
      rwa [coeff_reverse, revAt_le le_rfl, Nat.sub_self]
    have hMu : M + u.natDegree = n := by omega
    -- If `n` is odd, comparing coefficients at `n / 2` and `n / 2 + 1` forces `a = 0`.
    have ha_eq : a = a0 := by
      by_cases hodd : Odd n
      · rw [show a0 = 0 from ite_eq_left hodd]
        have hd : n / 2 + 1 = n - n / 2 := by
          obtain ⟨k, hk⟩ := hodd; omega
        have hcd := congrArg (fun p : ℤ[X] => p.coeff (n / 2)) heq
        have hcd1 := congrArg (fun p : ℤ[X] => p.coeff (n / 2 + 1)) heq
        rw [coeff_add, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega : ¬ M ≤ n / 2),
          coeff_C_mul_X_pow, ite_eq_left rfl, zero_add] at hcd
        rw [coeff_add, coeff_add, coeff_X_pow_mul', coeff_C_mul_X_pow,
          ite_eq_right (by omega : n / 2 + 1 ≠ n / 2),
          coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < n / 2 + 1),
          add_zero, add_zero] at hcd1
        have hsym_d : h.coeff (n / 2 + 1) = h.coeff (n / 2) := by
          rw [hd]; exact hsymm (n / 2) (by omega)
        rw [hsym_d, hcd] at hcd1
        split_ifs at hcd1 with hMd1
        · rw [coeff_reverse, revAt_le (by omega : n / 2 + 1 - M ≤ u.natDegree),
            show u.natDegree - (n / 2 + 1 - M) = n / 2 by omega] at hcd1
          omega
        · have huz : u.coeff (n / 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [huz] at hcd1
          omega
      · rw [show a0 = h.coeff (n / 2) from ite_eq_right hodd]
        have heven : 2 * (n / 2) = n := by
          rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd'
          · omega
          · exact absurd hodd' hodd
        have hcd := congrArg (fun p : ℤ[X] => p.coeff (n / 2)) heq
        rw [coeff_add, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega : ¬ M ≤ n / 2),
          coeff_C_mul_X_pow, ite_eq_left rfl,
          coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < n / 2),
          zero_add, add_zero] at hcd
        exact hcd.symm
    have hu_eq : u = u0 := by
      ext i
      rw [hu0_coeff]
      by_cases hlt : 2 * i < n
      · rw [ite_eq_left hlt]
        have hci := congrArg (fun p : ℤ[X] => p.coeff i) heq
        rw [coeff_add, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega : ¬ M ≤ i),
          coeff_C_mul_X_pow, zero_add] at hci
        by_cases hi : i = n / 2
        · have hodd : Odd n := by
            rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
            · omega
            · exact hodd
          rw [ite_eq_left hi, ha_eq, show a0 = 0 from ite_eq_left hodd, zero_add] at hci
          exact hci.symm
        · rw [ite_eq_right hi, zero_add] at hci
          exact hci.symm
      · rw [ite_eq_right hlt]
        exact coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < i)
    have hM_eq : M = M0 := by
      rw [hu_eq] at hMu
      omega
    exact Prod.ext hu_eq (Prod.ext hM_eq ha_eq)
  refine ⟨⟨(u0, M0, a0), hP0, huniq⟩, ?_, ?_⟩
  · intro t ht hodd
    rw [huniq t ht]
    exact ite_eq_left hodd
  · intro t ht h01 hev
    rw [huniq t ht]
    dsimp only [a0]
    by_cases hodd : Odd n
    · exact ite_eq_left hodd
    · rw [ite_eq_right hodd]
      have heval : h.eval 1 = 2 * u0.eval 1 + a0 := by
        have := congrArg (eval 1) hP0.2.2
        simp only [eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_C, mul_one,
          eval_one_reverse] at this
        linarith
      rw [show a0 = h.coeff (n / 2) from ite_eq_right hodd] at heval
      rcases h01 (n / 2) with h0' | h1'
      · exact h0'
      · exfalso
        obtain ⟨k, hk⟩ := hev
        omega

/-! ### Capelli's theorem for `f(x^r)` (Theorem 1.2) -/

private theorem natDegree_minpoly_le_finrank {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (x : E) :
    (minpoly K x).natDegree ≤ Module.finrank K E := by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hdim : Module.finrank K (IntermediateField.adjoin K ({x} : Set E)) =
      (minpoly K x).natDegree :=
    IntermediateField.adjoin.finrank hint
  rw [← hdim]
  exact Submodule.finrank_le (IntermediateField.adjoin K ({x} : Set E)).toSubmodule

private theorem exists_monic_irreducible_dvd_lt {K : Type*} [Field K] {q : K[X]}
    (hdeg : 0 < q.natDegree) (hred : ¬ Irreducible q) :
    ∃ g : K[X], g.Monic ∧ Irreducible g ∧ g ∣ q ∧ 0 < g.natDegree ∧ g.natDegree < q.natDegree := by
  have hnu : ¬ IsUnit q := not_isUnit_of_natDegree_pos q hdeg
  obtain ⟨a, b, ha, hb, hab⟩ := (irreducible_or_factor hnu).resolve_left hred
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hab
    simp [hab] at hdeg
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hab
    simp [hab] at hdeg
  have ha_pos : 0 < a.natDegree := by
    rcases Nat.eq_zero_or_pos a.natDegree with h | h
    · exfalso
      exact ha (isUnit_iff_degree_eq_zero.mpr ((degree_eq_iff_natDegree_eq ha0).mpr h))
    · exact h
  have hb_pos : 0 < b.natDegree := by
    rcases Nat.eq_zero_or_pos b.natDegree with h | h
    · exfalso
      exact hb (isUnit_iff_degree_eq_zero.mpr ((degree_eq_iff_natDegree_eq hb0).mpr h))
    · exact h
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor ha ha0
  have hp0 : p ≠ 0 := hp_irr.ne_zero
  let g := p * C p.leadingCoeff⁻¹
  have hg_monic : g.Monic := monic_mul_leadingCoeff_inv hp0
  have hunit : IsUnit (C p.leadingCoeff⁻¹) :=
    isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hp0)).isUnit
  have hg_irr : Irreducible g := (associated_mul_unit_right p _ hunit).irreducible hp_irr
  have hg_dvd_a : g ∣ a := (associated_mul_unit_right p _ hunit).dvd_iff_dvd_left.mp hp_dvd
  have hg_dvd_q : g ∣ q := hab ▸ dvd_mul_of_dvd_left hg_dvd_a b
  have hg_pos : 0 < g.natDegree := hg_monic.natDegree_pos_of_not_isUnit hg_irr.not_isUnit
  have hg_le_a : g.natDegree ≤ a.natDegree := natDegree_le_of_dvd hg_dvd_a ha0
  have hq_deg : q.natDegree = a.natDegree + b.natDegree := by
    rw [hab, natDegree_mul ha0 hb0]
  exact ⟨g, hg_monic, hg_irr, hg_dvd_q, hg_pos, by omega⟩

private theorem irreducible_comp_X_pow_iff_adjoinRoot {K : Type*} [Field K]
    {F : K[X]} (hF : Irreducible F) {r : ℕ} (hr : 0 < r) :
    Irreducible (F.comp (X ^ r)) ↔
      @Irreducible (AdjoinRoot F)[X] _ (X ^ r - C (AdjoinRoot.root F)) := by
  have : Fact (Irreducible F) := ⟨hF⟩
  have hF0 : F ≠ 0 := hF.ne_zero
  have hFdeg : 0 < F.natDegree :=
    Nat.pos_of_ne_zero fun h => hF.not_isUnit (isUnit_iff_degree_eq_zero.mpr
      ((degree_eq_iff_natDegree_eq hF0).mpr h))
  let L := AdjoinRoot F
  let α : L := AdjoinRoot.root F
  let q : L[X] := X ^ r - C α
  have hq_monic : q.Monic := monic_X_pow_sub_C α hr.ne'
  have hq_deg : q.natDegree = r := natDegree_X_pow_sub_C (n := r) α
  have hFr_deg : (F.comp (X ^ r)).natDegree = F.natDegree * r := by
    rw [← expand_eq_comp_X_pow, natDegree_expand]
  have hL_finrank : Module.finrank K L = F.natDegree := by
    simpa [L] using (AdjoinRoot.powerBasis hF0).finrank
  have : FiniteDimensional K L := (AdjoinRoot.powerBasis hF0).finite
  constructor
  · intro hFr
    by_contra hq_red
    obtain ⟨g, hg_monic, hg_irr, hg_dvd, hg_pos, hg_lt⟩ :=
      exists_monic_irreducible_dvd_lt (by rw [hq_deg]; exact hr) hq_red
    have : Fact (Irreducible g) := ⟨hg_irr⟩
    let E := AdjoinRoot g
    have : FiniteDimensional L E := (AdjoinRoot.powerBasis hg_irr.ne_zero).finite
    have : FiniteDimensional K E := FiniteDimensional.trans K L E
    have hE_finrank : Module.finrank K E = F.natDegree * g.natDegree := by
      rw [← Module.finrank_mul_finrank K L E, hL_finrank]
      congr 1
      simpa [E] using (AdjoinRoot.powerBasis hg_irr.ne_zero).finrank
    let β : E := AdjoinRoot.root g
    have hβ_pow : β ^ r = algebraMap L E α := by
      obtain ⟨s, hs⟩ := hg_dvd
      have h0 : aeval β q = 0 := by
        dsimp only [q, α]
        rw [hs, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
      simp only [q, map_sub, map_pow, aeval_X, aeval_C] at h0
      exact sub_eq_zero.mp h0
    have hβ_root : aeval β (F.comp (X ^ r)) = 0 := by
      rw [aeval_comp, map_pow, aeval_X, hβ_pow]
      have : aeval (algebraMap L E α) F = algebraMap L E (aeval α F) := by
        rw [aeval_algebraMap_apply]
      rw [this, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
    have hdvd : minpoly K β ∣ F.comp (X ^ r) := minpoly.dvd K β hβ_root
    have hmin_irr : Irreducible (minpoly K β) :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral β)
    have hassoc : Associated (minpoly K β) (F.comp (X ^ r)) :=
      hmin_irr.associated_of_dvd hFr hdvd
    have hmin_deg : (minpoly K β).natDegree = F.natDegree * r := by
      rw [← hFr_deg]
      exact le_antisymm (natDegree_le_of_dvd hassoc.dvd hFr.ne_zero)
        (natDegree_le_of_dvd hassoc.symm.dvd hmin_irr.ne_zero)
    have hle : (minpoly K β).natDegree ≤ Module.finrank K E := natDegree_minpoly_le_finrank β
    rw [hmin_deg, hE_finrank] at hle
    have : r ≤ g.natDegree := Nat.le_of_mul_le_mul_left hle hFdeg
    have hglt' : g.natDegree < r := by simpa [hq_deg] using hg_lt
    omega
  · intro hq_irr
    by_contra hFr_red
    obtain ⟨h, hh_monic, hh_irr, hh_dvd, hh_pos, hh_lt⟩ :=
      exists_monic_irreducible_dvd_lt (by rw [hFr_deg]; exact Nat.mul_pos hFdeg hr) hFr_red
    have : Fact (Irreducible h) := ⟨hh_irr⟩
    let E := AdjoinRoot h
    have : FiniteDimensional K E := (AdjoinRoot.powerBasis hh_irr.ne_zero).finite
    have hE_finrank : Module.finrank K E = h.natDegree := by
      simpa [E] using (AdjoinRoot.powerBasis hh_irr.ne_zero).finrank
    let β : E := AdjoinRoot.root h
    have hβ_root : aeval (β ^ r) F = 0 := by
      obtain ⟨s, hs⟩ := hh_dvd
      have h0 : aeval β (F.comp (X ^ r)) = 0 := by
        rw [hs, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
      simpa [aeval_comp] using h0
    let φ : L →ₐ[K] E := AdjoinRoot.liftAlgHom F (Algebra.ofId K E) (β ^ r) hβ_root
    let : Algebra L E := φ.toRingHom.toAlgebra
    have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K E x = φ (AdjoinRoot.of F x)
      exact (φ.commutes x).symm
    have : FiniteDimensional L E := FiniteDimensional.right K L E
    have hφ_root : φ (AdjoinRoot.root F) = β ^ r :=
      AdjoinRoot.liftAlgHom_root F (Algebra.ofId K E) (β ^ r) hβ_root
    have hq_root : aeval (A := E) (R := L) β q = 0 := by
      simp only [q, map_sub, map_pow, aeval_X, aeval_C]
      change β ^ r - φ (AdjoinRoot.root F) = 0
      rw [hφ_root, sub_self]
    have hmin_eq : minpoly L β = q := by
      exact (minpoly.eq_of_irreducible_of_monic hq_irr hq_root hq_monic).symm
    have hle : r ≤ Module.finrank L E := by
      rw [← hq_deg, ← hmin_eq]
      exact natDegree_minpoly_le_finrank β
    have hmul : F.natDegree * r ≤ h.natDegree := by
      rw [← hE_finrank, ← Module.finrank_mul_finrank K L E, hL_finrank]
      exact Nat.mul_le_mul_left F.natDegree hle
    omega

private theorem irreducible_X_pow_prime_sub_C {L : Type*} [Field L]
    {p : ℕ} (hp : p.Prime) {α : L} (hα : α ≠ 0) (hpow : ∀ b : L, b ^ p ≠ α) :
    Irreducible (X ^ p - C α) := by
  by_contra hred
  have hp0 : 0 < p := hp.pos
  have hdeg : (X ^ p - C α : L[X]).natDegree = p := natDegree_X_pow_sub_C (n := p) α
  obtain ⟨g, hg_monic, -, hg_dvd, hg_pos, hg_lt⟩ :=
    exists_monic_irreducible_dvd_lt (by rw [hdeg]; exact hp0) hred
  rw [hdeg] at hg_lt
  let E := (X ^ p - C α).SplittingField
  let f : L →+* E := algebraMap L E
  have hsplits_q : ((X ^ p - C α).map f).Splits :=
    SplittingField.splits (X ^ p - C α)
  have hsplits_g : (g.map f).Splits :=
    hsplits_q.of_dvd (Polynomial.map_ne_zero (monic_X_pow_sub_C α hp0.ne').ne_zero)
      (Polynomial.map_dvd f hg_dvd)
  have hg_prod : g.map f = ((g.map f).roots.map fun r => X - C r).prod :=
    hsplits_g.eq_prod_roots_of_monic (hg_monic.map f)
  have hcard : (g.map f).roots.card = g.natDegree := by
    rw [← hsplits_g.natDegree_eq_card_roots, Polynomial.natDegree_map]
  have h0_eval : f (g.eval 0) = ((g.map f).roots.map fun r => -r).prod := by
    have h1 := congrArg (eval 0) hg_prod
    rw [eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero, eval_multiset_prod,
      Multiset.map_map] at h1
    simpa [Function.comp_def] using h1
  have h0_pow : f (g.eval 0) ^ p = (((-1 : E) ^ p * f α) ^ g.natDegree) := by
    rw [h0_eval, ← Multiset.prod_map_pow]
    have hmap : ((g.map f).roots.map fun i => (-i) ^ p) =
        Multiset.replicate (g.map f).roots.card ((-1 : E) ^ p * f α) := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      have hrg : (g.map f).IsRoot r := (Polynomial.mem_roots (hg_monic.map f).ne_zero).mp hr
      have hrq : ((X ^ p - C α).map f).IsRoot r := by
        obtain ⟨s, hs⟩ := Polynomial.map_dvd f hg_dvd
        rw [Polynomial.IsRoot, hs, eval_mul, hrg.eq_zero, zero_mul]
      simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
        eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hrq
      rw [neg_eq_neg_one_mul, mul_pow, hrq]
    rw [hmap, Multiset.prod_replicate, hcard]
  have hpow_eq : ((-1 : L) ^ g.natDegree * g.eval 0) ^ p = α ^ g.natDegree := by
    apply f.injective
    rw [map_pow, map_mul, map_pow, map_neg, map_one, mul_pow, h0_pow, mul_pow, ← pow_mul,
      ← pow_mul, mul_comm g.natDegree p, map_pow]
    have hneg2 : ((-1 : E) ^ (p * g.natDegree)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : E) ^ (p * g.natDegree) * ((-1) ^ (p * g.natDegree) * f α ^ g.natDegree)
          = ((-1 : E) ^ (p * g.natDegree)) ^ 2 * f α ^ g.natDegree := by ring
      _ = f α ^ g.natDegree := by rw [hneg2, one_mul]
  set c : L := (-1) ^ g.natDegree * g.eval 0
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, zero_pow hp0.ne'] at hpow_eq
    exact pow_ne_zero g.natDegree hα hpow_eq.symm
  have hcop : Nat.Coprime g.natDegree p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hg_pos hg_lt)).symm
  have hbez : (1 : ℤ) = g.natDegree * Nat.gcdA g.natDegree p + p * Nat.gcdB g.natDegree p := by
    have := Nat.gcd_eq_gcd_ab g.natDegree p
    rw [hcop] at this
    simpa using this
  let u := Nat.gcdA g.natDegree p
  let v := Nat.gcdB g.natDegree p
  have hroot : (c ^ u * α ^ v) ^ p = α := by
    calc
      (c ^ u * α ^ v) ^ p = (c ^ u) ^ (p : ℤ) * (α ^ v) ^ (p : ℤ) := by
        rw [mul_pow, zpow_natCast, zpow_natCast]
      _ = (c ^ (p : ℤ)) ^ u * α ^ ((p : ℤ) * v) := by
        rw [← zpow_mul, ← zpow_mul, mul_comm u (p : ℤ), zpow_mul, mul_comm v (p : ℤ)]
      _ = (α ^ (g.natDegree : ℤ)) ^ u * α ^ ((p : ℤ) * v) := by
        rw [zpow_natCast, hpow_eq, zpow_natCast]
      _ = α ^ ((g.natDegree : ℤ) * u + (p : ℤ) * v) := by
        rw [← zpow_mul, ← zpow_add₀ hα]
      _ = α ^ (1 : ℤ) := by rw [← hbez]
      _ = α := zpow_one α
  exact hpow (c ^ u * α ^ v) hroot

private theorem vahlen_capelli :
    ∀ r : ℕ, 0 < r → ∀ {L : Type*} [Field L] [CharZero L] (α : L), α ≠ 0 →
      (∀ p : ℕ, p.Prime → p ∣ r → ∀ b : L, b ^ p ≠ α) →
      (4 ∣ r → ∀ b : L, -4 * b ^ 4 ≠ α) →
      Irreducible (X ^ r - C α) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr L _ _ α hα hprime hfour
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
    · simpa using irreducible_X_sub_C α
    · obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
      have hXp : Irreducible (X ^ p - C α) :=
        irreducible_X_pow_prime_sub_C hp hα (hprime p hp hpr)
      obtain ⟨k, rfl⟩ := hpr
      have hk0 : 0 < k := by
        by_contra h
        simp [show k = 0 by omega] at hr
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk0) with rfl | hk2
      · simpa using hXp
      · have hcomp : (X ^ p - C α).comp (X ^ k) = X ^ (p * k) - C α := by
          simp [sub_comp, pow_comp, X_comp, C_comp, ← pow_mul, mul_comm]
        rw [← hcomp, irreducible_comp_X_pow_iff_adjoinRoot hXp hk0]
        have : Fact (Irreducible (X ^ p - C α)) := ⟨hXp⟩
        let M := AdjoinRoot (X ^ p - C α)
        let γ : M := AdjoinRoot.root (X ^ p - C α)
        have hγ_pow : γ ^ p = algebraMap L M α := by
          have h0 := AdjoinRoot.eval₂_root (X ^ p - C α)
          simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h0
          exact h0
        have hγ0 : γ ≠ 0 := by
          intro hz
          rw [hz, zero_pow hp.ne_zero] at hγ_pow
          exact hα ((algebraMap L M).injective (by simpa using hγ_pow.symm))
        have : CharZero M := charZero_of_injective_algebraMap (algebraMap L M).injective
        -- Compute `Algebra.norm L γ = (-1) ^ (p + 1) * α`.
        have hXp_monic : (X ^ p - C α).Monic := monic_X_pow_sub_C α hp.ne_zero
        let pb : PowerBasis L M := AdjoinRoot.powerBasis hXp.ne_zero
        have hpb_gen : pb.gen = γ := AdjoinRoot.powerBasis_gen hXp.ne_zero
        have hmin_γ : minpoly L γ = X ^ p - C α := by
          refine (minpoly.eq_of_irreducible_of_monic hXp ?_ hXp_monic).symm
          simp [γ, hγ_pow]
        have hnorm_γ : Algebra.norm L γ = (-1) ^ (p + 1) * α := by
          rw [← hpb_gen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hpb_gen, hmin_γ,
            AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C (n := p) α,
            coeff_sub, coeff_X_pow, ite_eq_right hp.ne_zero.symm, coeff_C_zero,
            zero_sub, pow_succ]
          ring
        -- Helper for the `p = 2` square case: `γ ∈ M ^ 2 → α ∈ -4 * L ^ 4`.
        have hsq_of_two (hp2 : p = 2) (hsq : ∃ δ : M, δ ^ 2 = γ) :
            ∃ b : L, -4 * b ^ 4 = α := by
          obtain ⟨δ, hδ⟩ := hsq
          have hpb_dim : pb.dim = 2 := by
            rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C (n := p) α, hp2]
          let f := pb.basis.repr δ
          have hδ_eq : δ = algebraMap L M (f ⟨0, by omega⟩) +
              algebraMap L M (f ⟨1, by omega⟩) * γ := by
            have hsum := pb.basis.sum_repr δ
            rw [← hsum]
            change ∑ i : Fin pb.dim, f i • pb.basis i = _
            have hfin : ∀ (n : ℕ) (hn : n = 2) (g : Fin n → M),
                ∑ i : Fin n, g i = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
              rintro _ rfl g
              simp [Fin.sum_univ_two]
            rw [hfin pb.dim hpb_dim]
            simp only [PowerBasis.basis_eq_pow, hpb_gen, pow_zero, pow_one, Algebra.smul_def,
              mul_one]
          set a : L := f ⟨0, by omega⟩
          set b : L := f ⟨1, by omega⟩
          have hγ2 : γ ^ 2 = algebraMap L M α := hp2 ▸ hγ_pow
          have hlin : algebraMap L M (a ^ 2 + b ^ 2 * α) +
              algebraMap L M (2 * a * b - 1) * γ = 0 := by
            have h1 : δ ^ 2 - γ = 0 := sub_eq_zero.mpr hδ
            rw [hδ_eq] at h1
            have h2 : (algebraMap L M a + algebraMap L M b * γ) ^ 2 - γ =
                algebraMap L M (a ^ 2 + b ^ 2 * α) + algebraMap L M (2 * a * b - 1) * γ := by
              simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, map_one]
              linear_combination (algebraMap L M b) ^ 2 * hγ2
            rw [← h2]
            exact h1
          have hcoeff_zero (c0 c1 : L)
              (h : algebraMap L M c0 + algebraMap L M c1 * γ = 0) : c0 = 0 ∧ c1 = 0 := by
            have hlin_ind := pb.basis.linearIndependent
            have hsum : (∑ i : Fin pb.dim,
                (if (i : ℕ) = 0 then c0 else c1) • pb.basis i) = 0 := by
              have hfin : ∀ (n : ℕ) (hn : n = 2) (g : Fin n → M),
                  ∑ i : Fin n, g i = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
                rintro _ rfl g
                simp [Fin.sum_univ_two]
              rw [hfin pb.dim hpb_dim]
              simpa [PowerBasis.basis_eq_pow, hpb_gen, Algebra.smul_def] using h
            have hfun := Fintype.linearIndependent_iff.mp hlin_ind _ hsum
            have hc0 := hfun ⟨0, by omega⟩
            have hc1 := hfun ⟨1, by omega⟩
            simp only at hc0 hc1
            exact ⟨hc0, hc1⟩
          obtain ⟨h1, h2⟩ := hcoeff_zero _ _ hlin
          have hb0 : b ≠ 0 := by
            intro hz
            rw [hz, mul_zero, zero_sub] at h2
            exact one_ne_zero (neg_eq_zero.mp h2)
          have h2ne : (2 : L) ≠ 0 := two_ne_zero
          have ha : a = (2 * b)⁻¹ := by
            have : 2 * b * a = 1 := by linear_combination h2
            exact eq_inv_of_mul_eq_one_right this
          refine ⟨(2 * b)⁻¹, ?_⟩
          rw [ha] at h1
          have h2b : (2 * b) ≠ 0 := mul_ne_zero h2ne hb0
          field_simp [h2b, hb0] at h1 ⊢
          linear_combination -4 * h1
        apply ih k (by nlinarith [hp.two_le]) hk0 γ hγ0
        · intro q hq hqk δ hδ
          have hqr : q ∣ p * k := dvd_mul_of_dvd_right hqk p
          have hnorm_eq : (-1) ^ (p + 1) * α = Algebra.norm L δ ^ q := by
            rw [← hnorm_γ, ← hδ, map_pow]
          rcases hp.eq_two_or_odd with hp2 | hpodd
          · rcases hq.eq_two_or_odd with hq2 | hqodd
            · have h4 : 4 ∣ p * k := by
                rw [hp2]
                obtain ⟨t, rfl⟩ := hqk
                exact ⟨t, by rw [hq2]; ring⟩
              obtain ⟨b, hb⟩ := hsq_of_two hp2 ⟨δ, hq2 ▸ hδ⟩
              exact hfour h4 b hb
            · have hneg : -α = Algebra.norm L δ ^ q := by
                have h1 : (-1 : L) ^ (2 + 1) * α = Algebra.norm L δ ^ q := by
                  simpa [hp2] using hnorm_eq
                linear_combination h1
              have hq_odd : Odd q := Nat.odd_iff.mpr hqodd
              refine hprime q hq hqr (-Algebra.norm L δ) ?_
              rw [hq_odd.neg_pow, ← hneg, neg_neg]
          · have hp_odd : Odd p := Nat.odd_iff.mpr hpodd
            have hp1_even : Even (p + 1) := hp_odd.add_one
            rw [hp1_even.neg_one_pow, one_mul] at hnorm_eq
            exact hprime q hq hqr (Algebra.norm L δ) hnorm_eq.symm
        · intro h4k δ hδ
          have h4r : 4 ∣ p * k := dvd_mul_of_dvd_right h4k p
          have hnorm_eq : (-1) ^ (p + 1) * α = (-4) ^ p * Algebra.norm L δ ^ 4 := by
            rw [← hnorm_γ, ← hδ, map_mul, map_pow]
            congr 1
            have hcard : Module.finrank L M = p := by
              rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C (n := p) α]
            rw [show (-4 : M) = algebraMap L M (-4) by rw [map_neg, map_ofNat],
              Algebra.norm_algebraMap, hcard]
          rcases hp.eq_two_or_odd with hp2 | hpodd
          · have hneg : -α = (2 * Algebra.norm L δ) ^ 4 := by
              have h1 : (-1 : L) ^ (2 + 1) * α = (-4 : L) ^ 2 * Algebra.norm L δ ^ 4 := by
                simpa [hp2] using hnorm_eq
              linear_combination h1
            set c : L := 2 * Algebra.norm L δ
            have hc0 : c ≠ 0 := by
              intro hz
              rw [hz, zero_pow (by decide : 4 ≠ 0)] at hneg
              exact hα (neg_eq_zero.mp hneg)
            have hγ2 : γ ^ 2 = algebraMap L M α := by simpa [hp2] using hγ_pow
            let ι : M := γ * algebraMap L M (c ^ 2)⁻¹
            have hι2 : ι ^ 2 = -1 := by
              have hα_eq : α = -(c ^ 4) := by linear_combination -hneg
              have hprod : α * ((c ^ 2)⁻¹) ^ 2 = -1 := by
                rw [hα_eq]
                field_simp [hc0]
              calc
                ι ^ 2 = γ ^ 2 * (algebraMap L M (c ^ 2)⁻¹) ^ 2 := by simp [ι, mul_pow]
                _ = algebraMap L M α * algebraMap L M (((c ^ 2)⁻¹) ^ 2) := by
                  rw [hγ2, ← map_pow]
                _ = algebraMap L M (α * ((c ^ 2)⁻¹) ^ 2) := by rw [← map_mul]
                _ = -1 := by rw [hprod, map_neg, map_one]
            have h1ι : (1 + ι) ^ 4 = -4 := by
              have h1 : (1 + ι) ^ 2 = 2 * ι := by linear_combination hι2
              calc
                (1 + ι) ^ 4 = ((1 + ι) ^ 2) ^ 2 := by ring
                _ = (2 * ι) ^ 2 := by rw [h1]
                _ = 4 * ι ^ 2 := by ring
                _ = -4 := by rw [hι2]; ring
            have hsq : ∃ u : M, u ^ 2 = γ := by
              refine ⟨(1 + ι) ^ 2 * δ ^ 2, ?_⟩
              calc
                ((1 + ι) ^ 2 * δ ^ 2) ^ 2 = (1 + ι) ^ 4 * δ ^ 4 := by ring
                _ = -4 * δ ^ 4 := by rw [h1ι]
                _ = γ := hδ
            obtain ⟨b, hb⟩ := hsq_of_two hp2 hsq
            exact hfour h4r b hb
          · obtain ⟨t, ht⟩ : Odd p := Nat.odd_iff.mpr hpodd
            have hp1_even : Even (p + 1) := ⟨t + 1, by omega⟩
            rw [hp1_even.neg_one_pow, one_mul] at hnorm_eq
            have hpow4 : (-4 : L) ^ p = -4 * ((2 : L) ^ t) ^ 4 := by
              rw [ht, pow_add, pow_one, pow_mul]
              have h16 : (-4 : L) ^ 2 = 2 ^ 4 := by norm_num
              rw [h16, ← pow_mul, mul_comm 4 t, pow_mul]
              ring
            rw [hpow4] at hnorm_eq
            refine hfour h4r (2 ^ t * Algebra.norm L δ) ?_
            linear_combination -hnorm_eq

private theorem isPrimitive_expand_int {f : ℤ[X]} (hf : f.IsPrimitive) {r : ℕ} (hr : 0 < r) :
    (expand ℤ r f).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hf ⊢
  intro a ha
  apply hf
  rw [Polynomial.C_dvd_iff_dvd_coeff] at ha ⊢
  intro n
  have := ha (r * n)
  rwa [coeff_expand_mul' hr] at this

/-- **Capelli's theorem for $f(x^r)$.** Let $f \in \mathbb{Z}[x]$ be irreducible in
$\mathbb{Z}[x]$ and let $r \ge 2$ be an integer. Then $f(x^r)$ is reducible if and only if
either $f(x^p)$ is reducible for some prime $p$ dividing $r$, or $4$ divides $r$ and
$f(x^4)$ is reducible. Here reducible means not irreducible in $\mathbb{Z}[x]$.

Source: Pradipto Banerjee and Amit Kundu, "On an
Irreducibility Question Concerning Palindromic
Non-cyclotomic 0,1-Polynomials", Theorem 1.2 (Capelli;
the root-theoretic equivalents stated there are
omitted). -/
theorem not_irreducible_comp_pow_iff (f : ℤ[X]) (r : ℕ)
    (hirr : Irreducible f) (hr : 2 ≤ r) :
    ¬ Irreducible (f.comp (X ^ r)) ↔
      (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ ¬ Irreducible (f.comp (X ^ p))) ∨
        (4 ∣ r ∧ ¬ Irreducible (f.comp (X ^ 4))) := by
  have hr0 : 0 < r := by omega
  -- Helper: divisibility transfers reducibility downward.
  have htransfer : ∀ d : ℕ, 0 < d → d ∣ r →
      ¬ Irreducible (f.comp (X ^ d)) → ¬ Irreducible (f.comp (X ^ r)) := by
    intro d hd hdr hred hfr
    obtain ⟨k, hk⟩ := hdr
    have hk0 : 0 < k := by
      by_contra h
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    have hcomp : f.comp (X ^ r) = expand ℤ k (f.comp (X ^ d)) := by
      rw [← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow, ← expand_mul, hk, mul_comm]
    let _ := isLocalHom_expand ℤ hd
    let _ := isLocalHom_expand ℤ hk0
    have hnu : ¬ IsUnit (f.comp (X ^ d)) := by
      rw [← expand_eq_comp_X_pow]
      exact fun hu => hirr.not_isUnit (IsUnit.of_map (expand ℤ d) f hu)
    obtain ⟨a, b, ha, hb, hab⟩ := (irreducible_or_factor hnu).resolve_left hred
    rw [hcomp, hab, map_mul] at hfr
    rcases hfr.isUnit_or_isUnit rfl with ha' | hb'
    · exact ha (IsUnit.of_map (expand ℤ k) a ha')
    · exact hb (IsUnit.of_map (expand ℤ k) b hb')
  constructor
  · intro hred
    -- Edge case 1: `f` has degree 0 (`f = C c`), so `f.comp (X ^ r) = f` is irreducible.
    rcases Nat.eq_zero_or_pos f.natDegree with hdeg0 | hdeg
    · exfalso
      apply hred
      rw [eq_C_of_natDegree_eq_zero hdeg0, C_comp]
      rwa [← eq_C_of_natDegree_eq_zero hdeg0]
    -- Edge case 2: `f.coeff 0 = 0`, so `X ∣ f`, hence `f = ±X`, so `f(X^p)` is reducible.
    by_cases hf0 : f.coeff 0 = 0
    · obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
      refine Or.inl ⟨p, hp, hpr, ?_⟩
      have hXdvd : X ∣ f := by
        rw [X_dvd_iff]
        exact hf0
      obtain ⟨u, hu⟩ := hXdvd
      have hu_unit : IsUnit u := (hirr.isUnit_or_isUnit hu).resolve_left
        (not_isUnit_of_natDegree_pos X (by simp))
      intro hirrp
      have hfac : f.comp (X ^ p) = X * (X ^ (p - 1) * u.comp (X ^ p)) := by
        rw [hu, mul_comp, X_comp, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.pos]
      rcases hirrp.isUnit_or_isUnit hfac with hX | hrest
      · exact not_isUnit_of_natDegree_pos X (by simp) hX
      · have hX1 : IsUnit (X ^ (p - 1) : ℤ[X]) := isUnit_of_mul_isUnit_left hrest
        exact not_isUnit_of_natDegree_pos (X ^ (p - 1))
          (by rw [natDegree_X_pow]; have := hp.two_le; omega) hX1
    -- Main case: `f.natDegree > 0` and `f.coeff 0 ≠ 0`.
    have hprim : f.IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro a ha
      obtain ⟨q, hq⟩ := ha
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [map_zero, zero_mul] at hq
        exact hirr.ne_zero hq
      have hq_deg : q.natDegree = f.natDegree := by
        rw [hq, natDegree_C_mul ha0]
      have hq_nu : ¬ IsUnit q := not_isUnit_of_natDegree_pos q (hq_deg ▸ hdeg)
      exact isUnit_C.mp ((hirr.isUnit_or_isUnit hq).resolve_right hq_nu)
    let F : ℚ[X] := f.map (Int.castRingHom ℚ)
    have hF_irr : Irreducible F :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr
    have hirr_iff : ∀ k : ℕ, 0 < k →
        (Irreducible (f.comp (X ^ k)) ↔ Irreducible (F.comp (X ^ k))) := by
      intro k hk
      have hpk : (f.comp (X ^ k)).IsPrimitive := by
        rw [← expand_eq_comp_X_pow]
        exact isPrimitive_expand_int hprim hk
      rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hpk]
      have hmap : (f.comp (X ^ k)).map (Int.castRingHom ℚ) = F.comp (X ^ k) := by
        simp [F, map_comp]
      rw [hmap]
    have : Fact (Irreducible F) := ⟨hF_irr⟩
    let L := AdjoinRoot F
    let α : L := AdjoinRoot.root F
    have hα0 : α ≠ 0 := by
      intro hz
      have h1 : eval₂ (AdjoinRoot.of F) α F = 0 := AdjoinRoot.eval₂_root F
      rw [hz, eval₂_at_zero] at h1
      have h3 : F.coeff 0 = 0 := (AdjoinRoot.of F).injective (by simpa using h1)
      have h4 : (f.coeff 0 : ℚ) = 0 := by simpa [F] using h3
      exact hf0 (Int.cast_eq_zero.mp h4)
    have hred_q : ¬ @Irreducible L[X] _ (X ^ r - C α) := by
      intro hq
      apply hred
      rw [hirr_iff r hr0, irreducible_comp_X_pow_iff_adjoinRoot hF_irr hr0]
      exact hq
    by_contra hnone
    push Not at hnone
    obtain ⟨hno_p, hno_4⟩ := hnone
    apply hred_q
    apply vahlen_capelli r hr0 α hα0
    · intro p hp hpr b hb
      have hFp : Irreducible (F.comp (X ^ p)) :=
        (hirr_iff p hp.pos).mp (hno_p p hp hpr)
      have hXp : @Irreducible L[X] _ (X ^ p - C α) :=
        (irreducible_comp_X_pow_iff_adjoinRoot hF_irr hp.pos).mp hFp
      have hdvd : (X - C b : L[X]) ∣ (X ^ p - C α) := by
        rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_C, hb, sub_self]
      obtain ⟨s, hs⟩ := hdvd
      rcases hXp.isUnit_or_isUnit hs with h1 | h2
      · exact not_isUnit_of_natDegree_pos (X - C b) (by simp) h1
      · have hdeg_s : s.natDegree = p - 1 := by
          have hs0 : s ≠ 0 := by
            rintro rfl
            rw [mul_zero] at hs
            exact (monic_X_pow_sub_C α hp.ne_zero).ne_zero hs
          have h1 : (X ^ p - C α : L[X]).natDegree = (X - C b : L[X]).natDegree + s.natDegree := by
            rw [hs, natDegree_mul (X_sub_C_ne_zero b) hs0]
          rw [natDegree_X_pow_sub_C, natDegree_X_sub_C] at h1
          omega
        exact not_isUnit_of_natDegree_pos s (by have := hp.two_le; omega) h2
    · intro h4r b hb
      have hF4 : Irreducible (F.comp (X ^ 4)) :=
        (hirr_iff 4 (by decide)).mp (hno_4 h4r)
      have hX4 : @Irreducible L[X] _ (X ^ 4 - C α) :=
        (irreducible_comp_X_pow_iff_adjoinRoot hF_irr (by decide)).mp hF4
      have hfac : (X ^ 4 - C α : L[X]) =
          (X ^ 2 + C (2 * b) * X + C (2 * b ^ 2)) *
            (X ^ 2 - C (2 * b) * X + C (2 * b ^ 2)) := by
        rw [← hb]
        simp only [map_neg, map_mul, map_ofNat, map_pow]
        ring
      have hdeg_pos : ∀ c : L,
          0 < (X ^ 2 + C c * X + C (2 * b ^ 2) : L[X]).natDegree := by
        intro c
        have h1 : (C c * X + C (2 * b ^ 2) : L[X]).natDegree < (X ^ 2 : L[X]).natDegree := by
          rw [natDegree_X_pow]
          have hcx : (C c * X : L[X]).natDegree ≤ 1 := by
            calc
              (C c * X : L[X]).natDegree ≤ (C c : L[X]).natDegree + (X : L[X]).natDegree :=
                natDegree_mul_le
              _ = 1 := by simp
          calc
            (C c * X + C (2 * b ^ 2) : L[X]).natDegree ≤
                max (C c * X).natDegree (C (2 * b ^ 2)).natDegree := natDegree_add_le _ _
            _ ≤ 1 := max_le hcx (by rw [natDegree_C]; exact Nat.zero_le 1)
            _ < 2 := by decide
        rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
        decide
      rcases hX4.isUnit_or_isUnit hfac with h1 | h2
      · exact not_isUnit_of_natDegree_pos _ (hdeg_pos (2 * b)) h1
      · have heq : (X ^ 2 - C (2 * b) * X + C (2 * b ^ 2) : L[X]) =
            X ^ 2 + C (-(2 * b)) * X + C (2 * b ^ 2) := by
          simp only [map_neg, neg_mul]
          ring
        rw [heq] at h2
        exact not_isUnit_of_natDegree_pos _ (hdeg_pos (-(2 * b))) h2
  · rintro (⟨p, hp, hpr, hred⟩ | ⟨h4r, hred⟩)
    · exact htransfer p hp.pos hpr hred
    · exact htransfer 4 (by decide) h4r hred

/-! ### Helper lemmas for Theorem 1.1 -/

private theorem exists_eq_cyclotomic_of_dvd_int {f : ℤ[X]} {n : ℕ} (hn : 0 < n)
    (hirr : Irreducible f) (hmonic : f.Monic) (hdvd : f ∣ X ^ n - 1) :
    ∃ d, 0 < d ∧ f = cyclotomic d ℤ := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hn] at hdvd
  obtain ⟨d, hd, hfd⟩ := (hirr.prime.dvd_finsetProd_iff _).mp hdvd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  exact ⟨d, hd0, eq_of_monic_of_associated hmonic (cyclotomic.monic d ℤ)
    (hirr.associated_of_dvd (cyclotomic.irreducible hd0) hfd)⟩

private theorem eval_neg_one_ne_zero_of_noncyclotomic {f : ℤ[X]}
    (hirr : Irreducible f) (hmonic : f.Monic) (hnc : IsNoncyclotomic f) :
    f.eval (-1) ≠ 0 := by
  intro h0
  have hdvd : (X + 1 : ℤ[X]) ∣ f := by
    rw [show (X + 1 : ℤ[X]) = X - C (-1) by simp, dvd_iff_isRoot]
    exact h0
  have hphi2 : cyclotomic 2 ℤ = X + 1 := cyclotomic_two ℤ
  have hEq : f = cyclotomic 2 ℤ :=
    eq_of_monic_of_associated hmonic (cyclotomic.monic 2 ℤ)
      ((cyclotomic.irreducible (by decide : 0 < 2)).associated_of_dvd hirr (hphi2 ▸ hdvd)).symm
  exact hnc 2 (by decide) hEq

private theorem even_natDegree_of_reciprocal_noncyclotomic {f : ℤ[X]}
    (hirr : Irreducible f) (hmonic : f.Monic) (hrec : IsReciprocalPoly f)
    (hnc : IsNoncyclotomic f) : Even f.natDegree := by
  rcases Nat.even_or_odd f.natDegree with hev | hodd
  · exact hev
  · exact absurd (eval_neg_one_eq_zero_of_reciprocal_odd hrec hodd)
      (eval_neg_one_ne_zero_of_noncyclotomic hirr hmonic hnc)

private theorem exists_irreducible_comp_neg_X_factor {f : ℤ[X]} (hirr : Irreducible f)
    (hf0 : f.coeff 0 = 1) (hpos : 0 < f.natDegree)
    (hred : ¬ Irreducible (f.comp (X ^ 2))) :
    ∃ g : ℤ[X], Irreducible g ∧ f.comp (X ^ 2) = g * g.comp (-X) := by
  have hnonunit : ¬ IsUnit (f.comp (X ^ 2)) := by
    rw [← expand_eq_comp_X_pow]
    apply not_isUnit_of_natDegree_pos
    rw [natDegree_expand]
    exact Nat.mul_pos hpos two_pos
  obtain ⟨a, b, ha, hb, hab⟩ := (irreducible_or_factor hnonunit).resolve_left hred
  have hab0 : a.coeff 0 * b.coeff 0 = 1 := by
    simpa [← expand_eq_comp_X_pow, coeff_expand two_pos, mul_coeff_zero, hf0]
      using (congrArg (fun p : ℤ[X] => p.coeff 0) hab).symm
  have hunit : IsUnit (a.coeff 0 * b.coeff 0) := hab0.symm ▸ isUnit_one
  let N (p : ℤ[X]) : ℤ[X] := (p * p.comp (-X)).contract 2
  have hN (p : ℤ[X]) : expand ℤ 2 (N p) = p * p.comp (-X) := by
    apply expand_contract_of_comp_neg_X_eq
    rw [mul_comp, comp_neg_X_comp_neg_X, mul_comm]
  have hN0 (p : ℤ[X]) (hp : IsUnit (p.coeff 0)) : (N p).coeff 0 = 1 := by
    have hconst : (p.comp (-X)).coeff 0 = p.coeff 0 := by
      simp [coeff_zero_eq_eval_zero, eval_comp]
    change ((p * p.comp (-X)).contract 2).coeff 0 = 1
    rw [coeff_contract two_ne_zero, zero_mul, mul_coeff_zero, hconst, ← pow_two]
    exact Int.isUnit_sq hp
  have hNnonunit (p : ℤ[X]) (hp : ¬ IsUnit p) : ¬ IsUnit (N p) := by
    intro hu
    have hu' := hu.map (expand ℤ 2)
    rw [hN] at hu'
    exact hp (isUnit_of_mul_isUnit_left hu')
  have hNmul (p q : ℤ[X]) : N (p * q) = N p * N q := by
    apply expand_injective (R := ℤ) two_pos
    rw [map_mul, hN, hN, hN, mul_comp]
    ring
  have hN_irr (p : ℤ[X]) (hp : f.comp (X ^ 2) = p * p.comp (-X)) : Irreducible p := by
    have hp_nu : ¬ IsUnit p := by
      intro hu
      have hu' : IsUnit (p.comp (-X)) := by
        obtain ⟨u, rfl⟩ := hu
        obtain ⟨z, hz, hzu⟩ := Polynomial.isUnit_iff.mp u.isUnit
        rw [← hzu, C_comp]
        exact isUnit_C.mpr hz
      exact hnonunit (hp ▸ hu.mul hu')
    refine ⟨hp_nu, fun u v huv => ?_⟩
    have hNp : N p = f := by
      apply expand_injective (R := ℤ) two_pos
      rw [hN, expand_eq_comp_X_pow, hp]
    have hfac : f = N u * N v := by rw [← hNp, huv, hNmul]
    rcases hirr.isUnit_or_isUnit hfac with hNu | hNv
    · left
      by_contra hnu
      exact hNnonunit u hnu hNu
    · right
      by_contra hnv
      exact hNnonunit v hnv hNv
  have heq_dvd (x y : ℤ[X]) (hx0 : x.coeff 0 = 1) (hy : ¬ IsUnit y)
      (hxy : f ^ 2 = x * y) (hdiv : f ∣ x) : x = f := by
    obtain ⟨u, rfl⟩ := hdiv
    have hfu : f = u * y :=
      mul_left_cancel₀ hirr.ne_zero (by simpa only [pow_two, mul_assoc] using hxy)
    have hu := (hirr.isUnit_or_isUnit hfu).resolve_right hy
    obtain ⟨z, -, rfl⟩ := Polynomial.isUnit_iff.mp hu
    have hz : z = 1 := by simpa [coeff_mul_C, hf0] using hx0
    simp [hz]
  have hsq : f ^ 2 = N a * N b := by
    apply expand_injective (R := ℤ) two_pos
    rw [map_pow, map_mul, hN a, hN b, expand_eq_comp_X_pow]
    have hfixed : (f.comp (X ^ 2)).comp (-X) = f.comp (X ^ 2) := by
      rw [comp_assoc, pow_comp, X_comp, neg_sq]
    calc
      (f.comp (X ^ 2)) ^ 2 = f.comp (X ^ 2) * (f.comp (X ^ 2)).comp (-X) := by
        rw [hfixed, pow_two]
      _ = _ := by rw [hab, mul_comp]; ring
  have hdiv : f ∣ N a * N b := hsq ▸ dvd_pow_self f two_ne_zero
  rcases hirr.prime.dvd_mul.mp hdiv with h | h
  · have heq := heq_dvd (N a) (N b)
      (hN0 a (isUnit_of_mul_isUnit_left hunit)) (hNnonunit b hb) hsq h
    have hfa : f.comp (X ^ 2) = a * a.comp (-X) := by rw [← hN, heq, expand_eq_comp_X_pow]
    exact ⟨a, hN_irr a hfa, hfa⟩
  · have heq := heq_dvd (N b) (N a)
      (hN0 b (isUnit_of_mul_isUnit_right hunit)) (hNnonunit a ha)
      (by rw [mul_comm, ← hsq]) h
    have hfb : f.comp (X ^ 2) = b * b.comp (-X) := by rw [← hN, heq, expand_eq_comp_X_pow]
    exact ⟨b, hN_irr b hfb, hfb⟩

private theorem isReciprocal_factor_of_comp_sq {f g : ℤ[X]} {m : ℕ}
    (h01 : IsZeroOnePoly f) (hrec : IsReciprocalPoly f) (hdeg : f.natDegree = 2 * m)
    (hm : 0 < m) (hmonic : f.Monic) (hgirr : Irreducible g)
    (hfg : f.comp (X ^ 2) = g * g.comp (-X)) :
    IsReciprocalPoly g ∧ g.natDegree = 2 * m := by
  have hg0 : g ≠ 0 := hgirr.ne_zero
  have hgneg_deg : (g.comp (-X)).natDegree = g.natDegree := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have hgneg0 : g.comp (-X) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hfg
    have hne : f.comp (X ^ 2) ≠ 0 := by
      rw [← expand_eq_comp_X_pow]
      intro h0
      exact hmonic.ne_zero (expand_injective (R := ℤ) two_pos (by simpa using h0))
    exact hne hfg
  have hgdeg : g.natDegree = 2 * m := by
    have h1 : (f.comp (X ^ 2)).natDegree = 4 * m := by
      rw [← expand_eq_comp_X_pow, natDegree_expand, hdeg]; ring
    rw [hfg, natDegree_mul hg0 hgneg0, hgneg_deg] at h1
    omega
  have hf0 : f.coeff 0 = 1 := by
    rw [← (isReciprocalPoly_iff f).mp hrec, coeff_zero_reverse]
    exact hmonic.leadingCoeff
  have hgc0_sq : g.coeff 0 ^ 2 = 1 := by
    have h1 := congrArg (fun p : ℤ[X] => p.coeff 0) hfg
    have hconst : (g.comp (-X)).coeff 0 = g.coeff 0 := by
      simp [coeff_zero_eq_eval_zero, eval_comp]
    rw [← expand_eq_comp_X_pow, coeff_expand two_pos, ite_eq_left (dvd_zero 2),
      Nat.zero_div, hf0, mul_coeff_zero, hconst, ← pow_two] at h1
    exact h1.symm
  have hglc_sq : g.leadingCoeff ^ 2 = 1 := by
    have h1 := congrArg leadingCoeff hfg
    have hflc : (f.comp (X ^ 2)).leadingCoeff = 1 := by
      rw [← expand_eq_comp_X_pow]
      exact (hmonic.expand two_pos).leadingCoeff
    have hgnlc : (g.comp (-X)).leadingCoeff = g.leadingCoeff := by
      rw [leadingCoeff, hgneg_deg, show (-X : ℤ[X]) = C (-1) * X by simp,
        comp_C_mul_X_coeff, hgdeg, (show Even (2 * m) from ⟨m, by omega⟩).neg_one_pow, mul_one,
        ← hgdeg, coeff_natDegree]
    rw [hflc, leadingCoeff_mul, hgnlc, ← pow_two] at h1
    exact h1.symm
  have hgc0_ne : g.coeff 0 ≠ 0 := by
    intro hz; rw [hz] at hgc0_sq; norm_num at hgc0_sq
  have hrev_deg : g.reverse.natDegree = 2 * m := by
    apply le_antisymm (hgdeg ▸ reverse_natDegree_le_self g)
    rw [← hgdeg]
    apply le_natDegree_of_ne_zero
    rwa [coeff_reverse, revAt_le le_rfl, Nat.sub_self]
  have hf_rev : (f.comp (X ^ 2)).reverse = f.comp (X ^ 2) := by
    ext i
    rw [coeff_reverse, ← expand_eq_comp_X_pow, natDegree_expand, hdeg]
    by_cases hi : i ≤ 4 * m
    · rw [show 2 * m * 2 = 4 * m by ring, revAt_le hi, coeff_expand two_pos, coeff_expand two_pos]
      split_ifs with h1 h2 h2
      · have hsymm : f.coeff (2 * m - i / 2) = f.coeff (i / 2) := by
          rw [← revAt_le (by omega : i / 2 ≤ 2 * m), ← hdeg, ← coeff_reverse,
            (isReciprocalPoly_iff f).mp hrec]
        rw [show (4 * m - i) / 2 = 2 * m - i / 2 by omega, hsymm]
      · omega
      · omega
      · rfl
    · rw [show 2 * m * 2 = 4 * m by ring, revAt_eq_self_of_lt (by omega : 4 * m < i)]
  have hrev_mul : (g * g.comp (-X)).reverse = g.reverse * (g.comp (-X)).reverse := by
    exact reverse_mul_of_domain g (g.comp (-X))
  have hrev_neg : (g.comp (-X)).reverse = g.reverse.comp (-X) := by
    ext i
    rw [coeff_reverse, hgneg_deg, show (-X : ℤ[X]) = C (-1) * X by simp,
      comp_C_mul_X_coeff, comp_C_mul_X_coeff, coeff_reverse]
    by_cases hi : i ≤ g.natDegree
    · rw [revAt_le hi, hgdeg]
      congr 1
      rcases Nat.even_or_odd i with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have h1 : Even (2 * m - (t + t)) := ⟨m - t, by omega⟩
        have h2 : Even (t + t) := ⟨t, rfl⟩
        rw [h1.neg_one_pow, h2.neg_one_pow]
      · have h1 : Odd (2 * m - (2 * t + 1)) := ⟨m - t - 1, by omega⟩
        have h2 : Odd (2 * t + 1) := ⟨t, rfl⟩
        rw [h1.neg_one_pow, h2.neg_one_pow]
    · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hdvd : g ∣ g.reverse * g.reverse.comp (-X) := by
    rw [← hrev_neg, ← hrev_mul, ← hfg, hf_rev, hfg]
    exact dvd_mul_right g _
  have hcase : g ∣ g.reverse ∨ g.comp (-X) ∣ g.reverse := by
    rcases hgirr.prime.dvd_mul.mp hdvd with h1 | h2
    · exact Or.inl h1
    · right
      obtain ⟨q, hq⟩ := h2
      refine ⟨q.comp (-X), ?_⟩
      have := congrArg (fun p : ℤ[X] => p.comp (-X)) hq
      simpa [mul_comp, comp_neg_X_comp_neg_X] using this
  have hpm : ∀ p : ℤ[X], p.natDegree = 2 * m → p.leadingCoeff ^ 2 = 1 → p ∣ g.reverse →
      g.reverse = p ∨ g.reverse = -p := by
    intro p hpdeg hplc ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      rintro rfl; rw [mul_zero] at hq
      have : g.reverse ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hrev_deg; omega
      exact this hq
    have hp0 : p ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hpdeg; omega
    have hqdeg : q.natDegree = 0 := by
      have h1 : g.reverse.natDegree = p.natDegree + q.natDegree := by
        rw [hq, natDegree_mul hp0 hq0]
      omega
    have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqdeg
    have hglc_rev : g.reverse.leadingCoeff = g.coeff 0 := by
      rw [leadingCoeff, hrev_deg, ← hgdeg, coeff_reverse, revAt_le le_rfl, Nat.sub_self]
    have hqlc : q.coeff 0 ^ 2 = 1 := by
      have h1 := congrArg leadingCoeff hq
      rw [leadingCoeff_mul, hglc_rev, hqC, leadingCoeff_C] at h1
      have h2 : g.coeff 0 ^ 2 = (p.leadingCoeff * q.coeff 0) ^ 2 := by rw [h1]
      rw [hgc0_sq, mul_pow, hplc, one_mul] at h2
      exact h2.symm
    rcases sq_eq_one_iff.mp hqlc with h1 | h1
    · left; rw [hq, hqC, h1, map_one, mul_one]
    · right; rw [hq, hqC, h1, map_neg, map_one, mul_neg_one]
  have hf1_pos : 0 < f.eval 1 := by
    rw [eval_eq_sum_range, hdeg]
    have hnonneg : ∀ i ∈ Finset.range (2 * m + 1), 0 ≤ f.coeff i * 1 ^ i := by
      intro i _; simp only [one_pow, mul_one]
      rcases h01 i with h | h <;> omega
    have hmem : 0 ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
    have h0pos : 0 < f.coeff 0 * 1 ^ 0 := by simp [hf0]
    exact Finset.sum_pos' hnonneg ⟨0, hmem, h0pos⟩
  have hf1_eq : f.eval 1 = g.eval 1 * g.eval (-1) := by
    have h1 := congrArg (eval 1) hfg
    simpa [eval_comp] using h1
  rcases hcase with h1 | h2
  · rcases hpm g hgdeg hglc_sq h1 with hpos | hneg
    · exact ⟨hpos, hgdeg⟩
    · exfalso
      have h1 := congrArg (eval 1) hneg
      rw [eval_one_reverse, eval_neg] at h1
      have hg1 : g.eval 1 = 0 := by omega
      rw [hg1, zero_mul] at hf1_eq
      omega
  · have hgnlc_sq : (g.comp (-X)).leadingCoeff ^ 2 = 1 := by
      rw [leadingCoeff, hgneg_deg, show (-X : ℤ[X]) = C (-1) * X by simp,
        comp_C_mul_X_coeff, hgdeg, (show Even (2 * m) from ⟨m, by omega⟩).neg_one_pow, mul_one,
        ← hgdeg, coeff_natDegree]
      exact hglc_sq
    rcases hpm (g.comp (-X)) (hgneg_deg.trans hgdeg) hgnlc_sq h2 with hpos | hneg
    · exfalso
      -- Coefficient of `X ^ (2 * m)` in `g * g(-X)` equals `∑ g_i ^ 2 ≥ 2 > 1 ≥ f_m`.
      have hsymm_g : ∀ i ≤ 2 * m, g.coeff (2 * m - i) = g.coeff i * (-1) ^ i := by
        intro i hi
        have := congrArg (fun p : ℤ[X] => p.coeff i) hpos
        rw [coeff_reverse, hgdeg, revAt_le hi, show (-X : ℤ[X]) = C (-1) * X by simp,
          comp_C_mul_X_coeff] at this
        exact this
      have hcoeff2m : f.coeff m = ∑ i ∈ Finset.range (2 * m + 1), g.coeff i ^ 2 := by
        have hc := congrArg (fun p : ℤ[X] => p.coeff (2 * m)) hfg
        rw [← expand_eq_comp_X_pow, coeff_expand_mul' two_pos, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => g.coeff i * (g.comp (-X)).coeff j)] at hc
        rw [hc]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show (-X : ℤ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, hsymm_g i hi']
        have hpow : (-1 : ℤ) ^ i * (-1) ^ (2 * m - i) = 1 := by
          rw [← pow_add, show i + (2 * m - i) = 2 * m by omega,
            (show Even (2 * m) from ⟨m, by omega⟩).neg_one_pow]
        calc
          g.coeff i * (g.coeff i * (-1) ^ i * (-1) ^ (2 * m - i))
              = g.coeff i ^ 2 * ((-1) ^ i * (-1) ^ (2 * m - i)) := by ring
          _ = g.coeff i ^ 2 := by rw [hpow, mul_one]
      have hge2 : 2 ≤ ∑ i ∈ Finset.range (2 * m + 1), g.coeff i ^ 2 := by
        have hsub : ({0, 2 * m} : Finset ℕ) ⊆ Finset.range (2 * m + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
        have hsum_le : ∑ i ∈ ({0, 2 * m} : Finset ℕ), g.coeff i ^ 2 ≤
            ∑ i ∈ Finset.range (2 * m + 1), g.coeff i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sq_nonneg _
        rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 2 * m)] at hsum_le
        have htop_sq : g.coeff (2 * m) ^ 2 = 1 := by
          rw [← hgdeg, coeff_natDegree]; exact hglc_sq
        omega
      rcases h01 m with h | h <;> omega
    · exfalso
      have h1 := congrArg (eval 1) hneg
      rw [eval_one_reverse, eval_neg, eval_comp, eval_neg, eval_X] at h1
      rw [h1] at hf1_eq
      have : -g.eval (-1) * g.eval (-1) ≤ 0 := by nlinarith [sq_nonneg (g.eval (-1))]
      omega

/-! ### Even-multiplicity list machinery for mod-4 coefficient comparisons -/

private def pairSums : List ℕ → List ℕ
  | [] => []
  | a :: t => t.map (a + ·) ++ pairSums t

private noncomputable def polyOfList (L : List ℕ) : ℤ[X] :=
  (L.map fun i => (X ^ i : ℤ[X])).sum

private theorem polyOfList_append (L₁ L₂ : List ℕ) :
    polyOfList (L₁ ++ L₂) = polyOfList L₁ + polyOfList L₂ := by
  simp [polyOfList, List.map_append, List.sum_append]

private theorem X_pow_mul_polyOfList (ℓ : ℕ) (L : List ℕ) :
    (X ^ ℓ : ℤ[X]) * polyOfList L = polyOfList (L.map (ℓ + ·)) := by
  induction L with
  | nil => simp [polyOfList]
  | cons a t ih =>
    simp only [polyOfList, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    rw [← pow_add, ih]

private theorem polyOfList_sq (L : List ℕ) :
    polyOfList L ^ 2 =
      polyOfList (L.map (2 * ·)) + 2 * polyOfList (pairSums L) := by
  induction L with
  | nil => simp [polyOfList, pairSums]
  | cons a t ih =>
    have hcons : polyOfList (a :: t) = X ^ a + polyOfList t := by
      simp [polyOfList]
    have hcons2 : polyOfList ((a :: t).map (2 * ·)) = X ^ (2 * a) + polyOfList (t.map (2 * ·)) := by
      simp [polyOfList]
    rw [hcons, hcons2, pairSums, polyOfList_append, add_sq, ih, ← pow_mul, mul_comm a 2,
      mul_assoc, X_pow_mul_polyOfList]
    ring

private theorem polyOfList_comp_sq (L : List ℕ) :
    (polyOfList L).comp (X ^ 2) = polyOfList (L.map (2 * ·)) := by
  induction L with
  | nil => simp [polyOfList]
  | cons a t ih =>
    simp only [polyOfList, List.map_cons, List.sum_cons, add_comp, pow_comp, X_comp,
      ← pow_mul] at ih ⊢
    rw [ih, mul_comm 2 a]

private theorem coeff_polyOfList (L : List ℕ) (n : ℕ) :
    (polyOfList L).coeff n = (L.count n : ℤ) := by
  induction L with
  | nil => simp [polyOfList]
  | cons a t ih =>
    simp only [polyOfList, List.map_cons, List.sum_cons, coeff_add, coeff_X_pow] at ih ⊢
    rw [ih, List.count_cons]
    by_cases h : a = n
    · subst h; simp [add_comm]
    · simp [Ne.symm h, beq_false_of_ne h]

private def EvenCounts (L : List ℕ) : Prop :=
  ∀ n : ℕ, Even (L.count n)

private theorem evenCounts_of_mod4 {f fe fo : ℤ[X]} {ℓ : ℕ} {Le Lo : List ℕ}
    (hfe : fe = polyOfList Le) (hfo : fo = polyOfList Lo) (hℓ : Odd ℓ)
    (hdecomp : f = fe.comp (X ^ 2) + X ^ ℓ * fo.comp (X ^ 2))
    (hmod4 : (f.comp (X ^ 2)).map (Int.castRingHom (ZMod 4)) =
      (f * f.comp (-X)).map (Int.castRingHom (ZMod 4))) :
    EvenCounts (Lo.map (fun i => ℓ + 2 * i) ++ pairSums Le ++ (pairSums Lo).map (ℓ + ·)) := by
  have hfneg : f.comp (-X) = fe.comp (X ^ 2) - X ^ ℓ * fo.comp (X ^ 2) := by
    rw [hdecomp, add_comp, mul_comp, comp_assoc, comp_assoc, pow_comp, X_comp, neg_sq,
      pow_comp, X_comp, hℓ.neg_pow]
    ring
  have hmul : f * f.comp (-X) = (fe ^ 2 - X ^ ℓ * fo ^ 2).comp (X ^ 2) := by
    rw [hfneg, hdecomp]
    simp only [sub_comp, pow_comp, mul_comp, X_comp]
    ring
  have hmod4_f : f.map (Int.castRingHom (ZMod 4)) =
      (fe ^ 2 - X ^ ℓ * fo ^ 2).map (Int.castRingHom (ZMod 4)) := by
    apply expand_injective (R := ZMod 4) two_pos
    rw [← map_expand, ← map_expand, expand_eq_comp_X_pow, expand_eq_comp_X_pow, hmod4, hmul]
  have hdiff : f - (fe ^ 2 - X ^ ℓ * fo ^ 2) =
      2 * (polyOfList (Lo.map (fun i => ℓ + 2 * i)) - polyOfList (pairSums Le) +
        polyOfList ((pairSums Lo).map (ℓ + ·))) := by
    have hcomp_o : X ^ ℓ * polyOfList (Lo.map (2 * ·)) =
        polyOfList (Lo.map (fun i => ℓ + 2 * i)) := by
      rw [X_pow_mul_polyOfList, List.map_map]
      rfl
    have hpair_o : X ^ ℓ * (2 * polyOfList (pairSums Lo)) =
        2 * polyOfList ((pairSums Lo).map (ℓ + ·)) := by
      rw [mul_left_comm, X_pow_mul_polyOfList]
    rw [hdecomp, hfe, hfo, polyOfList_comp_sq, polyOfList_comp_sq, polyOfList_sq, polyOfList_sq,
      mul_add, hcomp_o, hpair_o]
    ring
  intro n
  have h0 : ((f - (fe ^ 2 - X ^ ℓ * fo ^ 2)).map (Int.castRingHom (ZMod 4))).coeff n = 0 := by
    rw [Polynomial.map_sub, hmod4_f, sub_self, coeff_zero]
  rw [coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  rw [hdiff, show (2 : ℤ[X]) = C 2 by simp, coeff_C_mul, coeff_add, coeff_sub,
    coeff_polyOfList, coeff_polyOfList, coeff_polyOfList] at h0
  obtain ⟨q, hq⟩ := h0
  rw [List.count_append, List.count_append]
  refine ⟨((Lo.map (fun i => ℓ + 2 * i)).count n + (pairSums Le).count n +
    ((pairSums Lo).map (ℓ + ·)).count n) / 2, ?_⟩
  omega

private theorem evenCounts_of_perm {L₁ L₂ : List ℕ} (hp : L₁.Perm L₂) (h : EvenCounts L₁) :
    EvenCounts L₂ := fun n => by rw [← hp.count_eq]; exact h n

private theorem evenCounts_cons_cons {a b : ℕ} {L : List ℕ} (hab : a = b)
    (h : EvenCounts (a :: b :: L)) : EvenCounts L := by
  subst hab
  intro n
  have hn := h n
  rw [List.count_cons, List.count_cons] at hn
  obtain ⟨k, hk⟩ := hn
  by_cases han : a = n
  · subst han
    simp only [beq_self_eq_true, ite_true] at hk
    exact ⟨k - 1, by omega⟩
  · simp only [beq_false_of_ne han, Bool.false_eq_true, ite_false, Nat.add_zero] at hk
    exact ⟨k, hk⟩

private theorem evenCounts_mem_of_cons {a : ℕ} {L : List ℕ} (h : EvenCounts (a :: L)) :
    a ∈ L := by
  have ha := h a
  rw [List.count_cons_self] at ha
  obtain ⟨k, hk⟩ := ha
  have hpos : 0 < L.count a := by omega
  exact List.count_pos_iff.mp hpos

private theorem evenCounts_of_eq_count {L₁ L₂ : List ℕ} (h : EvenCounts L₁)
    (heq : ∀ n, L₁.count n % 2 = L₂.count n % 2) : EvenCounts L₂ := by
  intro n
  rw [Nat.even_iff, ← heq n, ← Nat.even_iff]
  exact h n

private theorem evenCounts_mem {a : ℕ} {L : List ℕ} (h : EvenCounts (a :: L)) : a ∈ L :=
  evenCounts_mem_of_cons h

private theorem evenCounts_lt_filter {m : ℕ} {L₁ L₂ : List ℕ} (h : EvenCounts L₁)
    (hsub : ∀ n < m, L₁.count n = L₂.count n) (hlt : ∀ x ∈ L₂, x < m) : EvenCounts L₂ := by
  intro n
  by_cases hn : n < m
  · rw [← hsub n hn]; exact h n
  · rw [List.count_eq_zero.mpr (fun hmem => hn (hlt n hmem))]
    exact ⟨0, rfl⟩

private theorem even_length_of_evenCounts {L : List ℕ} (h : EvenCounts L) :
    Even L.length := by
  have hsum : ∀ M : List ℕ, M.length = ∑ n ∈ M.toFinset, M.count n := by
    intro M
    induction M with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a ∈ t
      · have hset : (a :: t).toFinset = t.toFinset := by
          ext x; simp only [List.mem_toFinset, List.mem_cons]
          exact ⟨fun hx => hx.elim (fun h => h ▸ ha) id, Or.inr⟩
        rw [List.length_cons, hset, ih]
        have hmem : a ∈ t.toFinset := List.mem_toFinset.mpr ha
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem,
          List.count_cons_self]
        have heq : ∑ x ∈ t.toFinset.erase a, (a :: t).count x =
            ∑ x ∈ t.toFinset.erase a, t.count x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [List.count_cons, beq_false_of_ne (Finset.ne_of_mem_erase hx).symm]
          simp
        rw [heq]; omega
      · have hset : (a :: t).toFinset = insert a t.toFinset := by
          ext x; simp [List.mem_toFinset]
        have hnot : a ∉ t.toFinset := by simpa [List.mem_toFinset] using ha
        rw [List.length_cons, hset, Finset.sum_insert hnot, List.count_cons_self,
          List.count_eq_zero.mpr ha, ih]
        have heq : ∑ x ∈ t.toFinset, (a :: t).count x = ∑ x ∈ t.toFinset, t.count x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : a ≠ x := fun h => ha (h ▸ List.mem_toFinset.mp hx)
          rw [List.count_cons, beq_false_of_ne hne]
          simp
        rw [heq]; omega
  rw [hsum L]
  exact Finset.even_sum _ fun n _ => h n

private theorem evenCounts_pair_eq {a b : ℕ} (h : EvenCounts [a, b]) : a = b := by
  have := evenCounts_mem_of_cons h
  simpa using this

private theorem evenCounts_quad_cases {a b c d : ℕ} (h : EvenCounts [a, b, c, d]) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hmem := evenCounts_mem_of_cons h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hab | hac | had
  · exact Or.inl ⟨hab, evenCounts_pair_eq (evenCounts_cons_cons hab h)⟩
  · have h' : EvenCounts [a, c, b, d] :=
      evenCounts_of_perm (List.Perm.cons a (List.Perm.swap c b [d])) h
    exact Or.inr (Or.inl ⟨hac, evenCounts_pair_eq (evenCounts_cons_cons hac h')⟩)
  · have h' : EvenCounts [a, d, b, c] := by
      refine evenCounts_of_perm ?_ h
      exact List.Perm.cons a (List.Perm.trans (List.Perm.cons b (List.Perm.swap d c []))
        (List.Perm.swap d b [c]))
    exact Or.inr (Or.inr ⟨had, evenCounts_pair_eq (evenCounts_cons_cons had h')⟩)

/-! ### Support extraction for reciprocal `0,1`-polynomials -/

private theorem eval_one_eq_card_support_of_zeroOne {p : ℤ[X]} (h01 : IsZeroOnePoly p) :
    p.eval 1 = (p.support.card : ℤ) := by
  rw [eval_eq_sum]
  change ∑ i ∈ p.support, p.coeff i * 1 ^ i = (p.support.card : ℤ)
  trans ∑ _i ∈ p.support, (1 : ℤ)
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [one_pow, mul_one]
    exact (h01 i).resolve_left (mem_support_iff.mp hi)
  · simp

private theorem polyOfList_eq_of_support {p : ℤ[X]} (h01 : IsZeroOnePoly p)
    {L : List ℕ} (hnd : L.Nodup) (hsupp : ∀ i, i ∈ p.support ↔ i ∈ L) :
    p = polyOfList L := by
  ext n
  rw [coeff_polyOfList]
  by_cases hn : n ∈ L
  · rw [List.count_eq_one_of_mem hnd hn]
    have hmem : n ∈ p.support := (hsupp n).mpr hn
    exact (h01 n).resolve_left (mem_support_iff.mp hmem)
  · rw [List.count_eq_zero.mpr hn]
    have hnot : n ∉ p.support := fun h => hn ((hsupp n).mp h)
    exact Polynomial.notMem_support_iff.mp hnot

private theorem reciprocal_support_decomp {p : ℤ[X]} {d : ℕ}
    (hrec : IsReciprocalPoly p) (hdeg : p.natDegree = d) (hd : 0 < d) :
    let S := p.support.filter (fun i => 0 < i ∧ 2 * i < d)
    let a := if Even d ∧ d / 2 ∈ p.support then 1 else 0
    p.support.card = 2 + 2 * S.card + a ∧
      (∀ i, i ∈ p.support ↔
        i = 0 ∨ i = d ∨ i ∈ S ∨ (d - i ∈ S ∧ i ≤ d) ∨
          (Even d ∧ d / 2 ∈ p.support ∧ i = d / 2)) := by
  intro S a
  have hp0 : p ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hdeg; omega
  have hsymm (i : ℕ) (hi : i ≤ d) : p.coeff (d - i) = p.coeff i := by
    rw [← revAt_le hi, ← hdeg, ← coeff_reverse, (isReciprocalPoly_iff p).mp hrec]
  have hd_mem : d ∈ p.support := by
    rw [mem_support_iff, ← hdeg, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp0
  have h0_mem : 0 ∈ p.support := by
    rw [mem_support_iff, ← hsymm 0 (Nat.zero_le d), Nat.sub_zero]
    exact mem_support_iff.mp hd_mem
  have hle_d : ∀ i ∈ p.support, i ≤ d := fun i hi => (le_natDegree_of_mem_supp i hi).trans_eq hdeg
  have hiff : ∀ i, i ∈ p.support ↔
      i = 0 ∨ i = d ∨ i ∈ S ∨ (d - i ∈ S ∧ i ≤ d) ∨ (Even d ∧ d / 2 ∈ p.support ∧ i = d / 2) := by
    intro i
    constructor
    · intro hi
      have hid := hle_d i hi
      by_cases hi0 : i = 0
      · exact Or.inl hi0
      by_cases hid' : i = d
      · exact Or.inr (Or.inl hid')
      by_cases hlt : 2 * i < d
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hi, by omega, hlt⟩)))
      by_cases heq : 2 * i = d
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨i, by omega⟩, ?_, by omega⟩)))
        rwa [show d / 2 = i by omega]
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.mem_filter.mpr
          ⟨?_, by omega, by omega⟩, hid⟩)))
        rw [mem_support_iff, hsymm i hid]
        exact mem_support_iff.mp hi
    · rintro (rfl | rfl | hiS | ⟨hdiS, hid⟩ | ⟨_, hmid, rfl⟩)
      · exact h0_mem
      · exact hd_mem
      · exact (Finset.mem_filter.mp hiS).1
      · have h1 := (Finset.mem_filter.mp hdiS).1
        rw [mem_support_iff] at h1 ⊢
        rwa [hsymm i hid] at h1
      · exact hmid
  refine ⟨?_, hiff⟩
  -- Count `p.support` as a disjoint union of `{0, d}`, `S`, `S.image (d - ·)`, and middle part.
  let T := S.image (fun i => d - i)
  let M : Finset ℕ := if Even d ∧ d / 2 ∈ p.support then {d / 2} else ∅
  have hcard_T : T.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    dsimp only at hxy
    omega
  have hcard_M : M.card = a := by
    dsimp only [M, a]; split_ifs <;> simp
  have hunion : p.support = ({0, d} ∪ S) ∪ (T ∪ M) := by
    ext i
    rw [hiff]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, T, Finset.mem_image, M]
    constructor
    · rintro (rfl | rfl | hS | ⟨hdi, hid⟩ | ⟨hev, hmid, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr hS)
      · exact Or.inr (Or.inl ⟨d - i, hdi, by omega⟩)
      · refine Or.inr (Or.inr ?_)
        rw [ite_eq_left ⟨hev, hmid⟩]
        exact Finset.mem_singleton_self _
    · rintro (((rfl | rfl) | hS) | (⟨j, hj, rfl⟩ | hM))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl hS))
      · have hj' := (Finset.mem_filter.mp hj).2
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa [show d - (d - j) = j by omega] using hj,
          by omega⟩)))
      · split_ifs at hM with hcond
        · rw [Finset.mem_singleton] at hM
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hcond.1, hcond.2, hM⟩)))
        · exact absurd hM (Finset.notMem_empty _)
  have hdisj1 : Disjoint ({0, d} : Finset ℕ) S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    have := (Finset.mem_filter.mp hxS).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  have hdisj2 : Disjoint T M := by
    rw [Finset.disjoint_left]
    intro x hxT hxM
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxT
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp only [M] at hxM
    split_ifs at hxM with hcond
    · rw [Finset.mem_singleton] at hxM
      obtain ⟨k, hk⟩ := hcond.1
      omega
    · exact Finset.notMem_empty _ hxM
  have hdisj3 : Disjoint ({0, d} ∪ S) (T ∪ M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, T, Finset.mem_image,
      M] at hx1 hx2
    rcases hx1 with (rfl | rfl) | hxS
    · rcases hx2 with ⟨j, hj, hj0⟩ | hxM
      · have := (Finset.mem_filter.mp hj).2; omega
      · split_ifs at hxM with hcond
        · rw [Finset.mem_singleton] at hxM; obtain ⟨k, hk⟩ := hcond.1; omega
        · exact Finset.notMem_empty _ hxM
    · rcases hx2 with ⟨j, hj, hjd⟩ | hxM
      · have := (Finset.mem_filter.mp hj).2; omega
      · split_ifs at hxM with hcond
        · rw [Finset.mem_singleton] at hxM; obtain ⟨k, hk⟩ := hcond.1; omega
        · exact Finset.notMem_empty _ hxM
    · have hx' := (Finset.mem_filter.mp hxS).2
      rcases hx2 with ⟨j, hj, rfl⟩ | hxM
      · have hj' := (Finset.mem_filter.mp hj).2; omega
      · split_ifs at hxM with hcond
        · rw [Finset.mem_singleton] at hxM; obtain ⟨k, hk⟩ := hcond.1; omega
        · exact Finset.notMem_empty _ hxM
  rw [hunion, Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj1,
    Finset.card_union_of_disjoint hdisj2, Finset.card_pair (by omega : (0 : ℕ) ≠ d),
    hcard_T, hcard_M]
  omega

/-! ### Case-elimination helpers for Theorem 1.1 -/

private theorem not_irreducible_of_factor_deg_pos {f A B : ℤ[X]}
    (hfac : f = A * B) (hA : 0 < A.natDegree) (hB : 0 < B.natDegree) :
    ¬ Irreducible f := by
  intro hirr
  rcases hirr.isUnit_or_isUnit hfac with huA | huB
  · exact not_isUnit_of_natDegree_pos A hA huA
  · exact not_isUnit_of_natDegree_pos B hB huB

private theorem not_irreducible_of_comp_factor {f P A B : ℤ[X]} {t : ℕ}
    (ht : 0 < t) (hf : f = P.comp (X ^ t)) (hP : P = A * B)
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree) : ¬ Irreducible f := by
  refine not_irreducible_of_factor_deg_pos (A := A.comp (X ^ t)) (B := B.comp (X ^ t)) ?_ ?_ ?_
  · rw [hf, hP, mul_comp]
  · rw [← expand_eq_comp_X_pow, natDegree_expand]; exact Nat.mul_pos hA ht
  · rw [← expand_eq_comp_X_pow, natDegree_expand]; exact Nat.mul_pos hB ht

private theorem false_of_geom_sum {f : ℤ[X]} {t k : ℕ} (ht : 0 < t) (hk : 0 < k)
    (hirr : Irreducible f) (hmonic : f.Monic) (hnc : IsNoncyclotomic f)
    (hf : (X ^ t - 1) * f = X ^ (k * t) - 1) : False := by
  obtain ⟨d, hd, hfd⟩ := exists_eq_cyclotomic_of_dvd_int (n := k * t) (Nat.mul_pos hk ht)
    hirr hmonic ⟨X ^ t - 1, by rw [mul_comm f (X ^ t - 1)]; exact hf.symm⟩
  exact hnc d hd hfd

/-- Helper: extract 1, 2, or 3 sorted elements from a `Finset ℕ` of cardinality 1, 2, or 3. -/
private theorem finset_card_two_ordered {S : Finset ℕ} (hcard : S.card = 2) :
    ∃ x y, x < y ∧ S = {x, y} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, Finset.pair_comm a b⟩

private theorem finset_card_three_ordered {S : Finset ℕ} (hcard : S.card = 3) :
    ∃ x y z, x < y ∧ y < z ∧ S = {x, y, z} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have hsort : ∀ u v w : ℕ, u ≠ v → u ≠ w → v ≠ w →
      ∃ x y z, x < y ∧ y < z ∧ ({u, v, w} : Finset ℕ) = {x, y, z} := by
    intro u v w huv huw hvw
    rcases lt_or_gt_of_ne huv with h1 | h1
    · rcases lt_or_gt_of_ne hvw with h2 | h2
      · exact ⟨u, v, w, h1, h2, rfl⟩
      · rcases lt_or_gt_of_ne huw with h3 | h3
        · exact ⟨u, w, v, h3, h2, by ext t; simp; tauto⟩
        · exact ⟨w, u, v, h3, h1, by ext t; simp; tauto⟩
    · rcases lt_or_gt_of_ne huw with h2 | h2
      · exact ⟨v, u, w, h1, h2, by ext t; simp; tauto⟩
      · rcases lt_or_gt_of_ne hvw with h3 | h3
        · exact ⟨v, w, u, h3, h2, by ext t; simp; tauto⟩
        · exact ⟨w, v, u, h3, h1, by ext t; simp; tauto⟩
  exact hsort a b c hab hac hbc

/-- From `f.coeff e = 0` for `1 ≤ e < ℓ`, `f.coeff ℓ = 1`, and `f(x^2) ≡ f(x)f(-x) (mod 4)`,
all positive coefficients of `fe` below `ℓ` vanish and `fe.coeff ℓ = 1`. -/
private theorem fe_low_and_ell {f fe fo : ℤ[X]} {ℓ : ℕ}
    (h01 : IsZeroOnePoly f) (hf0 : f.coeff 0 = 1) (hℓ : Odd ℓ) (hℓ0 : 0 < ℓ)
    (hlow : ∀ e, 1 ≤ e → e < ℓ → f.coeff e = 0) (hfℓ : f.coeff ℓ = 1)
    (hdecomp : f = fe.comp (X ^ 2) + X ^ ℓ * fo.comp (X ^ 2))
    (hmod4 : (f.comp (X ^ 2)).map (Int.castRingHom (ZMod 4)) =
      (f * f.comp (-X)).map (Int.castRingHom (ZMod 4))) :
    (∀ e, 0 < e → e < ℓ → fe.coeff e = 0) ∧ fe.coeff ℓ = 1 := by
  have hfe_coeff (i : ℕ) : fe.coeff i = f.coeff (2 * i) := by
    have h1 := congrArg (fun p : ℤ[X] => p.coeff (2 * i)) hdecomp
    rw [coeff_add, coeff_X_pow_mul', ← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow,
      coeff_expand_mul' two_pos, coeff_expand two_pos] at h1
    obtain ⟨t, ht⟩ := hℓ
    by_cases hle : ℓ ≤ 2 * i
    · rw [ite_eq_left hle, ite_eq_right (by omega : ¬ 2 ∣ 2 * i - ℓ), add_zero] at h1
      exact h1.symm
    · rw [ite_eq_right hle, add_zero] at h1
      exact h1.symm
  have hcoeff2t (t : ℕ) (ht0 : 0 < t) (htℓ : t ≤ ℓ) :
      ((f.coeff t : ℤ) : ZMod 4) =
        2 * (f.coeff (2 * t) : ZMod 4) + (-1) ^ t * (f.coeff t : ZMod 4) ^ 2 := by
    have hc := congrArg (fun p : (ZMod 4)[X] => p.coeff (2 * t)) hmod4
    rw [coeff_map, coeff_map, ← expand_eq_comp_X_pow, coeff_expand_mul' two_pos, coeff_mul,
      map_sum] at hc
    have hsub : ({(0, 2 * t), (2 * t, 0), (t, t)} : Finset (ℕ × ℕ)) ⊆
        Finset.antidiagonal (2 * t) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_antidiagonal]
      rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega
    rw [← Finset.sum_subset hsub] at hc
    · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, not_or]; omega),
        Finset.sum_pair (by simp only [ne_eq, Prod.mk.injEq, not_and]; omega)] at hc
      dsimp only at hc
      have hnegX : (-X : ℤ[X]) = C (-1) * X := by simp
      rw [hnegX] at hc
      simp only [comp_C_mul_X_coeff, hf0, pow_zero, mul_one, one_mul,
        (show Even (2 * t) from ⟨t, by omega⟩).neg_one_pow] at hc
      have hhc : (f.coeff t : ZMod 4) =
          (f.coeff (2 * t) : ZMod 4) + ((f.coeff (2 * t) : ZMod 4) +
            (f.coeff t : ZMod 4) * ((f.coeff t : ZMod 4) * (-1) ^ t)) := by
        simpa [map_mul, map_pow, map_neg, map_one, eq_intCast] using hc
      conv_lhs => rw [hhc]
      ring
    · rintro ⟨i, j⟩ hij hout
      rw [Finset.mem_antidiagonal] at hij
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hout
      rw [show (-X : ℤ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff]
      rcases lt_or_ge i ℓ with hiℓ | hiℓ
      · rw [hlow i (by omega) hiℓ, zero_mul, map_zero]
      · rw [hlow j (by omega) (by omega), zero_mul, mul_zero, map_zero]
  constructor
  · intro e he hlt
    rw [hfe_coeff]
    have h1 := hcoeff2t e he hlt.le
    rw [hlow e he hlt] at h1
    rcases h01 (2 * e) with h0 | h1'
    · exact h0
    · exfalso
      rw [h1'] at h1
      simp only [Int.cast_zero, Int.cast_one, mul_one, zero_pow two_ne_zero, mul_zero,
        add_zero] at h1
      exact (by decide : (0 : ZMod 4) ≠ 2) h1
  · rw [hfe_coeff]
    have h1 := hcoeff2t ℓ hℓ0 le_rfl
    rw [hfℓ, hℓ.neg_one_pow] at h1
    rcases h01 (2 * ℓ) with h0 | h1'
    · exfalso
      rw [h0] at h1
      simp only [Int.cast_one, Int.cast_zero, mul_zero, zero_add, one_pow, mul_one] at h1
      exact (by decide : (1 : ZMod 4) ≠ -1) h1
    · exact h1'

/-- Case `(11, 2)` (in fact any `fo.support.card = 2` with `fe.support.card > 4`). -/
private theorem false_of_fo_card_two {f fe fo : ℤ[X]} {m ℓ : ℕ}
    (hfe01 : IsZeroOnePoly fe) (hfo01 : IsZeroOnePoly fo)
    (hferec : IsReciprocalPoly fe) (hforec : IsReciprocalPoly fo)
    (hfedeg : fe.natDegree = m) (hfodeg : fo.natDegree = m - ℓ)
    (hℓ : Odd ℓ) (hℓ0 : 0 < ℓ) (h2ℓ : 2 * ℓ < m)
    (hfe_low : ∀ e, 0 < e → e < ℓ → fe.coeff e = 0) (_hfe_ℓ : fe.coeff ℓ = 1)
    (hdecomp : f = fe.comp (X ^ 2) + X ^ ℓ * fo.comp (X ^ 2))
    (hmod4 : (f.comp (X ^ 2)).map (Int.castRingHom (ZMod 4)) =
      (f * f.comp (-X)).map (Int.castRingHom (ZMod 4)))
    (hfe_gt : 4 < fe.support.card) (hfo_eq : fo.support.card = 2) : False := by
  classical
  have hm0 : 0 < m := by omega
  have hml0 : 0 < m - ℓ := by omega
  -- `fo = 1 + X ^ (m - ℓ)`.
  have hfo_decomp := reciprocal_support_decomp hforec hfodeg hml0
  have hfo_S : (fo.support.filter (fun i => 0 < i ∧ 2 * i < m - ℓ)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    have hcard := hfo_decomp.1
    rw [hfo_eq] at hcard
    have hS0 : (fo.support.filter (fun i => 0 < i ∧ 2 * i < m - ℓ)).card = 0 := by omega
    rw [Finset.card_eq_zero] at hS0
    rw [hS0]; intro x; exact Finset.notMem_empty x
  have hfo_mid : ¬ (Even (m - ℓ) ∧ (m - ℓ) / 2 ∈ fo.support) := by
    have hcard := hfo_decomp.1
    rw [hfo_eq] at hcard
    intro h
    rw [ite_eq_left h] at hcard
    omega
  have hfo_list : fo = polyOfList [0, m - ℓ] := by
    apply polyOfList_eq_of_support hfo01 (by simp; omega)
    intro i
    rw [hfo_decomp.2]
    simp only [hfo_S, Finset.notMem_empty, false_and, false_or, or_false, List.mem_cons,
      List.not_mem_nil]
    constructor
    · rintro (rfl | rfl | ⟨h1, h2, _⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd ⟨h1, h2⟩ hfo_mid
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  -- `fe` has a smallest element `a > ℓ` in `fe.support`, with `a < m - ℓ`.
  have hex : ∃ a, ℓ < a ∧ a < m - ℓ ∧ fe.coeff a ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hsub : fe.support ⊆ {0, ℓ, m - ℓ, m} := by
      intro i hi
      have hne : fe.coeff i ≠ 0 := mem_support_iff.mp hi
      have hle : i ≤ m := (le_natDegree_of_mem_supp i hi).trans_eq hfedeg
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hi0 : i = 0
      · exact Or.inl hi0
      by_cases hiℓ : i = ℓ
      · exact Or.inr (Or.inl hiℓ)
      by_cases himℓ : i = m - ℓ
      · exact Or.inr (Or.inr (Or.inl himℓ))
      by_cases him : i = m
      · exact Or.inr (Or.inr (Or.inr him))
      exfalso
      rcases lt_or_gt_of_ne hiℓ with hlt | hgt
      · exact hne (hfe_low i (by omega) hlt)
      · rcases lt_or_gt_of_ne himℓ with hlt2 | hgt2
        · exact hne (hnone i hgt hlt2)
        · have hsymm : fe.coeff (m - i) = fe.coeff i := by
            rw [← revAt_le hle, ← hfedeg, ← coeff_reverse, (isReciprocalPoly_iff fe).mp hferec]
          rw [← hsymm] at hne
          exact hne (hfe_low (m - i) (by omega) (by omega))
    have hcard_le : fe.support.card ≤ ({0, ℓ, m - ℓ, m} : Finset ℕ).card := Finset.card_le_card hsub
    have h4 : ({0, ℓ, m - ℓ, m} : Finset ℕ).card ≤ 4 := by
      calc
        ({0, ℓ, m - ℓ, m} : Finset ℕ).card ≤ ({ℓ, m - ℓ, m} : Finset ℕ).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ ({m - ℓ, m} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({m} : Finset ℕ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    omega
  let a := Nat.find hex
  obtain ⟨hℓa, hamℓ, hca⟩ := Nat.find_spec hex
  have hmin (i : ℕ) (h1 : ℓ < i) (h2 : i < a) : fe.coeff i = 0 := by
    by_contra hne
    exact (not_le.mpr h2) (Nat.find_min' hex ⟨h1, by omega, hne⟩)
  -- Use `evenCounts_of_mod4` at index `a`: `(0, a)` is the unique pair in `fe` summing to `a`.
  let Le := fe.support.sort (· ≤ ·)
  have hLe_nd : Le.Nodup := Finset.sort_nodup _ _
  have hLe_mem : ∀ i, i ∈ fe.support ↔ i ∈ Le := fun i => (Finset.mem_sort _).symm
  have hfe_list : fe = polyOfList Le := polyOfList_eq_of_support hfe01 hLe_nd hLe_mem
  have hev := evenCounts_of_mod4 hfe_list hfo_list hℓ hdecomp hmod4
  have hcount_a := hev a
  -- Count of `a` in `[ℓ, 2*m - ℓ]` is 0, in `[m]` is 0, and in `pairSums Le` is 1!
  have h1 : ([0, m - ℓ].map (fun i => ℓ + 2 * i)).count a = 0 := by
    rw [List.count_eq_zero]; simp; omega
  have h3 : ((pairSums [0, m - ℓ]).map (ℓ + ·)).count a = 0 := by
    rw [List.count_eq_zero]; simp [pairSums]; omega
  -- Prove `(pairSums Le).count a = 1` using `Le` sorted strictly increasing.
  have hLe_sorted : Le.Pairwise (· < ·) :=
    ((Finset.pairwise_sort fe.support (· ≤ ·)).and hLe_nd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have h0_mem : 0 ∈ Le := (hLe_mem 0).mp (by
    rw [mem_support_iff]
    have hsymm : fe.coeff (m - 0) = fe.coeff 0 := by
      rw [← revAt_le (Nat.zero_le m), ← hfedeg, ← coeff_reverse,
        (isReciprocalPoly_iff fe).mp hferec]
    rw [← hsymm, Nat.sub_zero, ← hfedeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun hz => by rw [hz, natDegree_zero] at hfedeg; omega))
  have ha_mem : a ∈ Le := (hLe_mem a).mp (mem_support_iff.mpr hca)
  have hLe_head : ∃ t, Le = 0 :: t := by
    cases hL : Le with
    | nil => simp [hL] at h0_mem
    | cons x t =>
      rw [hL] at hLe_sorted h0_mem
      simp only [List.mem_cons] at h0_mem
      rcases h0_mem with rfl | h0t
      · exact ⟨t, rfl⟩
      · exfalso
        have := (List.pairwise_cons.mp hLe_sorted).1 0 h0t
        omega
  obtain ⟨t, ht⟩ := hLe_head
  have ht_sorted : t.Pairwise (· < ·) := (List.pairwise_cons.mp (ht ▸ hLe_sorted)).2
  have ha_t : a ∈ t := by
    rw [ht, List.mem_cons] at ha_mem
    exact ha_mem.resolve_left (by omega)
  have ht_nd : t.Nodup := (List.nodup_cons.mp (ht ▸ hLe_nd)).2
  have ht_ge : ∀ x ∈ t, ℓ ≤ x := by
    intro x hx
    have hx_supp : x ∈ fe.support := (hLe_mem x).mpr (by rw [ht]; exact List.mem_cons_of_mem 0 hx)
    have hx_pos : 0 < x := (List.pairwise_cons.mp (ht ▸ hLe_sorted)).1 x hx
    by_contra hlt
    exact mem_support_iff.mp hx_supp (hfe_low x hx_pos (by omega))
  have hpair_t : (pairSums t).count a = 0 := by
    rw [List.count_eq_zero]
    have hgt : ∀ L : List ℕ, L.Pairwise (· < ·) → (∀ x ∈ L, ℓ ≤ x) →
        (∀ x ∈ L, ℓ < x → a ≤ x) → ∀ s ∈ pairSums L, a < s := by
      intro L
      induction L with
      | nil => intro _ _ _ s hs; simp [pairSums] at hs
      | cons x r ih =>
        intro hpw hge hminL s hs
        rw [pairSums, List.mem_append] at hs
        rcases hs with hs1 | hs2
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs1
          have hxy : x < y := (List.pairwise_cons.mp hpw).1 y hy
          have hxℓ : ℓ ≤ x := hge x (List.mem_cons_self ..)
          have hya : a ≤ y := hminL y (List.mem_cons_of_mem x hy) (by omega)
          omega
        · exact ih (List.pairwise_cons.mp hpw).2
            (fun y hy => hge y (List.mem_cons_of_mem x hy))
            (fun y hy => hminL y (List.mem_cons_of_mem x hy)) s hs2
    intro ha_in
    have := hgt t ht_sorted ht_ge (fun x hx hxℓ => by
      by_contra hlt
      have hx_supp : x ∈ fe.support := (hLe_mem x).mpr (by rw [ht]; exact List.mem_cons_of_mem 0 hx)
      exact mem_support_iff.mp hx_supp (hmin x hxℓ (by omega))) a ha_in
    omega
  have h2 : (pairSums Le).count a = 1 := by
    rw [ht, pairSums, List.count_append, hpair_t, Nat.add_zero]
    have hmap : t.map (0 + ·) = t := by simp
    rw [hmap, List.count_eq_one_of_mem ht_nd ha_t]
  rw [List.count_append, List.count_append, h1, h2, h3] at hcount_a
  exact absurd hcount_a (by decide)

/-- Case `(4, 3)`: `fe.support.card = 4`, `fo.support.card = 3`, `f(1) = 7`. -/
private theorem false_of_card_4_3 {f fe fo : ℤ[X]} {m ℓ : ℕ}
    (hirr : Irreducible f) (hmonic : f.Monic) (hnc : IsNoncyclotomic f)
    (hfe01 : IsZeroOnePoly fe) (hfo01 : IsZeroOnePoly fo)
    (hferec : IsReciprocalPoly fe) (hforec : IsReciprocalPoly fo)
    (hfedeg : fe.natDegree = m) (hfodeg : fo.natDegree = m - ℓ)
    (hℓ : Odd ℓ) (hℓ0 : 0 < ℓ) (h2ℓ : 2 * ℓ < m) (hfe_ℓ : fe.coeff ℓ = 1)
    (hdecomp : f = fe.comp (X ^ 2) + X ^ ℓ * fo.comp (X ^ 2))
    (hmod4 : (f.comp (X ^ 2)).map (Int.castRingHom (ZMod 4)) =
      (f * f.comp (-X)).map (Int.castRingHom (ZMod 4)))
    (hfe_c : fe.support.card = 4) (hfo_c : fo.support.card = 3) : False := by
  have hm0 : 0 < m := by omega
  have hml0 : 0 < m - ℓ := by omega
  -- `fe = polyOfList [0, ℓ, m - ℓ, m]`.
  have hfe_d := reciprocal_support_decomp hferec hfedeg hm0
  set Se := fe.support.filter (fun i => 0 < i ∧ 2 * i < m)
  have hℓ_Se : ℓ ∈ Se := Finset.mem_filter.mpr ⟨mem_support_iff.mpr (by omega), hℓ0, h2ℓ⟩
  have hSe_eq : Se = {ℓ} := by
    have hcard := hfe_d.1; rw [hfe_c] at hcard
    have hSe1 : Se.card = 1 := by
      have : 0 < Se.card := Finset.card_pos.mpr ⟨ℓ, hℓ_Se⟩
      split_ifs at hcard <;> omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hSe1
    have : ℓ = x := Finset.mem_singleton.mp (hx ▸ hℓ_Se)
    rw [hx, this]
  have hfe_mid : ¬ (Even m ∧ m / 2 ∈ fe.support) := by
    have hcard := hfe_d.1; rw [hfe_c, hSe_eq, Finset.card_singleton] at hcard
    intro h; rw [ite_eq_left h] at hcard; omega
  have hfe_list : fe = polyOfList [0, ℓ, m - ℓ, m] := by
    apply polyOfList_eq_of_support hfe01 (by simp; omega)
    intro i; rw [hfe_d.2, hSe_eq]
    simp only [Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact absurd ⟨h1, h2⟩ hfe_mid
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inl rfl)
  -- `fo = polyOfList [0, k, 2 * k]` where `m - ℓ = 2 * k`.
  have hfo_d := reciprocal_support_decomp hforec hfodeg hml0
  set So := fo.support.filter (fun i => 0 < i ∧ 2 * i < m - ℓ)
  have hSo_empty : So = ∅ := by
    have hcard := hfo_d.1; rw [hfo_c] at hcard
    have h0 : So.card = 0 := by split_ifs at hcard <;> omega
    exact Finset.card_eq_zero.mp h0
  have hfo_mid : Even (m - ℓ) ∧ (m - ℓ) / 2 ∈ fo.support := by
    have hcard := hfo_d.1; rw [hfo_c, hSo_empty, Finset.card_empty] at hcard
    by_contra h; rw [ite_eq_right h] at hcard; omega
  obtain ⟨k, hk⟩ := hfo_mid.1
  have hm_eq : m = ℓ + 2 * k := by omega
  have hk_gt : ℓ < 2 * k := by omega
  have hfo_list : fo = polyOfList [0, k, 2 * k] := by
    apply polyOfList_eq_of_support hfo01 (by simp; omega)
    intro i; rw [hfo_d.2, hSo_empty]
    simp only [Finset.notMem_empty, false_and, false_or, or_false, List.mem_cons, List.not_mem_nil]
    have hdiv : (m - ℓ) / 2 = k := by omega
    constructor
    · rintro (rfl | rfl | ⟨_, _, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl hdiv)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hfo_mid.1, hfo_mid.2, hdiv.symm⟩)
      · exact Or.inr (Or.inl (by omega))
  -- Apply `evenCounts_of_mod4` and evaluate at `2 * k`.
  have hev := evenCounts_of_mod4 hfe_list hfo_list hℓ hdecomp hmod4
  have hkeq : k = ℓ := by
    by_contra hne
    have hc := hev (2 * k)
    simp only [pairSums, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
      List.nil_append, List.count_cons, List.count_nil, Nat.mul_zero, Nat.add_zero,
      Nat.zero_add] at hc
    have hodd_ℓ : 2 * k ≠ ℓ := by obtain ⟨t, rfl⟩ := hℓ; omega
    have hodd_ℓ2k : 2 * k ≠ ℓ + 2 * k := by omega
    have hodd_ℓ4k : 2 * k ≠ ℓ + 2 * (2 * k) := by omega
    have h2 : 2 * k = m - ℓ := by omega
    have h3 : 2 * k ≠ m := by omega
    have h4 : 2 * k ≠ ℓ + (m - ℓ) := by omega
    have h5 : 2 * k ≠ ℓ + m := by omega
    have h6 : 2 * k ≠ (m - ℓ) + m := by omega
    have h7 : 2 * k ≠ ℓ + k := by omega
    have h9 : 2 * k ≠ ℓ + (k + 2 * k) := by omega
    simp only [beq_false_of_ne (Ne.symm hodd_ℓ), beq_false_of_ne (Ne.symm hodd_ℓ2k),
      beq_false_of_ne (Ne.symm hodd_ℓ4k), beq_iff_eq.mpr h2.symm,
      beq_false_of_ne (Ne.symm h3), beq_false_of_ne (Ne.symm h4),
      beq_false_of_ne (Ne.symm h5), beq_false_of_ne (Ne.symm h6),
      beq_false_of_ne (Ne.symm h7), beq_false_of_ne (Ne.symm h9)] at hc
    simp at hc
  -- Now `k = ℓ`, so `m = 3 * ℓ` and `f = 1 + X^ℓ + ... + X^(6*ℓ)` divides `X^(7*ℓ) - 1`.
  subst k
  have hf_eq : f = 1 + X ^ ℓ + X ^ (2 * ℓ) + X ^ (3 * ℓ) + X ^ (4 * ℓ) +
      X ^ (5 * ℓ) + X ^ (6 * ℓ) := by
    rw [hdecomp, hfe_list, hfo_list, polyOfList_comp_sq, polyOfList_comp_sq,
      X_pow_mul_polyOfList, List.map_map]
    simp only [polyOfList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Function.comp_def, mul_zero, pow_zero, add_zero, show m = 3 * ℓ by omega,
      show 3 * ℓ - ℓ = 2 * ℓ by omega, show 2 * (2 * ℓ) = 4 * ℓ by omega,
      show 2 * (3 * ℓ) = 6 * ℓ by omega, show ℓ + 2 * ℓ = 3 * ℓ by omega]
    ring
  refine false_of_geom_sum hℓ0 (by decide : 0 < 7) hirr hmonic hnc ?_
  rw [hf_eq]
  have h2 : (X : ℤ[X]) ^ (2 * ℓ) = (X ^ ℓ) ^ 2 := by rw [← pow_mul, mul_comm]
  have h3 : (X : ℤ[X]) ^ (3 * ℓ) = (X ^ ℓ) ^ 3 := by rw [← pow_mul, mul_comm]
  have h4 : (X : ℤ[X]) ^ (4 * ℓ) = (X ^ ℓ) ^ 4 := by rw [← pow_mul, mul_comm]
  have h5 : (X : ℤ[X]) ^ (5 * ℓ) = (X ^ ℓ) ^ 5 := by rw [← pow_mul, mul_comm]
  have h6 : (X : ℤ[X]) ^ (6 * ℓ) = (X ^ ℓ) ^ 6 := by rw [← pow_mul, mul_comm]
  have h7 : (X : ℤ[X]) ^ (7 * ℓ) = (X ^ ℓ) ^ 7 := by rw [← pow_mul, mul_comm]
  rw [h2, h3, h4, h5, h6, h7]
  ring

/-- Case `(5, 4)`: `fe.support.card = 5`, `fo.support.card = 4`, `f(1) = 9`. -/
private theorem false_of_card_5_4 {f fe fo : ℤ[X]} {m ℓ : ℕ}
    (hirr : Irreducible f)
    (hfe01 : IsZeroOnePoly fe) (hfo01 : IsZeroOnePoly fo)
    (hferec : IsReciprocalPoly fe) (hforec : IsReciprocalPoly fo)
    (hfedeg : fe.natDegree = m) (hfodeg : fo.natDegree = m - ℓ)
    (hℓ : Odd ℓ) (hℓ0 : 0 < ℓ) (h2ℓ : 2 * ℓ < m) (hfe_ℓ : fe.coeff ℓ = 1)
    (hdecomp : f = fe.comp (X ^ 2) + X ^ ℓ * fo.comp (X ^ 2))
    (hmod4 : (f.comp (X ^ 2)).map (Int.castRingHom (ZMod 4)) =
      (f * f.comp (-X)).map (Int.castRingHom (ZMod 4)))
    (hfe_c : fe.support.card = 5) (hfo_c : fo.support.card = 4) : False := by
  have hm0 : 0 < m := by omega
  have hml0 : 0 < m - ℓ := by omega
  -- `fe = polyOfList [0, ℓ, d, 2*d - ℓ, 2*d]` with `m = 2 * d`, `ℓ < d`.
  have hfe_d := reciprocal_support_decomp hferec hfedeg hm0
  set Se := fe.support.filter (fun i => 0 < i ∧ 2 * i < m)
  have hℓ_Se : ℓ ∈ Se := Finset.mem_filter.mpr ⟨mem_support_iff.mpr (by omega), hℓ0, h2ℓ⟩
  have hfe_mid : Even m ∧ m / 2 ∈ fe.support := by
    have hcard := hfe_d.1; rw [hfe_c] at hcard
    by_contra h; rw [ite_eq_right h] at hcard; omega
  obtain ⟨d, hd⟩ := hfe_mid.1
  have hm_eq : m = 2 * d := by omega
  have hSe_eq : Se = {ℓ} := by
    have hcard := hfe_d.1; rw [hfe_c, ite_eq_left hfe_mid] at hcard
    have hSe1 : Se.card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hSe1
    have : ℓ = x := Finset.mem_singleton.mp (hx ▸ hℓ_Se)
    rw [hx, this]
  have hfe_list : fe = polyOfList [0, ℓ, d, 2 * d - ℓ, 2 * d] := by
    apply polyOfList_eq_of_support hfe01 (by simp; omega)
    intro i; rw [hfe_d.2, hSe_eq]
    simp only [Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    have hdiv : m / 2 = d := by omega
    constructor
    · rintro (rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨_, _, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inr (Or.inl hdiv))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hfe_mid.1, hfe_mid.2, hdiv.symm⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inl (by omega))
  -- `fo = polyOfList [0, k, 2*d - ℓ - k, 2*d - ℓ]` with `0 < k`, `2 * k < 2 * d - ℓ`.
  have hfo_d := reciprocal_support_decomp hforec hfodeg hml0
  set So := fo.support.filter (fun i => 0 < i ∧ 2 * i < m - ℓ)
  have hfo_odd : ¬ Even (m - ℓ) := by
    obtain ⟨t, rfl⟩ := hℓ; rintro ⟨u, hu⟩; omega
  have hfo_mid : ¬ (Even (m - ℓ) ∧ (m - ℓ) / 2 ∈ fo.support) := fun h => hfo_odd h.1
  have hSo1 : So.card = 1 := by
    have hcard := hfo_d.1; rw [hfo_c, ite_eq_right hfo_mid] at hcard; omega
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hSo1
  have hk_mem : k ∈ So := hk_eq ▸ Finset.mem_singleton_self k
  have ⟨hk0, h2k⟩ : 0 < k ∧ 2 * k < m - ℓ := (Finset.mem_filter.mp hk_mem).2
  have hfo_list : fo = polyOfList [0, k, 2 * d - ℓ - k, 2 * d - ℓ] := by
    apply polyOfList_eq_of_support hfo01 (by simp; omega)
    intro i; rw [hfo_d.2, hk_eq]
    simp only [Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact absurd ⟨h1, h2⟩ hfo_mid
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inl (by omega))
  -- Apply `evenCounts_of_mod4` and filter `< 2 * d` to get `ℓ + k = d`.
  have hev := evenCounts_of_mod4 hfe_list hfo_list hℓ hdecomp hmod4
  have hlt_list : EvenCounts [ℓ + 2 * k, d, 2 * d - ℓ, ℓ + d, ℓ + k, 2 * d - k] := by
    refine evenCounts_of_eq_count
      (evenCounts_lt_filter (m := 2 * d)
        (L₂ := [ℓ, ℓ + 2 * k, ℓ, d, 2 * d - ℓ, ℓ + d, ℓ + k, 2 * d - k]) hev ?_ (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)) ?_
    · intro n hn
      simp only [pairSums, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
        List.nil_append, List.count_cons, List.count_nil, Nat.mul_zero, Nat.add_zero,
        Nat.zero_add]
      have hne : ∀ a : ℕ, 2 * d ≤ a → (a == n) = false := fun a ha => beq_false_of_ne (by omega)
      simp only [hne (ℓ + 2 * (2 * d - ℓ - k)) (by omega), hne (ℓ + 2 * (2 * d - ℓ)) (by omega),
        hne (2 * d) (by omega), hne (ℓ + (2 * d - ℓ)) (by omega), hne (ℓ + 2 * d) (by omega),
        hne (d + (2 * d - ℓ)) (by omega), hne (d + 2 * d) (by omega),
        hne (2 * d - ℓ + 2 * d) (by omega),
        hne (ℓ + (k + (2 * d - ℓ - k))) (by omega), hne (ℓ + (k + (2 * d - ℓ))) (by omega),
        hne (ℓ + (2 * d - ℓ - k + (2 * d - ℓ))) (by omega)]
      simp only [show ℓ + (2 * d - ℓ - k) = 2 * d - k by omega, Bool.false_eq_true, ite_false]
      omega
    · intro n
      simp only [List.count_cons, List.count_nil]
      omega
  have hkd : ℓ + k = d := by
    have hfront : EvenCounts ((ℓ + k) :: [ℓ + 2 * k, d, 2 * d - ℓ, ℓ + d, 2 * d - k]) :=
      evenCounts_of_eq_count hlt_list fun n => by
        simp only [List.count_cons, List.count_nil]; omega
    have hmem := evenCounts_mem hfront
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h
    · omega
    · exact h
    · -- `ℓ + k = 2 * d - ℓ`: cancel those two and check `d` in the remaining 4 elements.
      exfalso
      have h4 : EvenCounts [d, ℓ + 2 * k, ℓ + d, 2 * d - k] :=
        evenCounts_of_eq_count hlt_list fun n => by
          simp only [List.count_cons, List.count_nil, h]; omega
      have hmem4 := evenCounts_mem h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem4
      rcases hmem4 with h' | h' | h' <;> omega
    · omega
    · omega
  -- Now `k = d - ℓ`, giving the factorization into two trinomials.
  have hfac : f = (1 + X ^ ℓ + X ^ (2 * ℓ)) *
      (1 + X ^ (2 * d - ℓ) + X ^ (4 * d - 2 * ℓ)) := by
    rw [hdecomp, hfe_list, hfo_list, polyOfList_comp_sq, polyOfList_comp_sq,
      X_pow_mul_polyOfList, List.map_map]
    simp only [polyOfList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Function.comp_def, mul_zero, pow_zero, add_zero]
    have h1 : 2 * k = 2 * d - 2 * ℓ := by omega
    have h2 : ℓ + 2 * k = 2 * d - ℓ := by omega
    have h3 : ℓ + 2 * (2 * d - ℓ - k) = 2 * d + ℓ := by omega
    have h4 : ℓ + 2 * (2 * d - ℓ) = 4 * d - ℓ := by omega
    have h5 : 2 * (2 * d - ℓ) = 4 * d - 2 * ℓ := by omega
    have h6 : 2 * (2 * d) = 4 * d := by omega
    rw [h2, h3, h4, h5, h6]
    have hp1 : (X : ℤ[X]) ^ (2 * d) = X ^ ℓ * X ^ (2 * d - ℓ) := by
      rw [← pow_add, show ℓ + (2 * d - ℓ) = 2 * d by omega]
    have hp2 : (X : ℤ[X]) ^ (2 * d + ℓ) = X ^ (2 * ℓ) * X ^ (2 * d - ℓ) := by
      rw [← pow_add, show 2 * ℓ + (2 * d - ℓ) = 2 * d + ℓ by omega]
    have hp3 : (X : ℤ[X]) ^ (4 * d - ℓ) = X ^ ℓ * X ^ (4 * d - 2 * ℓ) := by
      rw [← pow_add, show ℓ + (4 * d - 2 * ℓ) = 4 * d - ℓ by omega]
    have hp4 : (X : ℤ[X]) ^ (4 * d) = X ^ (2 * ℓ) * X ^ (4 * d - 2 * ℓ) := by
      rw [← pow_add, show 2 * ℓ + (4 * d - 2 * ℓ) = 4 * d by omega]
    rw [hp1, hp2, hp3, hp4]
    ring
  refine not_irreducible_of_factor_deg_pos hfac ?_ ?_ hirr
  · have hdeg1 : (1 + X ^ ℓ + X ^ (2 * ℓ) : ℤ[X]).natDegree = 2 * ℓ := by
      rw [natDegree_add_eq_right_of_natDegree_lt]
      · rw [natDegree_X_pow]
      · rw [natDegree_X_pow]
        calc
          (1 + X ^ ℓ : ℤ[X]).natDegree ≤ max (1 : ℤ[X]).natDegree (X ^ ℓ : ℤ[X]).natDegree :=
            natDegree_add_le _ _
          _ ≤ ℓ := max_le (by simp) (by rw [natDegree_X_pow])
          _ < 2 * ℓ := by omega
    omega
  · have hdeg2 : (1 + X ^ (2 * d - ℓ) + X ^ (4 * d - 2 * ℓ) : ℤ[X]).natDegree = 4 * d - 2 * ℓ := by
      rw [natDegree_add_eq_right_of_natDegree_lt]
      · rw [natDegree_X_pow]
      · rw [natDegree_X_pow]
        calc
          (1 + X ^ (2 * d - ℓ) : ℤ[X]).natDegree ≤
              max (1 : ℤ[X]).natDegree (X ^ (2 * d - ℓ) : ℤ[X]).natDegree := natDegree_add_le _ _
          _ ≤ 2 * d - ℓ := max_le (by simp) (by rw [natDegree_X_pow])
          _ < 4 * d - 2 * ℓ := by omega
    omega

private theorem even_sum_mod_two_of_evenCounts {L : List ℕ} (h : EvenCounts L) :
    Even (L.map (· % 2)).sum := by
  have hsum : ∀ M : List ℕ, (M.map (· % 2)).sum = ∑ n ∈ M.toFinset, M.count n * (n % 2) := by
    intro M
    induction M with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a ∈ t
      · have hset : (a :: t).toFinset = t.toFinset := by
          ext x; simp only [List.mem_toFinset, List.mem_cons]
          exact ⟨fun hx => hx.elim (fun h => h ▸ ha) id, Or.inr⟩
        rw [List.map_cons, List.sum_cons, ih, hset]
        have hmem : a ∈ t.toFinset := List.mem_toFinset.mpr ha
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem,
          List.count_cons_self]
        have heq : ∑ x ∈ t.toFinset.erase a, (a :: t).count x * (x % 2) =
            ∑ x ∈ t.toFinset.erase a, t.count x * (x % 2) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [List.count_cons, beq_false_of_ne (Finset.ne_of_mem_erase hx).symm]
          simp
        rw [heq]; ring
      · have hset : (a :: t).toFinset = insert a t.toFinset := by
          ext x; simp [List.mem_toFinset]
        have hnot : a ∉ t.toFinset := by simpa [List.mem_toFinset] using ha
        rw [List.map_cons, List.sum_cons, ih, hset, Finset.sum_insert hnot, List.count_cons_self,
          List.count_eq_zero.mpr ha]
        have heq : ∑ x ∈ t.toFinset, (a :: t).count x * (x % 2) =
            ∑ x ∈ t.toFinset, t.count x * (x % 2) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : a ≠ x := fun h => ha (h ▸ List.mem_toFinset.mp hx)
          rw [List.count_cons, beq_false_of_ne hne]
          simp
        rw [heq]; ring
  rw [hsum L]
  exact Finset.even_sum _ fun n _ => (h n).mul_right (n % 2)

/-- Case `(6, 5)`: `fe.support.card = 6`, `fo.support.card = 5`, `f(1) = 11`. -/
private theorem false_of_card_6_5 {f fe fo : ℤ[X]} {m ℓ : ℕ}
    (hirr : Irreducible f) (hmonic : f.Monic) (hnc : IsNoncyclotomic f)
    (hfe01 : IsZeroOnePoly fe) (hfo01 : IsZeroOnePoly fo)
    (hferec : IsReciprocalPoly fe) (hforec : IsReciprocalPoly fo)
    (hfedeg : fe.natDegree = m) (hfodeg : fo.natDegree = m - ℓ)
    (hℓ : Odd ℓ) (hℓ0 : 0 < ℓ) (h2ℓ : 2 * ℓ < m)
    (hfe_low : ∀ e, 0 < e → e < ℓ → fe.coeff e = 0) (_hfe_ℓ : fe.coeff ℓ = 1)
    (hdecomp : f = fe.comp (X ^ 2) + X ^ ℓ * fo.comp (X ^ 2))
    (hmod4 : (f.comp (X ^ 2)).map (Int.castRingHom (ZMod 4)) =
      (f * f.comp (-X)).map (Int.castRingHom (ZMod 4)))
    (hfe_c : fe.support.card = 6) (hfo_c : fo.support.card = 5) : False := by
  have hm0 : 0 < m := by omega
  have hml0 : 0 < m - ℓ := by omega
  -- `fo` has `support.card = 5`, so `m - ℓ = 2 * d2` is even and `m` is odd.
  have hfo_d := reciprocal_support_decomp hforec hfodeg hml0
  set So := fo.support.filter (fun i => 0 < i ∧ 2 * i < m - ℓ)
  have hfo_mid : Even (m - ℓ) ∧ (m - ℓ) / 2 ∈ fo.support := by
    have hcard := hfo_d.1; rw [hfo_c] at hcard
    by_contra h; rw [ite_eq_right h] at hcard; omega
  obtain ⟨d2, hd2⟩ := hfo_mid.1
  have hm_eq : m = ℓ + 2 * d2 := by omega
  have hSo1 : So.card = 1 := by
    have hcard := hfo_d.1; rw [hfo_c, ite_eq_left hfo_mid] at hcard; omega
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hSo1
  have hk_in : k ∈ So := hk_eq ▸ Finset.mem_singleton_self k
  obtain ⟨-, hk0, h2k⟩ := Finset.mem_filter.mp hk_in
  have hfo_list : fo = polyOfList [0, k, d2, 2 * d2 - k, 2 * d2] := by
    apply polyOfList_eq_of_support hfo01 (by simp; omega)
    intro i; rw [hfo_d.2, hk_eq]
    simp only [Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    have hdiv : (m - ℓ) / 2 = d2 := by omega
    constructor
    · rintro (rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨_, _, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inr (Or.inl hdiv))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hfo_mid.1, hfo_mid.2, hdiv.symm⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inl (by omega))
  -- `fe` has `support.card = 6` and odd degree `m`, so `Se = {ℓ, a}` with `ℓ < a`, `2 * a < m`.
  have hfe_d := reciprocal_support_decomp hferec hfedeg hm0
  set Se := fe.support.filter (fun i => 0 < i ∧ 2 * i < m)
  have hm_odd : ¬ Even m := by
    obtain ⟨t, rfl⟩ := hℓ; rintro ⟨u, hu⟩; omega
  have hfe_mid : ¬ (Even m ∧ m / 2 ∈ fe.support) := fun h => hm_odd h.1
  have hSe2 : Se.card = 2 := by
    have hcard := hfe_d.1; rw [hfe_c, ite_eq_right hfe_mid] at hcard; omega
  obtain ⟨x, a, hxa, hSe_eq⟩ := finset_card_two_ordered hSe2
  have hℓ_Se : ℓ ∈ Se := Finset.mem_filter.mpr ⟨mem_support_iff.mpr (by omega), hℓ0, h2ℓ⟩
  have hx_in : x ∈ Se := hSe_eq ▸ Finset.mem_insert_self x {a}
  obtain ⟨-, hx0, h2x⟩ := Finset.mem_filter.mp hx_in
  have ha_in : a ∈ Se := hSe_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
  obtain ⟨-, ha0, h2a⟩ := Finset.mem_filter.mp ha_in
  have hx_eq_ℓ : x = ℓ := by
    have hx_mem : x ∈ fe.support :=
      (Finset.mem_filter.mp (hSe_eq ▸ Finset.mem_insert_self x {a})).1
    have hx_ge : ℓ ≤ x := by
      by_contra hlt
      exact mem_support_iff.mp hx_mem (hfe_low x hx0 (by omega))
    have hℓ_in : ℓ = x ∨ ℓ = a := by simpa [hSe_eq] using hℓ_Se
    omega
  subst x
  have hfe_list : fe = polyOfList [0, ℓ, a, m - a, m - ℓ, m] := by
    apply polyOfList_eq_of_support hfe01 (by simp; omega)
    intro i; rw [hfe_d.2, hSe_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | (rfl | rfl) | ⟨h1 | h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact absurd ⟨h1, h2⟩ hfe_mid
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (by omega), by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl (by omega), by omega⟩)))
      · exact Or.inr (Or.inl rfl)
  -- Filter `evenCounts_of_mod4` to `< m`: 10 elements.
  have hev := evenCounts_of_mod4 hfe_list hfo_list hℓ hdecomp hmod4
  have hlt10 : EvenCounts
      [ℓ + 2 * k, a, m - a, m - ℓ, ℓ + a, m - a + ℓ, ℓ + k, ℓ + d2, m - k, ℓ + k + d2] := by
    refine evenCounts_of_eq_count
      (evenCounts_lt_filter (m := m)
        (L₂ := [ℓ, ℓ + 2 * k, ℓ, a, m - a, m - ℓ, ℓ + a, m - a + ℓ, ℓ + k, ℓ + d2, m - k,
          ℓ + k + d2]) hev ?_ (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;> omega)) ?_
    · intro n hn
      simp only [pairSums, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
        List.nil_append, List.count_cons, List.count_nil, Nat.mul_zero, Nat.add_zero,
        Nat.zero_add]
      have hne : ∀ u : ℕ, m ≤ u → (u == n) = false := fun u hu => beq_false_of_ne (by omega)
      simp only [hne (ℓ + 2 * (2 * d2 - k)) (by omega),
        hne (ℓ + 2 * (2 * d2)) (by omega), hne m (by omega),
        hne (ℓ + (m - ℓ)) (by omega), hne (ℓ + m) (by omega),
        hne (a + (m - a)) (by omega), hne (a + (m - ℓ)) (by omega), hne (a + m) (by omega),
        hne (m - a + (m - ℓ)) (by omega), hne (m - a + m) (by omega),
        hne (m - ℓ + m) (by omega), hne (ℓ + (2 * d2)) (by omega),
        hne (ℓ + (k + (2 * d2 - k))) (by omega), hne (ℓ + (k + 2 * d2)) (by omega),
        hne (ℓ + (d2 + (2 * d2 - k))) (by omega), hne (ℓ + (d2 + 2 * d2)) (by omega),
        hne (ℓ + (2 * d2 - k + 2 * d2)) (by omega)]
      simp only [show ℓ + (m - a) = m - a + ℓ by omega, show ℓ + (2 * d2 - k) = m - k by omega,
        show ℓ + (k + d2) = ℓ + k + d2 by omega, Bool.false_eq_true, ite_false]
      omega
    · intro n; simp only [List.count_cons, List.count_nil]; omega
  -- Smallest element forces `a = ℓ + k`.
  have ha_eq : a = ℓ + k := by
    have hle1 : a ≤ ℓ + k := by
      by_contra hlt
      have hfront2 : EvenCounts
          ((ℓ + k) :: [ℓ + 2 * k, a, m - a, m - ℓ, ℓ + a, m - a + ℓ, ℓ + d2, m - k, ℓ + k + d2]) :=
        evenCounts_of_eq_count hlt10 fun n => by simp only [List.count_cons, List.count_nil]; omega
      have hmem2 := evenCounts_mem hfront2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem2
      rcases hmem2 with h | h | h | h | h | h | h | h | h <;> omega
    have hle2 : ℓ + k ≤ a := by
      by_contra hlt
      have hfront : EvenCounts
          (a :: [ℓ + 2 * k, m - a, m - ℓ, ℓ + a, m - a + ℓ, ℓ + k, ℓ + d2, m - k, ℓ + k + d2]) :=
        evenCounts_of_eq_count hlt10 fun n => by simp only [List.count_cons, List.count_nil]; omega
      have hmem := evenCounts_mem hfront
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h <;> omega
    omega
  -- Cancel `(a, ℓ + k)` and `(m - a + ℓ, m - k)` to get 6 elements.
  have hlt6 : EvenCounts [ℓ + 2 * k, 2 * d2 - k, 2 * d2, 2 * ℓ + k, ℓ + d2, ℓ + k + d2] := by
    refine evenCounts_of_eq_count hlt10 fun n => ?_
    have h1 : m - a + ℓ = m - k := by omega
    have h2 : m - a = 2 * d2 - k := by omega
    have h3 : m - ℓ = 2 * d2 := by omega
    have h4 : ℓ + a = 2 * ℓ + k := by omega
    rw [h1, h2, h3, h4, ha_eq]
    simp only [List.count_cons, List.count_nil]
    omega
  -- Parity sum forces `Odd k`.
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | hodd
    · exfalso
      have hpar := even_sum_mod_two_of_evenCounts hlt6
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hpar
      obtain ⟨u, rfl⟩ := hℓ
      obtain ⟨v, hv⟩ := hpar
      omega
    · exact hodd
  -- `2 * d2` is even; among the other 5 elements only `ℓ + d2` or `ℓ + k + d2` can be even.
  have hd2_case : d2 = ℓ ∨ d2 = ℓ + k := by
    have hfront : EvenCounts
        ((2 * d2) :: [ℓ + 2 * k, 2 * d2 - k, 2 * ℓ + k, ℓ + d2, ℓ + k + d2]) :=
      evenCounts_of_eq_count hlt6 fun n => by simp only [List.count_cons, List.count_nil]; omega
    have hmem := evenCounts_mem hfront
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    obtain ⟨u, rfl⟩ := hℓ
    obtain ⟨v, rfl⟩ := hk_odd
    rcases hmem with h | h | h | h | h <;> omega
  rcases hd2_case with hd2_eq | hd2_eq
  · -- `d2 = ℓ`: remaining 4 elements `[ℓ + 2 * k, 2 * ℓ - k, 2 * ℓ + k, 2 * ℓ + k]` → `ℓ = 3 * k`.
    subst d2
    have h4 : EvenCounts [ℓ + 2 * k, 2 * ℓ - k] :=
      evenCounts_of_eq_count hlt6 fun n => by
        simp only [List.count_cons, List.count_nil, show ℓ + ℓ = 2 * ℓ by omega,
          show ℓ + k + ℓ = 2 * ℓ + k by omega]
        omega
    have hℓ3k : ℓ = 3 * k := by
      have := evenCounts_pair_eq h4; omega
    -- `f = Φ₁₁(X ^ k) * Φ₁₅(X ^ k)` is reducible!
    let P : ℤ[X] := 1 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 12 +
      X ^ 13 + X ^ 15 + X ^ 18
    let A : ℤ[X] := 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 +
      X ^ 9 + X ^ 10
    let B : ℤ[X] := 1 - X + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8
    have hf_comp : f = P.comp (X ^ k) := by
      have ha4 : a = 4 * k := by omega
      have hm9 : m = 9 * k := by omega
      rw [hdecomp, hfe_list, hfo_list, ha4, hm9, hℓ3k, polyOfList_comp_sq, polyOfList_comp_sq,
        X_pow_mul_polyOfList, List.map_map]
      simp only [polyOfList, P, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Function.comp_def, add_comp, one_comp, pow_comp, X_comp, ← pow_mul, mul_zero, pow_zero,
        add_zero]
      have e1 : 9 * k - 4 * k = 5 * k := by omega
      have e2 : 9 * k - 3 * k = 6 * k := by omega
      have e3 : 2 * (3 * k) - k = 5 * k := by omega
      rw [e1, e2, e3]
      simp only [show 2 * (3 * k) = 6 * k by omega, show 2 * (4 * k) = 8 * k by omega,
        show 2 * (5 * k) = 10 * k by omega, show 2 * (6 * k) = 12 * k by omega,
        show 2 * (9 * k) = 18 * k by omega, show 3 * k + 2 * k = 5 * k by omega,
        show 3 * k + 6 * k = 9 * k by omega, show 3 * k + 10 * k = 13 * k by omega,
        show 3 * k + 12 * k = 15 * k by omega,
        show k * 3 = 3 * k by omega, show k * 5 = 5 * k by omega, show k * 6 = 6 * k by omega,
        show k * 8 = 8 * k by omega, show k * 9 = 9 * k by omega, show k * 10 = 10 * k by omega,
        show k * 12 = 12 * k by omega, show k * 13 = 13 * k by omega,
        show k * 15 = 15 * k by omega, show k * 18 = 18 * k by omega]
      ring
    refine not_irreducible_of_comp_factor hk0 hf_comp (A := A) (B := B) (by dsimp [P, A, B]; ring)
      ?_ ?_ hirr
    · exact Nat.pos_of_ne_zero fun h => by
        have := congrArg (fun p : ℤ[X] => p.coeff 10) (eq_C_of_natDegree_eq_zero h)
        simp [A, coeff_X, coeff_one] at this
    · exact Nat.pos_of_ne_zero fun h => by
        have := congrArg (fun p : ℤ[X] => p.coeff 8) (eq_C_of_natDegree_eq_zero h)
        simp [B, coeff_X, coeff_one] at this
  · -- `d2 = ℓ + k`: remaining 4 elements give `k = ℓ`, `m = 5 * ℓ`, `f ∣ X ^ (11 * ℓ) - 1`.
    have h4 : EvenCounts [ℓ + 2 * k, 2 * ℓ + k] :=
      evenCounts_of_eq_count hlt6 fun n => by
        simp only [List.count_cons, List.count_nil, hd2_eq,
          show 2 * (ℓ + k) - k = 2 * ℓ + k by omega, show ℓ + (ℓ + k) = 2 * ℓ + k by omega,
          show ℓ + k + (ℓ + k) = 2 * (ℓ + k) by omega]
        omega
    have hkℓ : k = ℓ := by have := evenCounts_pair_eq h4; omega
    subst k
    have hf_eq : f = 1 + X ^ ℓ + X ^ (2 * ℓ) + X ^ (3 * ℓ) + X ^ (4 * ℓ) + X ^ (5 * ℓ) +
        X ^ (6 * ℓ) + X ^ (7 * ℓ) + X ^ (8 * ℓ) + X ^ (9 * ℓ) + X ^ (10 * ℓ) := by
      rw [hdecomp, hfe_list, hfo_list, polyOfList_comp_sq, polyOfList_comp_sq,
        X_pow_mul_polyOfList, List.map_map]
      simp only [polyOfList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Function.comp_def, mul_zero, pow_zero, add_zero, hd2_eq, ha_eq, hm_eq,
        show ℓ + ℓ = 2 * ℓ by omega,
        show 5 * ℓ - 2 * ℓ = 3 * ℓ by omega, show 5 * ℓ - ℓ = 4 * ℓ by omega,
        show 2 * (2 * ℓ) = 4 * ℓ by omega, show 2 * (3 * ℓ) = 6 * ℓ by omega,
        show 2 * (4 * ℓ) = 8 * ℓ by omega, show 2 * (5 * ℓ) = 10 * ℓ by omega,
        show 4 * ℓ - ℓ = 3 * ℓ by omega, show ℓ + 2 * ℓ = 3 * ℓ by omega,
        show ℓ + 4 * ℓ = 5 * ℓ by omega, show ℓ + 6 * ℓ = 7 * ℓ by omega,
        show ℓ + 8 * ℓ = 9 * ℓ by omega]
      ring
    refine false_of_geom_sum hℓ0 (by decide : 0 < 11) hirr hmonic hnc ?_
    rw [hf_eq]
    have hp : ∀ j : ℕ, (X : ℤ[X]) ^ (j * ℓ) = (X ^ ℓ) ^ j := fun j => by
      rw [← pow_mul, mul_comm]
    rw [hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9, hp 10, hp 11]
    ring

/-- Case `(8, 4)`: `fe.support.card = 8`, `fo.support.card = 4`, `f(1) = 12`. -/
private theorem false_of_card_8_4 {f fe fo : ℤ[X]} {m ℓ : ℕ}
    (hirr : Irreducible f)
    (hfe01 : IsZeroOnePoly fe) (hfo01 : IsZeroOnePoly fo)
    (hferec : IsReciprocalPoly fe) (hforec : IsReciprocalPoly fo)
    (hfedeg : fe.natDegree = m) (hfodeg : fo.natDegree = m - ℓ)
    (hℓ : Odd ℓ) (hℓ0 : 0 < ℓ) (h2ℓ : 2 * ℓ < m)
    (hfe_low : ∀ e, 0 < e → e < ℓ → fe.coeff e = 0) (_hfe_ℓ : fe.coeff ℓ = 1)
    (hdecomp : f = fe.comp (X ^ 2) + X ^ ℓ * fo.comp (X ^ 2))
    (hmod4 : (f.comp (X ^ 2)).map (Int.castRingHom (ZMod 4)) =
      (f * f.comp (-X)).map (Int.castRingHom (ZMod 4)))
    (hm_odd : Odd m) (hfe_c : fe.support.card = 8) (hfo_c : fo.support.card = 4) : False := by
  have hm0 : 0 < m := by omega
  have hml0 : 0 < m - ℓ := by omega
  -- `fe` has `Se = {ℓ, a, b}` with `ℓ < a < b`, `2 * b < m`.
  have hfe_d := reciprocal_support_decomp hferec hfedeg hm0
  set Se := fe.support.filter (fun i => 0 < i ∧ 2 * i < m)
  have hfe_mid : ¬ (Even m ∧ m / 2 ∈ fe.support) := fun h =>
    (Nat.not_even_iff_odd.mpr hm_odd) h.1
  have hSe3 : Se.card = 3 := by
    have hcard := hfe_d.1; rw [hfe_c, ite_eq_right hfe_mid] at hcard; omega
  obtain ⟨x, a, b, hxa, hab, hSe_eq⟩ := finset_card_three_ordered hSe3
  have hℓ_Se : ℓ ∈ Se := Finset.mem_filter.mpr ⟨mem_support_iff.mpr (by omega), hℓ0, h2ℓ⟩
  have hx_in : x ∈ Se := hSe_eq ▸ Finset.mem_insert_self x _
  obtain ⟨-, hx0, h2x⟩ := Finset.mem_filter.mp hx_in
  have hb_in : b ∈ Se := hSe_eq ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  obtain ⟨-, hb0, h2b⟩ := Finset.mem_filter.mp hb_in
  have hx_eq_ℓ : x = ℓ := by
    have hx_mem : x ∈ fe.support :=
      (Finset.mem_filter.mp (hSe_eq ▸ Finset.mem_insert_self x _)).1
    have hx_ge : ℓ ≤ x := by
      by_contra hlt; exact mem_support_iff.mp hx_mem (hfe_low x hx0 (by omega))
    have hℓ_in : ℓ = x ∨ ℓ = a ∨ ℓ = b := by simpa [hSe_eq] using hℓ_Se
    omega
  subst x
  have hfe_list : fe = polyOfList [0, ℓ, a, b, m - b, m - a, m - ℓ, m] := by
    apply polyOfList_eq_of_support hfe01 (by simp; omega)
    intro i; rw [hfe_d.2, hSe_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | (rfl | rfl | rfl) | ⟨h1 | h1 | h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · exact absurd ⟨h1, h2⟩ hfe_mid
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (by omega)), by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl (by omega)), by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl (by omega), by omega⟩)))
      · exact Or.inr (Or.inl rfl)
  -- `fo` has `support.card = 4` (even), so `fo = [0, k, m - ℓ - k, m - ℓ]`.
  have hfo_d := reciprocal_support_decomp hforec hfodeg hml0
  set So := fo.support.filter (fun i => 0 < i ∧ 2 * i < m - ℓ)
  have hfo_mid : ¬ (Even (m - ℓ) ∧ (m - ℓ) / 2 ∈ fo.support) := by
    have hcard := hfo_d.1; rw [hfo_c] at hcard
    intro h; rw [ite_eq_left h] at hcard; omega
  have hSo1 : So.card = 1 := by
    have hcard := hfo_d.1; rw [hfo_c, ite_eq_right hfo_mid] at hcard; omega
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hSo1
  have hk_in : k ∈ So := hk_eq ▸ Finset.mem_singleton_self k
  obtain ⟨-, hk0, h2k⟩ := Finset.mem_filter.mp hk_in
  have hfo_list : fo = polyOfList [0, k, m - ℓ - k, m - ℓ] := by
    apply polyOfList_eq_of_support hfo01 (by simp; omega)
    intro i; rw [hfo_d.2, hk_eq]
    simp only [Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact absurd ⟨h1, h2⟩ hfo_mid
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inl rfl)
  -- Filter `evenCounts_of_mod4` to `< m`: 14 elements.
  have hev := evenCounts_of_mod4 hfe_list hfo_list hℓ hdecomp hmod4
  have hlt14 : EvenCounts [ℓ + 2 * k, ℓ + k, m - k, a, b, m - b, m - a, m - ℓ,
      ℓ + a, ℓ + b, m - b + ℓ, m - a + ℓ, a + b, m - b + a] := by
    refine evenCounts_of_eq_count
      (evenCounts_lt_filter (m := m)
        (L₂ := [ℓ, ℓ + 2 * k, ℓ + k, m - k, ℓ, a, b, m - b, m - a, m - ℓ,
          ℓ + a, ℓ + b, m - b + ℓ, m - a + ℓ, a + b, m - b + a]) hev ?_ (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;> omega)) ?_
    · intro n hn
      simp only [pairSums, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
        List.nil_append, List.count_cons, List.count_nil, Nat.mul_zero, Nat.add_zero,
        Nat.zero_add]
      have hne : ∀ u : ℕ, m ≤ u → (u == n) = false := fun u hu => beq_false_of_ne (by omega)
      simp only [hne (ℓ + 2 * (m - ℓ - k)) (by omega), hne (ℓ + 2 * (m - ℓ)) (by omega),
        hne m (by omega), hne (ℓ + (m - ℓ)) (by omega), hne (ℓ + m) (by omega),
        hne (a + (m - a)) (by omega), hne (a + (m - ℓ)) (by omega), hne (a + m) (by omega),
        hne (b + (m - b)) (by omega), hne (b + (m - a)) (by omega), hne (b + (m - ℓ)) (by omega),
        hne (b + m) (by omega), hne (m - b + (m - a)) (by omega),
        hne (m - b + (m - ℓ)) (by omega), hne (m - b + m) (by omega),
        hne (m - a + (m - ℓ)) (by omega), hne (m - a + m) (by omega),
        hne (m - ℓ + m) (by omega),
        hne (ℓ + (k + (m - ℓ - k))) (by omega), hne (ℓ + (k + (m - ℓ))) (by omega),
        hne (ℓ + (m - ℓ - k + (m - ℓ))) (by omega)]
      simp only [show ℓ + (m - b) = m - b + ℓ by omega, show ℓ + (m - a) = m - a + ℓ by omega,
        show a + (m - b) = m - b + a by omega, show ℓ + (m - ℓ - k) = m - k by omega,
        Bool.false_eq_true, ite_false]
      omega
    · intro n; simp only [List.count_cons, List.count_nil]; omega
  -- Smallest element forces `a = ℓ + k`.
  have ha_eq : a = ℓ + k := by
    have hle1 : a ≤ ℓ + k := by
      by_contra hlt
      have hfront : EvenCounts ((ℓ + k) :: [ℓ + 2 * k, m - k, a, b, m - b, m - a, m - ℓ,
          ℓ + a, ℓ + b, m - b + ℓ, m - a + ℓ, a + b, m - b + a]) :=
        evenCounts_of_eq_count hlt14 fun n => by simp only [List.count_cons, List.count_nil]; omega
      have hmem := evenCounts_mem hfront
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    have hle2 : ℓ + k ≤ a := by
      by_contra hlt
      have hfront : EvenCounts (a :: [ℓ + 2 * k, ℓ + k, m - k, b, m - b, m - a, m - ℓ,
          ℓ + a, ℓ + b, m - b + ℓ, m - a + ℓ, a + b, m - b + a]) :=
        evenCounts_of_eq_count hlt14 fun n => by simp only [List.count_cons, List.count_nil]; omega
      have hmem := evenCounts_mem hfront
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    omega
  -- Cancel `(a, ℓ + k)` and `(m - a + ℓ, m - k)` → 10 elements.
  have hlt10 : EvenCounts [ℓ + 2 * k, b, m - b, m - ℓ - k, m - ℓ, 2 * ℓ + k,
      ℓ + b, m - b + ℓ, ℓ + k + b, m - b + ℓ + k] := by
    refine evenCounts_of_eq_count hlt14 fun n => ?_
    have h1 : m - a + ℓ = m - k := by omega
    have h2 : m - a = m - ℓ - k := by omega
    have h3 : ℓ + a = 2 * ℓ + k := by omega
    have h4 : a + b = ℓ + k + b := by omega
    have h5 : m - b + a = m - b + ℓ + k := by omega
    rw [h1, h2, h3, h4, h5, ha_eq]
    simp only [List.count_cons, List.count_nil]
    omega
  -- Largest element forces `b = 2 * ℓ + k`.
  have hb_eq : b = 2 * ℓ + k := by
    have hle1 : m - ℓ ≤ m - b + ℓ + k := by
      by_contra hlt
      have hfront : EvenCounts ((m - ℓ) :: [ℓ + 2 * k, b, m - b, m - ℓ - k, 2 * ℓ + k,
          ℓ + b, m - b + ℓ, ℓ + k + b, m - b + ℓ + k]) :=
        evenCounts_of_eq_count hlt10 fun n => by simp only [List.count_cons, List.count_nil]; omega
      have hmem := evenCounts_mem hfront
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h <;> omega
    have hle2 : m - b + ℓ + k ≤ m - ℓ := by
      by_contra hlt
      have hfront2 : EvenCounts ((m - b + ℓ + k) :: [ℓ + 2 * k, b, m - b, m - ℓ - k, m - ℓ,
          2 * ℓ + k, ℓ + b, m - b + ℓ, ℓ + k + b]) :=
        evenCounts_of_eq_count hlt10 fun n => by simp only [List.count_cons, List.count_nil]; omega
      have hmem2 := evenCounts_mem hfront2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem2
      rcases hmem2 with h | h | h | h | h | h | h | h | h <;> omega
    omega
  -- Cancel 3 pairs → 4 elements `[ℓ + 2 * k, m - 2 * ℓ - k, 3 * ℓ + k, 3 * ℓ + 2 * k]`.
  have hlt4 : EvenCounts [ℓ + 2 * k, m - 2 * ℓ - k, 3 * ℓ + k, 3 * ℓ + 2 * k] := by
    refine evenCounts_of_eq_count hlt10 fun n => ?_
    have h1 : m - b + ℓ + k = m - ℓ := by omega
    have h2 : m - b + ℓ = m - ℓ - k := by omega
    have h3 : m - b = m - 2 * ℓ - k := by omega
    have h4 : ℓ + b = 3 * ℓ + k := by omega
    have h5 : ℓ + k + b = 3 * ℓ + 2 * k := by omega
    rw [h1, h2, h3, h4, h5, hb_eq]
    simp only [List.count_cons, List.count_nil]
    omega
  obtain ⟨hk2ℓ, hm11ℓ⟩ : k = 2 * ℓ ∧ m = 11 * ℓ := by
    rcases evenCounts_quad_cases hlt4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  -- `f = (1 + y^3 + y^6) * q(y)` where `y = X ^ ℓ`, reducible!
  let P : ℤ[X] := 1 + X + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 8 + X ^ 14 + X ^ 16 + X ^ 17 +
    X ^ 20 + X ^ 21 + X ^ 22
  let A : ℤ[X] := 1 + X ^ 3 + X ^ 6
  let B : ℤ[X] := 1 + X + X ^ 2 - X ^ 3 - X ^ 4 + X ^ 6 + X ^ 10 - X ^ 12 - X ^ 13 +
    X ^ 14 + X ^ 15 + X ^ 16
  have hf_comp : f = P.comp (X ^ ℓ) := by
    rw [hdecomp, hfe_list, hfo_list, polyOfList_comp_sq, polyOfList_comp_sq,
      X_pow_mul_polyOfList, List.map_map]
    simp only [polyOfList, P, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Function.comp_def, add_comp, one_comp, pow_comp, X_comp, ← pow_mul, mul_zero, pow_zero,
      add_zero, show a = 3 * ℓ by omega, show b = 4 * ℓ by omega, hk2ℓ, hm11ℓ,
      show 11 * ℓ - 4 * ℓ = 7 * ℓ by omega, show 11 * ℓ - 3 * ℓ = 8 * ℓ by omega,
      show 11 * ℓ - ℓ = 10 * ℓ by omega, show 10 * ℓ - 2 * ℓ = 8 * ℓ by omega,
      show 2 * (3 * ℓ) = 6 * ℓ by omega, show 2 * (4 * ℓ) = 8 * ℓ by omega,
      show 2 * (7 * ℓ) = 14 * ℓ by omega, show 2 * (8 * ℓ) = 16 * ℓ by omega,
      show 2 * (10 * ℓ) = 20 * ℓ by omega, show 2 * (11 * ℓ) = 22 * ℓ by omega,
      show ℓ + 2 * (2 * ℓ) = 5 * ℓ by omega, show ℓ * 2 = 2 * ℓ by omega,
      show ℓ * 5 = 5 * ℓ by omega, show ℓ * 6 = 6 * ℓ by omega, show ℓ * 8 = 8 * ℓ by omega,
      show ℓ * 14 = 14 * ℓ by omega, show ℓ * 16 = 16 * ℓ by omega,
      show ℓ * 17 = 17 * ℓ by omega, show ℓ * 20 = 20 * ℓ by omega,
      show ℓ * 21 = 21 * ℓ by omega, show ℓ * 22 = 22 * ℓ by omega]
    ring
  refine not_irreducible_of_comp_factor hℓ0 hf_comp (A := A) (B := B) (by dsimp [P, A, B]; ring)
    ?_ ?_ hirr
  · exact Nat.pos_of_ne_zero fun h => by
      have := congrArg (fun p : ℤ[X] => p.coeff 6) (eq_C_of_natDegree_eq_zero h)
      simp [A, coeff_one] at this
  · exact Nat.pos_of_ne_zero fun h => by
      have := congrArg (fun p : ℤ[X] => p.coeff 16) (eq_C_of_natDegree_eq_zero h)
      simp [B, coeff_X, coeff_one] at this

/-- Purely arithmetic solver for the 12-element even-multiplicity list of Case `(7, 6)`. -/
private theorem card_7_6_params {ℓ k c d1 : ℕ}
    (hℓ : Odd ℓ) (hℓ0 : 0 < ℓ) (hk0 : 0 < k) (hkc : k < c)
    (h2a : 2 * (ℓ + k) < 2 * d1) (h2c : 2 * c < 2 * d1 - ℓ)
    (hlt12 : EvenCounts [ℓ + 2 * k, ℓ + 2 * c, ℓ + c, 2 * d1 - c, ℓ + k + c,
      2 * d1 - c + k, d1, 2 * d1 - ℓ - k, 2 * d1 - ℓ, 2 * ℓ + k, ℓ + d1, ℓ + k + d1]) :
    (k = ℓ ∧ c = 2 * ℓ ∧ d1 = 3 * ℓ) ∨
    (ℓ = 3 * k ∧ c = 3 * k ∧ d1 = 5 * k) ∨
    (∃ t, 0 < t ∧ ℓ = 3 * t ∧ k = 2 * t ∧ c = 3 * t ∧ d1 = 6 * t) := by
  have hd_cases : d1 = 2 * c - k ∨ d1 = ℓ + k + c ∨ d1 = ℓ + c ∨
      d1 = 2 * ℓ + 2 * k ∨ d1 = 2 * ℓ + k := by
    have hfront : EvenCounts ((ℓ + k + d1) :: [ℓ + 2 * k, ℓ + 2 * c, ℓ + c, 2 * d1 - c,
        ℓ + k + c, 2 * d1 - c + k, d1, 2 * d1 - ℓ - k, 2 * d1 - ℓ, 2 * ℓ + k, ℓ + d1]) :=
      evenCounts_of_eq_count hlt12 fun n => by simp only [List.count_cons, List.count_nil]; omega
    have hmem := evenCounts_mem hfront
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> omega
  rcases hd_cases with hd | hd | hd | hd | hd
  · -- Subcase 1: `d1 = 2 * c - k`.
    have h10 : EvenCounts [ℓ + 2 * k, ℓ + c, 3 * c - 2 * k, ℓ + k + c, 3 * c - k, 2 * c - k,
        4 * c - ℓ - 3 * k, 4 * c - ℓ - 2 * k, 2 * ℓ + k, ℓ + 2 * c - k] := by
      refine evenCounts_of_eq_count hlt12 fun n => ?_
      have e1 : 2 * d1 - c + k = 3 * c - k := by omega
      have e2 : 2 * d1 - c = 3 * c - 2 * k := by omega
      have e3 : 2 * d1 - ℓ - k = 4 * c - ℓ - 3 * k := by omega
      have e4 : 2 * d1 - ℓ = 4 * c - ℓ - 2 * k := by omega
      have e5 : ℓ + k + d1 = ℓ + 2 * c := by omega
      have e6 : ℓ + d1 = ℓ + 2 * c - k := by omega
      rw [e1, e2, e3, e4, e5, e6, hd]
      simp only [List.count_cons, List.count_nil]
      omega
    have hmax_cases : c = ℓ ∨ c = ℓ + k := by
      rcases lt_trichotomy c ℓ with hlt | heq | hgt
      · exfalso
        have hfront : EvenCounts ((ℓ + 2 * c - k) :: [ℓ + 2 * k, ℓ + c, 3 * c - 2 * k,
            ℓ + k + c, 3 * c - k, 2 * c - k, 4 * c - ℓ - 3 * k, 4 * c - ℓ - 2 * k, 2 * ℓ + k]) :=
          evenCounts_of_eq_count h10 fun n => by simp only [List.count_cons, List.count_nil]; omega
        have hmem := evenCounts_mem hfront
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h | h | h | h <;> omega
      · exact Or.inl heq
      · rcases lt_trichotomy c (ℓ + k) with hlt2 | heq2 | hgt2
        · exfalso
          have hfront : EvenCounts ((3 * c - k) :: [ℓ + 2 * k, ℓ + c, 3 * c - 2 * k,
              ℓ + k + c, 2 * c - k, 4 * c - ℓ - 3 * k, 4 * c - ℓ - 2 * k, 2 * ℓ + k,
              ℓ + 2 * c - k]) :=
            evenCounts_of_eq_count h10 fun n => by
              simp only [List.count_cons, List.count_nil]; omega
          have hmem := evenCounts_mem hfront
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h | h | h | h | h | h <;> omega
        · exact Or.inr heq2
        · exfalso
          have hfront : EvenCounts ((4 * c - ℓ - 2 * k) :: [ℓ + 2 * k, ℓ + c, 3 * c - 2 * k,
              ℓ + k + c, 3 * c - k, 2 * c - k, 4 * c - ℓ - 3 * k, 2 * ℓ + k, ℓ + 2 * c - k]) :=
            evenCounts_of_eq_count h10 fun n => by
              simp only [List.count_cons, List.count_nil]; omega
          have hmem := evenCounts_mem hfront
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h | h | h | h | h | h <;> omega
    rcases hmax_cases with hc_eq | hc_eq
    · subst c
      have h4 : EvenCounts [ℓ + 2 * k, 2 * ℓ, 2 * ℓ - k, 3 * ℓ - 3 * k] := by
        refine evenCounts_of_eq_count h10 fun n => ?_
        have e1 : ℓ + ℓ = 2 * ℓ := by omega
        have e2 : ℓ + k + ℓ = 2 * ℓ + k := by omega
        have e3 : 4 * ℓ - ℓ - 3 * k = 3 * ℓ - 3 * k := by omega
        have e4 : 4 * ℓ - ℓ - 2 * k = 3 * ℓ - 2 * k := by omega
        have e5 : ℓ + 2 * ℓ - k = 3 * ℓ - k := by omega
        rw [e1, e2, e3, e4, e5]
        simp only [List.count_cons, List.count_nil]
        omega
      rcases evenCounts_quad_cases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨u, hu⟩ := hℓ; omega
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · omega
    · have h4 : EvenCounts [ℓ + 2 * k, 2 * ℓ + 2 * k, 2 * ℓ + k, 3 * ℓ + k] := by
        refine evenCounts_of_eq_count h10 fun n => ?_
        have e1 : ℓ + c = 2 * ℓ + k := by omega
        have e2 : 3 * c - 2 * k = 3 * ℓ + k := by omega
        have e3 : ℓ + k + c = 2 * ℓ + 2 * k := by omega
        have e4 : 3 * c - k = 3 * ℓ + 2 * k := by omega
        have e5 : 2 * c - k = 2 * ℓ + k := by omega
        have e6 : 4 * c - ℓ - 3 * k = 3 * ℓ + k := by omega
        have e7 : 4 * c - ℓ - 2 * k = 3 * ℓ + 2 * k := by omega
        have e8 : ℓ + 2 * c - k = 3 * ℓ + k := by omega
        rw [e1, e2, e3, e4, e5, e6, e7, e8]
        simp only [List.count_cons, List.count_nil]
        omega
      rcases evenCounts_quad_cases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · exact Or.inl ⟨by omega, by omega, by omega⟩
      · omega
  · -- Subcase 2: `d1 = ℓ + k + c`.
    have h8 : EvenCounts [ℓ + 2 * k, ℓ + 2 * c, ℓ + c, 2 * ℓ + 3 * k + c, ℓ + k + 2 * c,
        ℓ + 2 * k + 2 * c, 2 * ℓ + k, 2 * ℓ + k + c] := by
      refine evenCounts_of_eq_count hlt12 fun n => ?_
      have e1 : 2 * d1 - c + k = 2 * ℓ + 3 * k + c := by omega
      have e2 : 2 * d1 - c = 2 * ℓ + 2 * k + c := by omega
      have e3 : 2 * d1 - ℓ - k = ℓ + k + 2 * c := by omega
      have e4 : 2 * d1 - ℓ = ℓ + 2 * k + 2 * c := by omega
      have e5 : ℓ + k + d1 = 2 * ℓ + 2 * k + c := by omega
      have e6 : ℓ + d1 = 2 * ℓ + k + c := by omega
      rw [e1, e2, e3, e4, e5, e6, hd]
      simp only [List.count_cons, List.count_nil]
      omega
    have hfront : EvenCounts ((ℓ + 2 * k + 2 * c) :: [ℓ + 2 * k, ℓ + 2 * c, ℓ + c,
        2 * ℓ + 3 * k + c, ℓ + k + 2 * c, 2 * ℓ + k, 2 * ℓ + k + c]) :=
      evenCounts_of_eq_count h8 fun n => by simp only [List.count_cons, List.count_nil]; omega
    have hmem := evenCounts_mem hfront
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · exfalso
      have h2 : EvenCounts [ℓ + 2 * k, 3 * ℓ + 3 * k] := by
        refine evenCounts_of_eq_count h8 fun n => ?_
        have e1 : ℓ + 2 * c = 3 * ℓ + 2 * k := by omega
        have e2 : ℓ + c = 2 * ℓ + k := by omega
        have e3 : 2 * ℓ + 3 * k + c = 3 * ℓ + 4 * k := by omega
        have e4 : ℓ + k + 2 * c = 3 * ℓ + 3 * k := by omega
        have e5 : ℓ + 2 * k + 2 * c = 3 * ℓ + 4 * k := by omega
        have e6 : 2 * ℓ + k + c = 3 * ℓ + 2 * k := by omega
        rw [e1, e2, e3, e4, e5, e6]
        simp only [List.count_cons, List.count_nil]
        omega
      have := evenCounts_pair_eq h2; omega
    · omega
    · exfalso
      have h6 : EvenCounts ((5 * c + 5 * k) :: [2 * c + 3 * k, 4 * c + k, 3 * c + k,
          4 * c + 2 * k, 5 * c + 3 * k]) := by
        refine evenCounts_of_eq_count h8 fun n => ?_
        have e6 : ℓ + 2 * k + 2 * c = 4 * c + 3 * k := by omega
        have e7 : 2 * ℓ + k + c = 5 * c + 3 * k := by omega
        have e8 : 2 * ℓ + k = 4 * c + 3 * k := by omega
        have e1 : ℓ + 2 * k = 2 * c + 3 * k := by omega
        have e2 : ℓ + 2 * c = 4 * c + k := by omega
        have e3 : ℓ + c = 3 * c + k := by omega
        have e4 : 2 * ℓ + 3 * k + c = 5 * c + 5 * k := by omega
        have e5 : ℓ + k + 2 * c = 4 * c + 2 * k := by omega
        rw [e6, e7, e8, e1, e2, e3, e4, e5]
        simp only [List.count_cons, List.count_nil]
        omega
      have hmem6 := evenCounts_mem h6
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem6
      rcases hmem6 with h' | h' | h' | h' | h' <;> omega
    · exfalso
      have h6 : EvenCounts ((3 * c + 5 * k) :: [c + 3 * k, 3 * c + k, 2 * c + k,
          3 * c + 2 * k, 2 * c + 3 * k]) := by
        refine evenCounts_of_eq_count h8 fun n => ?_
        have e6 : ℓ + 2 * k + 2 * c = 3 * c + 3 * k := by omega
        have e7 : 2 * ℓ + k + c = 3 * c + 3 * k := by omega
        have e8 : 2 * ℓ + k = 2 * c + 3 * k := by omega
        have e1 : ℓ + 2 * k = c + 3 * k := by omega
        have e2 : ℓ + 2 * c = 3 * c + k := by omega
        have e3 : ℓ + c = 2 * c + k := by omega
        have e4 : 2 * ℓ + 3 * k + c = 3 * c + 5 * k := by omega
        have e5 : ℓ + k + 2 * c = 3 * c + 2 * k := by omega
        rw [e6, e7, e8, e1, e2, e3, e4, e5]
        simp only [List.count_cons, List.count_nil]
        omega
      have hmem6 := evenCounts_mem h6
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem6
      rcases hmem6 with h' | h' | h' | h' | h' <;> omega
  · -- Subcase 3: `d1 = ℓ + c`.
    have h4 : EvenCounts [ℓ + 2 * k, ℓ + k + c, ℓ + 2 * c - k, 2 * ℓ + k] := by
      refine evenCounts_of_eq_count hlt12 fun n => ?_
      have e1 : 2 * d1 - c + k = 2 * ℓ + c + k := by omega
      have e2 : 2 * d1 - c = 2 * ℓ + c := by omega
      have e3 : 2 * d1 - ℓ - k = ℓ + 2 * c - k := by omega
      have e4 : 2 * d1 - ℓ = ℓ + 2 * c := by omega
      have e5 : ℓ + k + d1 = 2 * ℓ + c + k := by omega
      have e6 : ℓ + d1 = 2 * ℓ + c := by omega
      rw [e1, e2, e3, e4, e5, e6, hd]
      simp only [List.count_cons, List.count_nil]
      omega
    rcases evenCounts_quad_cases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · have h2k_even : 2 ∣ k := by omega
      obtain ⟨t, ht⟩ := h2k_even
      exact Or.inr (Or.inr ⟨t, by omega, by omega, by omega, by omega, by omega⟩)
    · omega
  · -- Subcase 4: `d1 = 2 * ℓ + 2 * k`.
    exfalso
    have h10 : EvenCounts [ℓ + 2 * k, ℓ + 2 * c, ℓ + c, 4 * ℓ + 4 * k - c, ℓ + k + c,
        4 * ℓ + 5 * k - c, 2 * ℓ + 2 * k, 3 * ℓ + 4 * k, 2 * ℓ + k, 3 * ℓ + 2 * k] := by
      refine evenCounts_of_eq_count hlt12 fun n => ?_
      have e1 : 2 * d1 - c + k = 4 * ℓ + 5 * k - c := by omega
      have e2 : 2 * d1 - c = 4 * ℓ + 4 * k - c := by omega
      have e3 : 2 * d1 - ℓ - k = 3 * ℓ + 3 * k := by omega
      have e4 : 2 * d1 - ℓ = 3 * ℓ + 4 * k := by omega
      have e5 : ℓ + k + d1 = 3 * ℓ + 3 * k := by omega
      have e6 : ℓ + d1 = 3 * ℓ + 2 * k := by omega
      rw [e1, e2, e3, e4, e5, e6, hd]
      simp only [List.count_cons, List.count_nil]
      omega
    have hfront : EvenCounts ((4 * ℓ + 5 * k - c) :: [ℓ + 2 * k, ℓ + 2 * c, ℓ + c,
        4 * ℓ + 4 * k - c, ℓ + k + c, 2 * ℓ + 2 * k, 3 * ℓ + 4 * k, 2 * ℓ + k, 3 * ℓ + 2 * k]) :=
      evenCounts_of_eq_count h10 fun n => by simp only [List.count_cons, List.count_nil]; omega
    have hmem := evenCounts_mem hfront
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h
    · omega
    · have h8 : EvenCounts ((3 * ℓ + 4 * k) :: [ℓ + 2 * k, ℓ + c, 4 * ℓ + 4 * k - c,
          ℓ + k + c, 2 * ℓ + 2 * k, 2 * ℓ + k, 3 * ℓ + 2 * k]) :=
        evenCounts_of_eq_count h10 fun n => by
          rw [h]; simp only [List.count_cons, List.count_nil]; omega
      have hmem8 := evenCounts_mem h8
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem8
      rcases hmem8 with h' | h' | h' | h' | h' | h' | h' <;> omega
    · omega
    · omega
    · omega
    · omega
    · have h2 : EvenCounts [ℓ + 2 * k, 3 * ℓ + 3 * k] := by
        refine evenCounts_of_eq_count h10 fun n => ?_
        have e1 : ℓ + 2 * c = 3 * ℓ + 2 * k := by omega
        have e2 : ℓ + c = 2 * ℓ + k := by omega
        have e3 : 4 * ℓ + 4 * k - c = 3 * ℓ + 3 * k := by omega
        have e4 : ℓ + k + c = 2 * ℓ + 2 * k := by omega
        have e5 : 4 * ℓ + 5 * k - c = 3 * ℓ + 4 * k := by omega
        rw [e1, e2, e3, e4, e5]
        simp only [List.count_cons, List.count_nil]
        omega
      have := evenCounts_pair_eq h2; omega
    · omega
    · have h8 : EvenCounts ((3 * ℓ + 6 * k) :: [ℓ + 2 * k, 2 * ℓ + 3 * k, 3 * ℓ + k,
          2 * ℓ + 4 * k, 2 * ℓ + 2 * k, 3 * ℓ + 4 * k, 2 * ℓ + k]) := by
        refine evenCounts_of_eq_count h10 fun n => ?_
        have e1 : ℓ + 2 * c = 3 * ℓ + 6 * k := by omega
        have e2 : ℓ + c = 2 * ℓ + 3 * k := by omega
        have e3 : 4 * ℓ + 4 * k - c = 3 * ℓ + k := by omega
        have e4 : ℓ + k + c = 2 * ℓ + 4 * k := by omega
        have e5 : 4 * ℓ + 5 * k - c = 3 * ℓ + 2 * k := by omega
        rw [e1, e2, e3, e4, e5]
        simp only [List.count_cons, List.count_nil]
        omega
      have hmem8 := evenCounts_mem h8
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem8
      rcases hmem8 with h' | h' | h' | h' | h' | h' | h' <;> omega
  · -- Subcase 5: `d1 = 2 * ℓ + k`.
    have h6 : EvenCounts [ℓ + 2 * k, ℓ + 2 * c, ℓ + c, 4 * ℓ + 2 * k - c, ℓ + k + c,
        4 * ℓ + 3 * k - c] := by
      refine evenCounts_of_eq_count hlt12 fun n => ?_
      have e1 : 2 * d1 - c + k = 4 * ℓ + 3 * k - c := by omega
      have e2 : 2 * d1 - c = 4 * ℓ + 2 * k - c := by omega
      have e3 : 2 * d1 - ℓ - k = 3 * ℓ + k := by omega
      have e4 : 2 * d1 - ℓ = 3 * ℓ + 2 * k := by omega
      have e5 : ℓ + k + d1 = 3 * ℓ + 2 * k := by omega
      have e6 : ℓ + d1 = 3 * ℓ + k := by omega
      rw [e1, e2, e3, e4, e5, e6, hd]
      simp only [List.count_cons, List.count_nil]
      omega
    have hfront : EvenCounts ((4 * ℓ + 3 * k - c) :: [ℓ + 2 * k, ℓ + 2 * c, ℓ + c,
        4 * ℓ + 2 * k - c, ℓ + k + c]) :=
      evenCounts_of_eq_count h6 fun n => by simp only [List.count_cons, List.count_nil]; omega
    have hmem := evenCounts_mem hfront
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hc_eq : c = ℓ + k := by rcases hmem with h | h | h | h | h <;> omega
    have h4 : EvenCounts [ℓ + 2 * k, 2 * ℓ + k, 3 * ℓ + k, 2 * ℓ + 2 * k] := by
      refine evenCounts_of_eq_count h6 fun n => ?_
      have e1 : ℓ + 2 * c = 3 * ℓ + 2 * k := by omega
      have e2 : ℓ + c = 2 * ℓ + k := by omega
      have e3 : 4 * ℓ + 2 * k - c = 3 * ℓ + k := by omega
      have e4 : ℓ + k + c = 2 * ℓ + 2 * k := by omega
      have e5 : 4 * ℓ + 3 * k - c = 3 * ℓ + 2 * k := by omega
      rw [e1, e2, e3, e4, e5]
      simp only [List.count_cons, List.count_nil]
      omega
    rcases evenCounts_quad_cases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · omega
    · omega

/-- Case `(7, 6)`: `fe.support.card = 7`, `fo.support.card = 6`, `f(1) = 13`. -/
private theorem false_of_card_7_6 {f fe fo : ℤ[X]} {m ℓ : ℕ}
    (hirr : Irreducible f) (hmonic : f.Monic) (hnc : IsNoncyclotomic f)
    (hfe01 : IsZeroOnePoly fe) (hfo01 : IsZeroOnePoly fo)
    (hferec : IsReciprocalPoly fe) (hforec : IsReciprocalPoly fo)
    (hfedeg : fe.natDegree = m) (hfodeg : fo.natDegree = m - ℓ)
    (hℓ : Odd ℓ) (hℓ0 : 0 < ℓ) (h2ℓ : 2 * ℓ < m)
    (hfe_low : ∀ e, 0 < e → e < ℓ → fe.coeff e = 0) (_hfe_ℓ : fe.coeff ℓ = 1)
    (hdecomp : f = fe.comp (X ^ 2) + X ^ ℓ * fo.comp (X ^ 2))
    (hmod4 : (f.comp (X ^ 2)).map (Int.castRingHom (ZMod 4)) =
      (f * f.comp (-X)).map (Int.castRingHom (ZMod 4)))
    (hfe_c : fe.support.card = 7) (hfo_c : fo.support.card = 6) : False := by
  have hm0 : 0 < m := by omega
  have hml0 : 0 < m - ℓ := by omega
  have hfe_d := reciprocal_support_decomp hferec hfedeg hm0
  set Se := fe.support.filter (fun i => 0 < i ∧ 2 * i < m)
  have hfe_mid : Even m ∧ m / 2 ∈ fe.support := by
    have hcard := hfe_d.1; rw [hfe_c] at hcard
    by_contra h; rw [ite_eq_right h] at hcard; omega
  obtain ⟨d1, hd1⟩ := hfe_mid.1
  have hm_eq : m = 2 * d1 := by omega
  have hSe2 : Se.card = 2 := by
    have hcard := hfe_d.1; rw [hfe_c, ite_eq_left hfe_mid] at hcard; omega
  obtain ⟨x, a, hxa, hSe_eq⟩ := finset_card_two_ordered hSe2
  have hℓ_Se : ℓ ∈ Se := Finset.mem_filter.mpr ⟨mem_support_iff.mpr (by omega), hℓ0, h2ℓ⟩
  have hx_in : x ∈ Se := hSe_eq ▸ Finset.mem_insert_self x {a}
  obtain ⟨-, hx0, h2x⟩ := Finset.mem_filter.mp hx_in
  have ha_in : a ∈ Se := hSe_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
  obtain ⟨-, ha0, h2a⟩ := Finset.mem_filter.mp ha_in
  have hx_eq_ℓ : x = ℓ := by
    have hx_mem : x ∈ fe.support := (Finset.mem_filter.mp hx_in).1
    have hx_ge : ℓ ≤ x := by
      by_contra hlt; exact mem_support_iff.mp hx_mem (hfe_low x hx0 (by omega))
    have hℓ_in : ℓ = x ∨ ℓ = a := by simpa [hSe_eq] using hℓ_Se
    omega
  subst x
  have hfe_list : fe = polyOfList [0, ℓ, a, d1, 2 * d1 - a, 2 * d1 - ℓ, 2 * d1] := by
    apply polyOfList_eq_of_support hfe01 (by simp; omega)
    intro i; rw [hfe_d.2, hSe_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    have hdiv : m / 2 = d1 := by omega
    constructor
    · rintro (rfl | rfl | (rfl | rfl) | ⟨h1 | h1, h2⟩ | ⟨_, _, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hdiv)))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hfe_mid.1, hfe_mid.2, hdiv.symm⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (by omega), by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl (by omega), by omega⟩)))
      · exact Or.inr (Or.inl (by omega))
  have hfo_d := reciprocal_support_decomp hforec hfodeg hml0
  set So := fo.support.filter (fun i => 0 < i ∧ 2 * i < m - ℓ)
  have hfo_odd : ¬ Even (m - ℓ) := by
    obtain ⟨t, rfl⟩ := hℓ; rintro ⟨u, hu⟩; omega
  have hfo_mid : ¬ (Even (m - ℓ) ∧ (m - ℓ) / 2 ∈ fo.support) := fun h => hfo_odd h.1
  have hSo2 : So.card = 2 := by
    have hcard := hfo_d.1; rw [hfo_c, ite_eq_right hfo_mid] at hcard; omega
  obtain ⟨k, c, hkc, hSo_eq⟩ := finset_card_two_ordered hSo2
  have hk_in : k ∈ So := hSo_eq ▸ Finset.mem_insert_self k {c}
  obtain ⟨-, hk0, h2k⟩ := Finset.mem_filter.mp hk_in
  have hc_in : c ∈ So := hSo_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
  obtain ⟨-, hc0, h2c⟩ := Finset.mem_filter.mp hc_in
  have hfo_list : fo = polyOfList
      [0, k, c, 2 * d1 - ℓ - c, 2 * d1 - ℓ - k, 2 * d1 - ℓ] := by
    apply polyOfList_eq_of_support hfo01 (by simp; omega)
    intro i; rw [hfo_d.2, hSo_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | (rfl | rfl) | ⟨h1 | h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact absurd ⟨h1, h2⟩ hfo_mid
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (by omega), by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl (by omega), by omega⟩)))
      · exact Or.inr (Or.inl (by omega))
  have hev := evenCounts_of_mod4 hfe_list hfo_list hℓ hdecomp hmod4
  have hlt16 : EvenCounts [ℓ + 2 * k, ℓ + 2 * c, ℓ + k, ℓ + c, 2 * d1 - c, 2 * d1 - k,
      ℓ + k + c, 2 * d1 - c + k, a, d1, 2 * d1 - a, 2 * d1 - ℓ, ℓ + a, ℓ + d1,
      2 * d1 - a + ℓ, a + d1] := by
    refine evenCounts_of_eq_count
      (evenCounts_lt_filter (m := 2 * d1)
        (L₂ := [ℓ, ℓ + 2 * k, ℓ + 2 * c, ℓ + k, ℓ + c, 2 * d1 - c, 2 * d1 - k,
          ℓ + k + c, 2 * d1 - c + k, ℓ, a, d1, 2 * d1 - a, 2 * d1 - ℓ, ℓ + a, ℓ + d1,
          2 * d1 - a + ℓ, a + d1]) hev ?_ (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)) ?_
    · intro n hn
      simp only [pairSums, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
        List.nil_append, List.count_cons, List.count_nil, Nat.mul_zero, Nat.add_zero,
        Nat.zero_add]
      have hne : ∀ u : ℕ, 2 * d1 ≤ u → (u == n) = false := fun u hu => beq_false_of_ne (by omega)
      simp only [hne (ℓ + 2 * (2 * d1 - ℓ - c)) (by omega),
        hne (ℓ + 2 * (2 * d1 - ℓ - k)) (by omega), hne (ℓ + 2 * (2 * d1 - ℓ)) (by omega),
        hne (2 * d1) (by omega), hne (ℓ + (2 * d1 - ℓ)) (by omega), hne (ℓ + 2 * d1) (by omega),
        hne (a + (2 * d1 - a)) (by omega), hne (a + (2 * d1 - ℓ)) (by omega),
        hne (a + 2 * d1) (by omega), hne (d1 + (2 * d1 - a)) (by omega),
        hne (d1 + (2 * d1 - ℓ)) (by omega), hne (d1 + 2 * d1) (by omega),
        hne (2 * d1 - a + (2 * d1 - ℓ)) (by omega), hne (2 * d1 - a + 2 * d1) (by omega),
        hne (2 * d1 - ℓ + 2 * d1) (by omega),
        hne (ℓ + (k + (2 * d1 - ℓ - k))) (by omega), hne (ℓ + (k + (2 * d1 - ℓ))) (by omega),
        hne (ℓ + (c + (2 * d1 - ℓ - c))) (by omega), hne (ℓ + (c + (2 * d1 - ℓ - k))) (by omega),
        hne (ℓ + (c + (2 * d1 - ℓ))) (by omega),
        hne (ℓ + (2 * d1 - ℓ - c + (2 * d1 - ℓ - k))) (by omega),
        hne (ℓ + (2 * d1 - ℓ - c + (2 * d1 - ℓ))) (by omega),
        hne (ℓ + (2 * d1 - ℓ - k + (2 * d1 - ℓ))) (by omega)]
      simp only [show ℓ + (2 * d1 - ℓ - c) = 2 * d1 - c by omega,
        show ℓ + (2 * d1 - ℓ - k) = 2 * d1 - k by omega,
        show ℓ + (k + c) = ℓ + k + c by omega,
        show ℓ + (k + (2 * d1 - ℓ - c)) = 2 * d1 - c + k by omega,
        show ℓ + (2 * d1 - a) = 2 * d1 - a + ℓ by omega, Bool.false_eq_true, ite_false]
      omega
    · intro n; simp only [List.count_cons, List.count_nil]; omega
  have ha_eq : a = ℓ + k := by
    have hle1 : a ≤ ℓ + k := by
      by_contra hlt
      have hfront : EvenCounts ((ℓ + k) :: [ℓ + 2 * k, ℓ + 2 * c, ℓ + c, 2 * d1 - c, 2 * d1 - k,
          ℓ + k + c, 2 * d1 - c + k, a, d1, 2 * d1 - a, 2 * d1 - ℓ, ℓ + a, ℓ + d1,
          2 * d1 - a + ℓ, a + d1]) :=
        evenCounts_of_eq_count hlt16 fun n => by simp only [List.count_cons, List.count_nil]; omega
      have hmem := evenCounts_mem hfront
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    have hle2 : ℓ + k ≤ a := by
      by_contra hlt
      have hfront : EvenCounts (a :: [ℓ + 2 * k, ℓ + 2 * c, ℓ + k, ℓ + c, 2 * d1 - c, 2 * d1 - k,
          ℓ + k + c, 2 * d1 - c + k, d1, 2 * d1 - a, 2 * d1 - ℓ, ℓ + a, ℓ + d1,
          2 * d1 - a + ℓ, a + d1]) :=
        evenCounts_of_eq_count hlt16 fun n => by simp only [List.count_cons, List.count_nil]; omega
      have hmem := evenCounts_mem hfront
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    omega
  have hlt12 : EvenCounts [ℓ + 2 * k, ℓ + 2 * c, ℓ + c, 2 * d1 - c, ℓ + k + c,
      2 * d1 - c + k, d1, 2 * d1 - ℓ - k, 2 * d1 - ℓ, 2 * ℓ + k, ℓ + d1, ℓ + k + d1] := by
    refine evenCounts_of_eq_count hlt16 fun n => ?_
    have e1 : 2 * d1 - a + ℓ = 2 * d1 - k := by omega
    have e2 : 2 * d1 - a = 2 * d1 - ℓ - k := by omega
    have e3 : ℓ + a = 2 * ℓ + k := by omega
    have e4 : a + d1 = ℓ + k + d1 := by omega
    rw [e1, e2, e3, e4, ha_eq]
    simp only [List.count_cons, List.count_nil]
    omega
  rcases card_7_6_params hℓ hℓ0 hk0 hkc (by omega) (by omega) hlt12 with
    ⟨hkℓ, hc2ℓ, hd3ℓ⟩ | ⟨hℓ3k, hc3k, hd5k⟩ | ⟨t, ht0, hℓ3, hk2, hc3, hd6⟩
  · have hf_eq : f = 1 + X ^ ℓ + X ^ (2 * ℓ) + X ^ (3 * ℓ) + X ^ (4 * ℓ) + X ^ (5 * ℓ) +
        X ^ (6 * ℓ) + X ^ (7 * ℓ) + X ^ (8 * ℓ) + X ^ (9 * ℓ) + X ^ (10 * ℓ) +
        X ^ (11 * ℓ) + X ^ (12 * ℓ) := by
      have ha2 : a = 2 * ℓ := by omega
      rw [hdecomp, hfe_list, hfo_list, ha2, hkℓ, hc2ℓ, hd3ℓ, polyOfList_comp_sq, polyOfList_comp_sq,
        X_pow_mul_polyOfList, List.map_map]
      simp only [polyOfList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Function.comp_def, mul_zero, pow_zero, add_zero]
      have e1 : 2 * (3 * ℓ) - 2 * ℓ = 4 * ℓ := by omega
      have e2 : 2 * (3 * ℓ) - ℓ - 2 * ℓ = 3 * ℓ := by omega
      have e3 : 2 * (3 * ℓ) - ℓ - ℓ = 4 * ℓ := by omega
      have e4 : 2 * (3 * ℓ) - ℓ = 5 * ℓ := by omega
      have e5 : 2 * (3 * ℓ) = 6 * ℓ := by omega
      rw [e1, e2, e3, e4, e5]
      simp only [show 2 * (2 * ℓ) = 4 * ℓ by omega, show 2 * (4 * ℓ) = 8 * ℓ by omega,
        show 2 * (5 * ℓ) = 10 * ℓ by omega, show 2 * (6 * ℓ) = 12 * ℓ by omega,
        show ℓ + 2 * ℓ = 3 * ℓ by omega, show ℓ + 4 * ℓ = 5 * ℓ by omega,
        show ℓ + 6 * ℓ = 7 * ℓ by omega, show ℓ + 8 * ℓ = 9 * ℓ by omega,
        show ℓ + 10 * ℓ = 11 * ℓ by omega]
      ring
    refine false_of_geom_sum hℓ0 (by decide : 0 < 13) hirr hmonic hnc ?_
    rw [hf_eq]
    have hp : ∀ j : ℕ, (X : ℤ[X]) ^ (j * ℓ) = (X ^ ℓ) ^ j := fun j => by
      rw [← pow_mul, mul_comm]
    rw [hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9, hp 10, hp 11, hp 12, hp 13]
    ring
  · let P : ℤ[X] := 1 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11 + X ^ 12 +
      X ^ 14 + X ^ 15 + X ^ 17 + X ^ 20
    let A : ℤ[X] := 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 +
      X ^ 10 + X ^ 11 + X ^ 12
    let B : ℤ[X] := 1 - X + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8
    have hf_comp : f = P.comp (X ^ k) := by
      have ha4 : a = 4 * k := by omega
      rw [hdecomp, hfe_list, hfo_list, ha4, hℓ3k, hc3k, hd5k, polyOfList_comp_sq,
        polyOfList_comp_sq, X_pow_mul_polyOfList, List.map_map]
      simp only [polyOfList, P, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Function.comp_def, add_comp, one_comp, pow_comp, X_comp, ← pow_mul, mul_zero, pow_zero,
        add_zero]
      have e1 : 2 * (5 * k) - 4 * k = 6 * k := by omega
      have e2 : 2 * (5 * k) - 3 * k - 3 * k = 4 * k := by omega
      have e3 : 2 * (5 * k) - 3 * k - k = 6 * k := by omega
      have e4 : 2 * (5 * k) - 3 * k = 7 * k := by omega
      have e5 : 2 * (5 * k) = 10 * k := by omega
      rw [e1, e2, e3, e4, e5]
      simp only [show 2 * (3 * k) = 6 * k by omega, show 2 * (4 * k) = 8 * k by omega,
        show 2 * (6 * k) = 12 * k by omega, show 2 * (7 * k) = 14 * k by omega,
        show 2 * (10 * k) = 20 * k by omega, show 3 * k + 2 * k = 5 * k by omega,
        show 3 * k + 6 * k = 9 * k by omega, show 3 * k + 8 * k = 11 * k by omega,
        show 3 * k + 12 * k = 15 * k by omega, show 3 * k + 14 * k = 17 * k by omega,
        show k * 3 = 3 * k by omega, show k * 5 = 5 * k by omega, show k * 6 = 6 * k by omega,
        show k * 8 = 8 * k by omega, show k * 9 = 9 * k by omega, show k * 10 = 10 * k by omega,
        show k * 11 = 11 * k by omega, show k * 12 = 12 * k by omega, show k * 14 = 14 * k by omega,
        show k * 15 = 15 * k by omega, show k * 17 = 17 * k by omega, show k * 20 = 20 * k by omega]
      ring
    refine not_irreducible_of_comp_factor hk0 hf_comp (A := A) (B := B) (by dsimp [P, A, B]; ring)
      ?_ ?_ hirr
    · exact Nat.pos_of_ne_zero fun h => by
        have := congrArg (fun p : ℤ[X] => p.coeff 12) (eq_C_of_natDegree_eq_zero h)
        simp [A, coeff_X, coeff_one] at this
    · exact Nat.pos_of_ne_zero fun h => by
        have := congrArg (fun p : ℤ[X] => p.coeff 8) (eq_C_of_natDegree_eq_zero h)
        simp [B, coeff_X, coeff_one] at this
  · let P : ℤ[X] := 1 + X ^ 3 + X ^ 6 + X ^ 7 + X ^ 9 + X ^ 10 + X ^ 12 + X ^ 14 + X ^ 15 +
      X ^ 17 + X ^ 18 + X ^ 21 + X ^ 24
    let A : ℤ[X] := 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 +
      X ^ 10 + X ^ 11 + X ^ 12
    let B : ℤ[X] := 1 - X + X ^ 3 - X ^ 4 + X ^ 6 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12
    have hf_comp : f = P.comp (X ^ t) := by
      have ha5 : a = 5 * t := by omega
      rw [hdecomp, hfe_list, hfo_list, ha5, hℓ3, hk2, hc3, hd6, polyOfList_comp_sq,
        polyOfList_comp_sq, X_pow_mul_polyOfList, List.map_map]
      simp only [polyOfList, P, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Function.comp_def, add_comp, one_comp, pow_comp, X_comp, ← pow_mul, mul_zero, pow_zero,
        add_zero]
      have e1 : 2 * (6 * t) - 5 * t = 7 * t := by omega
      have e2 : 2 * (6 * t) - 3 * t - 3 * t = 6 * t := by omega
      have e3 : 2 * (6 * t) - 3 * t - 2 * t = 7 * t := by omega
      have e4 : 2 * (6 * t) - 3 * t = 9 * t := by omega
      have e5 : 2 * (6 * t) = 12 * t := by omega
      rw [e1, e2, e3, e4, e5]
      simp only [show 2 * (2 * t) = 4 * t by omega, show 2 * (3 * t) = 6 * t by omega,
        show 2 * (5 * t) = 10 * t by omega,
        show 2 * (7 * t) = 14 * t by omega, show 2 * (9 * t) = 18 * t by omega,
        show 2 * (12 * t) = 24 * t by omega, show 3 * t + 4 * t = 7 * t by omega,
        show 3 * t + 6 * t = 9 * t by omega, show 3 * t + 12 * t = 15 * t by omega,
        show 3 * t + 14 * t = 17 * t by omega, show 3 * t + 18 * t = 21 * t by omega,
        show t * 3 = 3 * t by omega, show t * 6 = 6 * t by omega, show t * 7 = 7 * t by omega,
        show t * 9 = 9 * t by omega, show t * 10 = 10 * t by omega, show t * 12 = 12 * t by omega,
        show t * 14 = 14 * t by omega, show t * 15 = 15 * t by omega, show t * 17 = 17 * t by omega,
        show t * 18 = 18 * t by omega, show t * 21 = 21 * t by omega, show t * 24 = 24 * t by omega]
      ring
    refine not_irreducible_of_comp_factor ht0 hf_comp (A := A) (B := B) (by dsimp [P, A, B]; ring)
      ?_ ?_ hirr
    · exact Nat.pos_of_ne_zero fun h => by
        have := congrArg (fun p : ℤ[X] => p.coeff 12) (eq_C_of_natDegree_eq_zero h)
        simp [A, coeff_X, coeff_one] at this
    · exact Nat.pos_of_ne_zero fun h => by
        have := congrArg (fun p : ℤ[X] => p.coeff 12) (eq_C_of_natDegree_eq_zero h)
        simp [B, coeff_X, coeff_one] at this

/-! ### Theorem 1.1 -/

/-- **Irreducibility under repeated squaring of the variable.** Let $f \in \mathbb{Z}[x]$ be
an irreducible, reciprocal, non-cyclotomic $0,1$-polynomial with fewer than $15$ nonzero
coefficients. Then $f(x^{2^n})$ is irreducible in $\mathbb{Z}[x]$ for every natural
number $n$.

Source: Pradipto Banerjee and Amit Kundu, "On an
Irreducibility Question Concerning Palindromic
Non-cyclotomic 0,1-Polynomials", Theorem 1.1. -/
theorem irreducible_comp_pow_two_pow_of_card_lt (f : ℤ[X])
    (h01 : IsZeroOnePoly f) (hirr : Irreducible f)
    (hrec : IsReciprocalPoly f) (hnc : IsNoncyclotomic f)
    (hcard : f.support.card < 15) (n : ℕ) :
    Irreducible (f.comp (X ^ (2 ^ n))) := by
  -- Step 1: Reduce from `f(X ^ (2 ^ n))` to `f(X ^ 2)` via Capelli (Thm 1.2) and Thm 1.4.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hirr
  have hmonic : f.Monic :=
    (h01 f.natDegree).resolve_left (leadingCoeff_ne_zero.mpr hirr.ne_zero)
  have hf0 : f.coeff 0 = 1 := by
    rw [← (isReciprocalPoly_iff f).mp hrec, coeff_zero_reverse]
    exact hmonic.leadingCoeff
  have hdeg_pos : 0 < f.natDegree := hmonic.natDegree_pos_of_not_isUnit hirr.not_isUnit
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
  by_contra hred_n
  have hred2 : ¬ Irreducible (f.comp (X ^ 2)) := by
    rw [not_irreducible_comp_pow_iff f (2 ^ n) hirr h2n] at hred_n
    rcases hred_n with ⟨p, hp, hpdvd, hredp⟩ | ⟨_, hred4⟩
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpdvd)
      rwa [hp2] at hredp
    · exact (not_irreducible_comp_four_iff f h01 hirr hf0 hdeg_pos).mp hred4
  -- Step 2: `f` has even degree `2 * m` (`m > 0`) and `f(-1) ≠ 0`.
  have heven_deg : Even f.natDegree :=
    even_natDegree_of_reciprocal_noncyclotomic hirr hmonic hrec hnc
  obtain ⟨m, hm_def⟩ := heven_deg
  have hdeg : f.natDegree = 2 * m := by omega
  have hm0 : 0 < m := by omega
  have hf_neg1_ne : f.eval (-1) ≠ 0 := eval_neg_one_ne_zero_of_noncyclotomic hirr hmonic hnc
  -- Step 3: Factor `f(X^2) = g * g(-X)` with `g` reciprocal, and apply Lemma 1 to `g`.
  obtain ⟨g, hgirr, hfg⟩ := exists_irreducible_comp_neg_X_factor hirr hf0 hdeg_pos hred2
  obtain ⟨hgrec, hgdeg⟩ := isReciprocal_factor_of_comp_sq h01 hrec hdeg hm0 hmonic hgirr hfg
  have hgprim : g.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro a ha
    obtain ⟨q, hq⟩ := ha
    have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at hq; exact hgirr.ne_zero hq
    have hqdeg : q.natDegree = g.natDegree := by rw [hq, natDegree_C_mul ha0]
    exact isUnit_C.mp ((hgirr.isUnit_or_isUnit hq).resolve_right
      (not_isUnit_of_natDegree_pos q (by omega)))
  have hgrat : Irreducible (g.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hgprim).mp hgirr
  have hgnsq : ¬ ∃ h : ℤ[X], g = h.comp (X ^ 2) := by
    rintro ⟨h, rfl⟩
    have hgneg : (h.comp (X ^ 2)).comp (-X) = h.comp (X ^ 2) := by
      rw [comp_assoc, pow_comp, X_comp, neg_sq]
    rw [hgneg] at hfg
    have hfsq : f = h * h := by
      apply expand_injective (R := ℤ) two_pos
      rw [map_mul, expand_eq_comp_X_pow, expand_eq_comp_X_pow, hfg]
    rcases hirr.isUnit_or_isUnit hfsq with hu | hu <;>
      exact hgirr.not_isUnit (by rw [← expand_eq_comp_X_pow]; exact hu.map (expand ℤ 2))
  obtain ⟨ge, ⟨go, ⟨ℓ', ⟨hgerec, hgorec, hℓ', _, hgedeg, hgodeg, hgdecomp, hgconst⟩, -⟩, -⟩, -⟩ :=
    existsUnique_evenOdd_reciprocal g m hgrat hgrec hgdeg hgnsq
  have hgneg : g.comp (-X) = ge.comp (X ^ 2) - X ^ ℓ' * go.comp (X ^ 2) := by
    rw [hgdecomp, add_comp, mul_comp, comp_assoc, comp_assoc, pow_comp, X_comp, neg_sq,
      pow_comp, X_comp, hℓ'.neg_pow]
    ring
  have hf_gego : f = ge ^ 2 - X ^ ℓ' * go ^ 2 := by
    apply expand_injective (R := ℤ) two_pos
    rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, hfg, hgneg, hgdecomp]
    simp only [sub_comp, pow_comp, mul_comp, X_comp]
    ring
  have hf1_sq : f.eval 1 = ge.eval 1 ^ 2 - go.eval 1 ^ 2 := by
    have := congrArg (eval 1) hf_gego; simpa using this
  -- Pick `g₁, g₂` with `Odd g₁.natDegree`.
  have hpar_g : ∃ g₁ g₂ : ℤ[X], ((g₁ = ge ∧ g₂ = go) ∨ (g₁ = go ∧ g₂ = ge)) ∧
      Odd g₁.natDegree ∧ IsReciprocalPoly g₁ ∧ IsReciprocalPoly g₂ := by
    have hℓ'm : ℓ' ≤ m := by
      have hc : g.coeff ℓ' = go.coeff 0 := by
        rw [hgdecomp, coeff_add, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          ← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow, coeff_expand two_pos,
          coeff_expand two_pos, ite_eq_right (by obtain ⟨t, rfl⟩ := hℓ'; omega),
          ite_eq_left (dvd_zero 2), Nat.zero_div, zero_add]
      have hgo0 : go.coeff 0 ≠ 0 := by
        rw [coeff_zero_eq_eval_zero]
        exact right_ne_zero_of_mul hgconst
      have hℓ'2m : ℓ' ≤ 2 * m := (le_natDegree_of_ne_zero (hc ▸ hgo0)).trans_eq hgdeg
      have hsymm : g.coeff (2 * m - ℓ') = g.coeff ℓ' := by
        rw [← revAt_le hℓ'2m, ← hgdeg, ← coeff_reverse, (isReciprocalPoly_iff g).mp hgrec]
      have hge_ℓ' : ℓ' ≤ 2 * m - ℓ' := by
        by_contra hlt
        have hodd_m : Odd (2 * m - ℓ') := by obtain ⟨t, rfl⟩ := hℓ'; exact ⟨m - t - 1, by omega⟩
        have hzero : g.coeff (2 * m - ℓ') = 0 := by
          rw [hgdecomp, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega : ¬ ℓ' ≤ 2 * m - ℓ'),
            ← expand_eq_comp_X_pow, coeff_expand two_pos,
            ite_eq_right (by obtain ⟨t, ht⟩ := hodd_m; omega), add_zero]
        exact hgo0 (hc ▸ hsymm ▸ hzero)
      omega
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | hmodd
    · refine ⟨go, ge, Or.inr ⟨rfl, rfl⟩, ?_, hgorec, hgerec⟩
      rw [hgodeg]; obtain ⟨u, hu⟩ := hℓ'; exact ⟨t - u - 1, by omega⟩
    · exact ⟨ge, go, Or.inl ⟨rfl, rfl⟩, hgedeg ▸ hmodd, hgerec, hgorec⟩
  obtain ⟨g₁, g₂, h12, hodd1, hrec1, hrec2⟩ := hpar_g
  have hf_neg1_sq : f.eval (-1) = g₂.eval (-1) ^ 2 := by
    have h1 := congrArg (eval (-1)) hf_gego
    simp only [eval_sub, eval_pow, eval_mul, eval_X, hℓ'.neg_one_pow] at h1
    have hg1_neg : g₁.eval (-1) = 0 := eval_neg_one_eq_zero_of_reciprocal_odd hrec1 hodd1
    rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hg1_neg] at h1; linarith
    · rw [hg1_neg] at h1; linarith
  have hf_neg1_pos : 0 < f.eval (-1) := by
    rw [hf_neg1_sq] at hf_neg1_ne ⊢
    exact lt_of_le_of_ne (sq_nonneg _) hf_neg1_ne.symm
  -- Step 4: Apply Lemma 2 and Lemma 3 to `f`.
  obtain ⟨fe, ⟨fo, ⟨ℓ, ⟨hfe01, hfo01, hferec, hforec, hℓ, hℓ0, hfedeg, hfodeg, hdecomp, _⟩, -⟩,
    -⟩, -⟩ := existsUnique_evenOdd_zeroOne f m h01 hirr hrec hdeg hred2
  obtain ⟨hlow, hfℓ_ne, h2ℓ⟩ := l_eq_min_support_and_lt f fe fo m ℓ h01 hirr hrec hnc hdeg
    hdecomp hfedeg hfodeg hℓ hℓ0 hred2
  have hfℓ : f.coeff ℓ = 1 := (h01 ℓ).resolve_left hfℓ_ne
  have hmod4 := map_comp_sq_eq_mul f h01 hirr hf0 hred2
  obtain ⟨hfe_low, hfe_ℓ⟩ := fe_low_and_ell h01 hf0 hℓ hℓ0 hlow hfℓ hdecomp hmod4
  have hf1_eq : f.eval 1 = (f.support.card : ℤ) := eval_one_eq_card_support_of_zeroOne h01
  have hfe1_eq : fe.eval 1 = (fe.support.card : ℤ) := eval_one_eq_card_support_of_zeroOne hfe01
  have hfo1_eq : fo.eval 1 = (fo.support.card : ℤ) := eval_one_eq_card_support_of_zeroOne hfo01
  have hf1_sum : f.eval 1 = fe.eval 1 + fo.eval 1 := by
    have := congrArg (eval 1) hdecomp; simpa [eval_comp] using this
  have hfm1_sub : f.eval (-1) = fe.eval 1 - fo.eval 1 := by
    have := congrArg (eval (-1)) hdecomp
    simp only [eval_add, eval_comp, eval_pow, eval_X, eval_mul, neg_sq, one_pow, hℓ.neg_one_pow,
      neg_one_mul] at this
    linarith
  -- `fe.support.card ≥ 4` (from `{0, ℓ, m - ℓ, m}`) and `fo.support.card ≥ 2`.
  have hfe_ge4 : 4 ≤ fe.support.card := by
    have hfe_d := reciprocal_support_decomp hferec hfedeg hm0
    have hℓ_mem : ℓ ∈ fe.support.filter (fun i => 0 < i ∧ 2 * i < m) :=
      Finset.mem_filter.mpr ⟨mem_support_iff.mpr (by omega), hℓ0, h2ℓ⟩
    have hS1 : 1 ≤ (fe.support.filter (fun i => 0 < i ∧ 2 * i < m)).card :=
      Finset.card_pos.mpr ⟨ℓ, hℓ_mem⟩
    have := hfe_d.1; omega
  have hfo_ge2 : 2 ≤ fo.support.card := by
    have hfo_d := reciprocal_support_decomp hforec hfodeg (by omega)
    have := hfo_d.1; omega
  -- `f.eval (-1) ≡ f.coeff m [ZMOD 4]` from `hmod4` at coefficient `2 * m`.
  have hfm1_mod4 : f.eval (-1) ≡ f.coeff m [ZMOD 4] := by
    have hc := congrArg (fun p : (ZMod 4)[X] => p.coeff (2 * m)) hmod4
    rw [coeff_map, coeff_map, ← expand_eq_comp_X_pow, coeff_expand_mul' two_pos, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => f.coeff i * (f.comp (-X)).coeff j)] at hc
    have hsum : ∑ i ∈ Finset.range (2 * m + 1), f.coeff i * (f.comp (-X)).coeff (2 * m - i) =
        f.eval (-1) := by
      rw [eval_eq_sum_range, hdeg]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsymm : f.coeff (2 * m - i) = f.coeff i := by
        rw [← revAt_le hi', ← hdeg, ← coeff_reverse, (isReciprocalPoly_iff f).mp hrec]
      rw [show (-X : ℤ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, hsymm]
      have hpow : (-1 : ℤ) ^ (2 * m - i) = (-1) ^ i := by
        rcases Nat.even_or_odd i with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · rw [(show Even (2 * m - (t + t)) from ⟨m - t, by omega⟩).neg_one_pow,
            (show Even (t + t) from ⟨t, rfl⟩).neg_one_pow]
        · rw [(show Odd (2 * m - (2 * t + 1)) from ⟨m - t - 1, by omega⟩).neg_one_pow,
            (show Odd (2 * t + 1) from ⟨t, rfl⟩).neg_one_pow]
      rw [hpow]
      rcases h01 i with h | h <;> simp [h]
    rw [hsum] at hc
    exact (ZMod.intCast_eq_intCast_iff _ _ 4).mp hc.symm
  -- Parity of `f.eval 1` matches `f.coeff m`.
  have hf1_par : f.eval 1 ≡ f.coeff m [ZMOD 2] := by
    have hsymm (i : ℕ) (hi : i ≤ 2 * m) : f.coeff (2 * m - i) = f.coeff i := by
      rw [← revAt_le hi, ← hdeg, ← coeff_reverse, (isReciprocalPoly_iff f).mp hrec]
    have h1 : f.eval 1 = 2 * (∑ i ∈ Finset.range m, f.coeff i) + f.coeff m := by
      rw [eval_eq_sum_range, hdeg]
      simpa only [one_pow, mul_one] using sum_range_symm_split (fun i => f.coeff i) m hsymm
    rw [Int.modEq_iff_dvd]
    exact ⟨-(∑ i ∈ Finset.range m, f.coeff i), by omega⟩
  -- `g₁.eval 1` is even because `g₁` is reciprocal of odd degree.
  have hg1_even : Even (g₁.eval 1) := by
    obtain ⟨k, hk⟩ := hodd1
    have hsymm (i : ℕ) (hi : i ≤ 2 * k + 1) : g₁.coeff (2 * k + 1 - i) = g₁.coeff i := by
      rw [← revAt_le hi, ← hk, ← coeff_reverse, (isReciprocalPoly_iff g₁).mp hrec1]
    have hsplit : g₁.eval 1 = 2 * ∑ i ∈ Finset.range (k + 1), g₁.coeff i := by
      rw [eval_eq_sum_range, hk]
      simp only [one_pow, mul_one]
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ 2 * k + 1 + 1)]
      have h2 : ∑ i ∈ Finset.Ico (k + 1) (2 * k + 1 + 1), g₁.coeff i =
          ∑ i ∈ Finset.range (k + 1), g₁.coeff i := by
        refine Finset.sum_nbij (fun i => 2 * k + 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
        · intro i hi j hj hij
          simp only [Finset.mem_coe, Finset.mem_Ico] at hi hj; dsimp only at hij; omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_range] at hj
          refine ⟨2 * k + 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi; exact (hsymm i (by omega)).symm
      rw [h2]; ring
    exact ⟨_, by linarith⟩
  -- Case split on `Even (f.eval 1)` vs `Odd (f.eval 1)`.
  have hcases :
      (fe.support.card = 4 ∧ fo.support.card = 3) ∨
      (fe.support.card = 5 ∧ fo.support.card = 4) ∨
      (fe.support.card = 6 ∧ fo.support.card = 5) ∨
      (fe.support.card = 8 ∧ fo.support.card = 4 ∧ Odd m) ∨
      (fe.support.card = 7 ∧ fo.support.card = 6) ∨
      (4 < fe.support.card ∧ fo.support.card = 2) := by
    set s := g₂.eval (-1) with hs_def
    have hfm1_s : f.eval (-1) = s ^ 2 := hf_neg1_sq
    have hs_pos : 0 < s ^ 2 := hfm1_s ▸ hf_neg1_pos
    have hfm1_lt : f.eval (-1) < 13 := by omega
    have hs_vals : s ^ 2 = 1 ∨ s ^ 2 = 4 ∨ s ^ 2 = 9 := by
      have habs : s.natAbs ≤ 3 := by
        by_contra hgt
        have h4 : (4 : ℤ) ≤ (s.natAbs : ℤ) := by omega
        have h16 : (16 : ℤ) ≤ s ^ 2 := by
          have hmul : (4 : ℤ) * 4 ≤ (s.natAbs : ℤ) * (s.natAbs : ℤ) :=
            mul_le_mul h4 h4 (by decide) (by omega)
          have hsq : (s.natAbs : ℤ) * (s.natAbs : ℤ) = s ^ 2 := by
            rw [← sq, Int.natAbs_sq]
          omega
        omega
      have hne0 : s.natAbs ≠ 0 := by
        intro h0; have : s = 0 := Int.natAbs_eq_zero.mp h0; rw [this] at hs_pos; norm_num at hs_pos
      have hsq : s ^ 2 = (s.natAbs : ℤ) ^ 2 := (Int.natAbs_sq s).symm
      rw [hsq]
      interval_cases s.natAbs <;> first | contradiction | simp
    rcases Int.even_or_odd (f.eval 1) with hf1_ev | hf1_odd
    · -- `f.eval 1` is even: by Lemma 4, `f.eval 1 = 12`, `f.eval (-1) = 4`, `Odd m`.
      have hfm0 : f.coeff m = 0 := by
        rcases h01 m with h | h
        · exact h
        · exfalso
          rw [h] at hf1_par
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hf1_par
          obtain ⟨r, hr⟩ := hf1_ev
          omega
      have hfm1_4 : (4 : ℤ) ∣ f.eval (-1) := by
        rw [hfm0] at hfm1_mod4; exact Int.modEq_zero_iff_dvd.mp hfm1_mod4
      have hfm1_eq4 : f.eval (-1) = 4 := by
        rw [hfm1_s] at hfm1_4 ⊢
        rcases hs_vals with h | h | h <;> rw [h] at hfm1_4 ⊢ <;> omega
      -- Both `g₁.eval 1` and `g₂.eval 1` are even; Lemma 4 rules out `4 ∣ g₂.eval 1`.
      have hg2_even : Even (g₂.eval 1) := by
        obtain ⟨a, ha⟩ := hg1_even
        obtain ⟨b, hb⟩ := hf1_ev
        rcases Int.even_or_odd (g₂.eval 1) with hev | ⟨c, hc⟩
        · exact hev
        · exfalso
          have hpar1 : (a + a) ^ 2 - (2 * c + 1) ^ 2 = 2 * (2 * a ^ 2 - 2 * c ^ 2 - 2 * c) - 1 := by
            ring
          have hpar2 : (2 * c + 1) ^ 2 - (a + a) ^ 2 = 2 * (2 * c ^ 2 + 2 * c - 2 * a ^ 2) + 1 := by
            ring
          rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [ha, hc] at hf1_sq; omega
          · rw [ha, hc] at hf1_sq; omega
      have hg2_ndvd4 : ¬ g₂.eval 1 ≡ 0 [ZMOD 4] := by
        intro h4
        have h16 := eval_neg_one_modEq_zero_sixteen f g ge go g₁ g₂ ℓ' hfg hgdecomp hℓ'
          hgerec hgorec h12 hodd1 h4
        rw [hfm1_eq4] at h16
        exact absurd h16 (by decide)
      obtain ⟨b, hb⟩ := hg2_even
      have hb_odd : Odd b := by
        rcases Int.even_or_odd b with ⟨c, hc⟩ | hodd
        · exfalso; apply hg2_ndvd4
          rw [hb, hc, Int.modEq_zero_iff_dvd]; exact ⟨c, by ring⟩
        · exact hodd
      obtain ⟨a, ha⟩ := hg1_even
      have ha_even : Even a := by
        rcases Int.even_or_odd a with hev | ⟨c, hc⟩
        · exact hev
        · exfalso
          obtain ⟨d, hd⟩ := hb_odd
          have h16 : (16 : ℤ) ∣ f.eval 1 := by
            rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hf1_sq, ha, hb, hc, hd]
              exact ⟨c ^ 2 + c - d ^ 2 - d, by ring⟩
            · rw [hf1_sq, ha, hb, hc, hd]
              exact ⟨d ^ 2 + d - c ^ 2 - c, by ring⟩
          obtain ⟨q, hq⟩ := h16
          omega
      obtain ⟨c, hc⟩ := ha_even
      obtain ⟨d, hd⟩ := hb_odd
      have hf1_eq12 : f.eval 1 = 12 := by
        rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hmod16 : (f.eval 1) % 16 = 12 := by
            rw [hf1_sq, ha, hb, hc, hd]
            have : (c + c + (c + c)) ^ 2 - (2 * d + 1 + (2 * d + 1)) ^ 2 =
                16 * (c ^ 2 - d ^ 2 - d - 1) + 12 := by ring
            omega
          omega
        · have hmod16 : (f.eval 1) % 16 = 4 := by
            rw [hf1_sq, ha, hb, hc, hd]
            have : (2 * d + 1 + (2 * d + 1)) ^ 2 - (c + c + (c + c)) ^ 2 =
                16 * (d ^ 2 + d - c ^ 2) + 4 := by ring
            omega
          omega
      -- Also `g₁ = ge`, so `Odd m` (since `g₁ = go` would make `f(1) ≡ 4 (mod 16)`!).
      have hm_odd : Odd m := by
        rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rwa [← hgedeg]
        · exfalso
          rw [hf1_sq, ha, hb, hc, hd] at hf1_eq12
          have : (2 * d + 1 + (2 * d + 1)) ^ 2 - (c + c + (c + c)) ^ 2 =
              16 * (d ^ 2 + d - c ^ 2) + 4 := by ring
          omega
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hm_odd⟩)))
    · -- `f.eval 1` is odd: `f.coeff m = 1`, `f.eval (-1) ∈ {1, 9}`, leaving 5 cases.
      have hfm1 : f.coeff m = 1 := by
        rcases h01 m with h | h
        · exfalso
          rw [h] at hf1_par
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hf1_par
          obtain ⟨r, hr⟩ := hf1_odd
          omega
        · exact h
      have hfm1_mod4' : f.eval (-1) ≡ 1 [ZMOD 4] := hfm1 ▸ hfm1_mod4
      have hfm1_19 : f.eval (-1) = 1 ∨ f.eval (-1) = 9 := by
        rw [hfm1_s] at hfm1_mod4' ⊢
        rcases hs_vals with h | h | h
        · exact Or.inl h
        · exfalso; rw [h] at hfm1_mod4'; exact absurd hfm1_mod4' (by decide)
        · exact Or.inr h
      rcases hfm1_19 with h1 | h9
      · -- `f.eval (-1) = 1`: `fe.card = fo.card + 1`, `fe.card + fo.card < 15`, `fe.card ≥ 4`.
        have hsum_lt : fe.support.card + fo.support.card < 15 := by omega
        have hdiff1 : fe.support.card = fo.support.card + 1 := by omega
        have hfo_range : fo.support.card = 3 ∨ fo.support.card = 4 ∨
            fo.support.card = 5 ∨ fo.support.card = 6 := by omega
        rcases hfo_range with h | h | h | h
        · exact Or.inl ⟨by omega, h⟩
        · exact Or.inr (Or.inl ⟨by omega, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, h⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h⟩))))
      · -- `f.eval (-1) = 9`: `fe.card = fo.card + 9`, `fe.card + fo.card < 15`, `fo.card ≥ 2`.
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, hmo⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact false_of_card_4_3 hirr hmonic hnc hfe01 hfo01 hferec hforec hfedeg hfodeg hℓ hℓ0 h2ℓ
      hfe_ℓ hdecomp hmod4 h1 h2
  · exact false_of_card_5_4 hirr hfe01 hfo01 hferec hforec hfedeg hfodeg hℓ hℓ0 h2ℓ
      hfe_ℓ hdecomp hmod4 h1 h2
  · exact false_of_card_6_5 hirr hmonic hnc hfe01 hfo01 hferec hforec hfedeg hfodeg hℓ hℓ0 h2ℓ
      hfe_low hfe_ℓ hdecomp hmod4 h1 h2
  · exact false_of_card_8_4 hirr hfe01 hfo01 hferec hforec hfedeg hfodeg hℓ hℓ0 h2ℓ
      hfe_low hfe_ℓ hdecomp hmod4 hmo h1 h2
  · exact false_of_card_7_6 hirr hmonic hnc hfe01 hfo01 hferec hforec hfedeg hfodeg hℓ hℓ0 h2ℓ
      hfe_low hfe_ℓ hdecomp hmod4 h1 h2
  · exact false_of_fo_card_two hfe01 hfo01 hferec hforec hfedeg hfodeg hℓ hℓ0 h2ℓ
      hfe_low hfe_ℓ hdecomp hmod4 h1 h2

end MathlibExt.Algebra.PalindromicZeroOneWanted
