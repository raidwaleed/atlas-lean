/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import MathlibExt.Algebra.PalindromicZeroOneComplete

/-! # Tests for palindromic non-cyclotomic `0,1`-polynomials -/

set_option autoImplicit false

namespace MathlibExtTest.PalindromicZeroOneComplete

open Polynomial MathlibExt.Algebra.PalindromicZeroOneWanted

/-! ### Positive tests for `eval_neg_one_modEq_zero_sixteen` (Lemma 4) -/

-- Nonzero example: `ge = X + 1` (odd degree 1), `go = 2 * X^2 + 2` (`go(1) = 4 ≡ 0 [ZMOD 4]`),
-- `ℓ = 1`, `g = ge(X^2) + X * go(X^2)`, `f = ge^2 - X * go^2`, where `f(-1) = 16 ≠ 0`.
example :
    let ge : ℤ[X] := X + 1
    let go : ℤ[X] := 2 * X ^ 2 + 2
    let f : ℤ[X] := ge ^ 2 - X * go ^ 2
    f.eval (-1) ≠ 0 ∧ f.eval (-1) ≡ 0 [ZMOD 16] := by
  intro ge go f
  let g : ℤ[X] := ge.comp (X ^ 2) + X ^ 1 * go.comp (X ^ 2)
  have hge_rec : IsReciprocalPoly ge := by
    rw [isReciprocalPoly_iff]
    have hdeg : ge.natDegree = 1 := by dsimp [ge]; compute_degree!
    ext i
    rw [coeff_reverse, hdeg]
    rcases i with _ | _ | i
    · rw [revAt_le (by omega)]; simp [ge, coeff_X, coeff_one]
    · rw [revAt_le (by omega)]; simp [ge, coeff_X, coeff_one]
    · rw [revAt_eq_self_of_lt (by omega)]
  have hgo_rec : IsReciprocalPoly go := by
    rw [isReciprocalPoly_iff]
    have hdeg : go.natDegree = 2 := by dsimp [go]; compute_degree!
    ext i
    rw [coeff_reverse, hdeg]
    rcases i with _ | _ | _ | i
    · rw [revAt_le (by omega)]; simp [go, coeff_X_pow]
    · rw [revAt_le (by omega)]
    · rw [revAt_le (by omega)]; simp [go, coeff_X_pow]
    · rw [revAt_eq_self_of_lt (by omega)]
  have hfg : f.comp (X ^ 2) = g * g.comp (-X) := by
    simp only [f, g, ge, go, sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp,
      ofNat_comp, natCast_comp, neg_sq]
    ring
  have hodd : Odd ge.natDegree := by
    have hdeg : ge.natDegree = 1 := by dsimp [ge]; compute_degree!
    rw [hdeg]; exact odd_one
  have h4 : go.eval 1 ≡ 0 [ZMOD 4] := by
    have : go.eval 1 = 4 := by simp [go]
    rw [this]; decide
  have hne : f.eval (-1) ≠ 0 := by
    have : f.eval (-1) = 16 := by simp [f, ge, go]
    rw [this]; decide
  exact ⟨hne, eval_neg_one_modEq_zero_sixteen f g ge go ge go 1 hfg rfl odd_one
    hge_rec hgo_rec (Or.inl ⟨rfl, rfl⟩) hodd h4⟩

/-! ### Positive and negative boundary tests for `existsUnique_reciprocal_split` (Lemma 5) -/

-- Nonzero positive test: `h = X^4 + X^3 + X + 1` is reciprocal, `0,1`, degree 4, `h(1) = 4` even.
-- Its unique split is `(u, M, a) = (X + 1, 3, 0)` with `a = 0`.
example :
    let h : ℤ[X] := X ^ 4 + X ^ 3 + X + 1
    ∃! t : ℤ[X] × ℕ × ℤ,
      (2 * t.1.natDegree < h.natDegree ∧ h.natDegree < 2 * t.2.1 ∧
        h = X ^ t.2.1 * t.1.reverse + C t.2.2 * X ^ (h.natDegree / 2) + t.1) ∧
      t = (X + 1, 3, 0) := by
  intro h
  have hdeg : h.natDegree = 4 := by dsimp [h]; compute_degree!
  have hrec : IsReciprocalPoly h := by
    rw [isReciprocalPoly_iff]
    ext i
    rw [coeff_reverse, hdeg]
    rcases i with _ | _ | _ | _ | _ | i
    · rw [revAt_le (by omega)]; simp [h, coeff_X_pow, coeff_X, coeff_one]
    · rw [revAt_le (by omega)]; simp [h, coeff_X_pow, coeff_X, coeff_one]
    · rw [revAt_le (by omega)]
    · rw [revAt_le (by omega)]; simp [h, coeff_X_pow, coeff_X, coeff_one]
    · rw [revAt_le (by omega)]; simp [h, coeff_X_pow, coeff_X, coeff_one]
    · rw [revAt_eq_self_of_lt (by omega)]
  have h01 : IsZeroOnePoly h := by
    intro i
    rcases i with _ | _ | _ | _ | _ | i <;>
      simp [h, coeff_X_pow, coeff_X, coeff_one]
  have hsplit := existsUnique_reciprocal_split h hrec (by omega)
  have hu_rev : (X + 1 : ℤ[X]).reverse = X + 1 := by
    have hd : (X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
    ext i
    rw [coeff_reverse, hd]
    rcases i with _ | _ | i
    · rw [revAt_le (by omega)]; simp [coeff_X, coeff_one]
    · rw [revAt_le (by omega)]; simp [coeff_X, coeff_one]
    · rw [revAt_eq_self_of_lt (by omega)]
  have hP0 : 2 * (X + 1 : ℤ[X]).natDegree < h.natDegree ∧ h.natDegree < 2 * 3 ∧
      h = X ^ 3 * (X + 1 : ℤ[X]).reverse + C (0 : ℤ) * X ^ (h.natDegree / 2) + (X + 1) := by
    refine ⟨?_, by omega, ?_⟩
    · have : (X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
      omega
    · rw [hu_rev, map_zero, zero_mul, add_zero]
      dsimp [h]; ring
  have heven : Even (h.eval 1) := by
    have : h.eval 1 = 4 := by simp [h]
    rw [this]; exact ⟨2, by decide⟩
  have _ha0 : (X + 1, 3, (0 : ℤ)).2.2 = 0 :=
    hsplit.2.2 (X + 1, 3, 0) hP0 h01 heven
  refine ⟨(X + 1, 3, 0), ⟨hP0, rfl⟩, ?_⟩
  rintro t ⟨hPt, -⟩
  obtain ⟨u, _, huniq⟩ := hsplit.1
  exact (huniq t hPt).trans (huniq (X + 1, 3, 0) hP0).symm

-- Genuine negative boundary test for `existsUnique_reciprocal_split`:
-- `h = X^2 + 2*X + 1` is reciprocal of degree 2 > 0 with `Even (h.eval 1)` (`h(1) = 4`),
-- dropping only `IsZeroOnePoly h`. Its unique split `(1, 2, 2)` satisfies `a = 2 ≠ 0`.
example :
    let h : ℤ[X] := X ^ 2 + 2 * X + 1
    IsReciprocalPoly h ∧ 0 < h.natDegree ∧ Even (h.eval 1) ∧ ¬ IsZeroOnePoly h ∧
      ∃ t : ℤ[X] × ℕ × ℤ,
        (2 * t.1.natDegree < h.natDegree ∧ h.natDegree < 2 * t.2.1 ∧
          h = X ^ t.2.1 * t.1.reverse + C t.2.2 * X ^ (h.natDegree / 2) + t.1) ∧
        t.2.2 ≠ 0 := by
  intro h
  have hdeg : h.natDegree = 2 := by dsimp [h]; compute_degree!
  have hrec : IsReciprocalPoly h := by
    rw [isReciprocalPoly_iff]
    ext i
    rw [coeff_reverse, hdeg]
    rcases i with _ | _ | _ | i
    · rw [revAt_le (by omega)]; simp [h, coeff_X_pow, coeff_X, coeff_one]
    · rw [revAt_le (by omega)]
    · rw [revAt_le (by omega)]; simp [h, coeff_X_pow, coeff_X, coeff_one]
    · rw [revAt_eq_self_of_lt (by omega)]
  have heven : Even (h.eval 1) := by
    have : h.eval 1 = 4 := by simp [h]
    rw [this]; exact ⟨2, by decide⟩
  have hnot01 : ¬ IsZeroOnePoly h := by
    intro h01
    have h1 := h01 1
    have hc1 : h.coeff 1 = 2 := by
      dsimp [h]
      rw [show (2 : ℤ[X]) = C 2 from rfl]
      simp [coeff_X_pow, coeff_X, coeff_one]
    rw [hc1] at h1
    omega
  refine ⟨hrec, by omega, heven, hnot01, (1, 2, 2), ?_, by decide⟩
  refine ⟨by rw [natDegree_one, hdeg]; decide, by dsimp only; omega, ?_⟩
  have hrev1 : (1 : ℤ[X]).reverse = 1 := by
    ext i; rw [coeff_reverse, natDegree_one]; rcases i with _ | i
    · rw [revAt_le (by omega)]
    · rw [revAt_eq_self_of_lt (by omega)]
  rw [hrev1, mul_one, hdeg]
  simp only [Nat.reduceDiv, pow_one, map_ofNat]
  rfl

/-! ### Positive tests for `not_irreducible_comp_pow_iff` (Theorem 1.2, Capelli) -/

-- Reducible case: `f = Φ₃ = X^2 + X + 1`, `r = 6`. Since `2 ∣ 6` and `f(X^2) = Φ₆ * Φ₃` is
-- reducible, Capelli's theorem gives `¬ Irreducible (f.comp (X ^ 6))`.
example : ¬ Irreducible ((cyclotomic 3 ℤ).comp (X ^ 6)) := by
  have hirr3 := cyclotomic.irreducible (n := 3) (by decide)
  rw [not_irreducible_comp_pow_iff _ 6 hirr3 (by decide)]
  left
  refine ⟨2, Nat.prime_two, by decide, ?_⟩
  intro hsq
  have hfac : (cyclotomic 3 ℤ).comp (X ^ 2) = cyclotomic 6 ℤ * cyclotomic 3 ℤ := by
    simpa only [expand_eq_comp_X_pow] using
      cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (n := 3) (by decide) ℤ
  exact (hsq.isUnit_or_isUnit hfac).elim
    (cyclotomic.irreducible (n := 6) (by decide)).not_isUnit hirr3.not_isUnit

-- Irreducible case: `f = Φ₂ = X + 1`, `r = 4`. Since `f(X^2) = Φ₄` and `f(X^4) = Φ₈` are both
-- irreducible, Capelli's theorem implies `Irreducible (f.comp (X ^ 4))`.
example : Irreducible ((cyclotomic 2 ℤ).comp (X ^ 4)) := by
  have hirr2 := cyclotomic.irreducible (n := 2) (by decide)
  by_contra hnot
  rcases (not_irreducible_comp_pow_iff _ 4 hirr2 (by decide)).mp hnot with
    ⟨p, hp, hdvd, hred⟩ | ⟨_, hred⟩
  · have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hdvd))
    subst hp2
    have h4 : (cyclotomic 2 ℤ).comp (X ^ 2) = cyclotomic 4 ℤ := by
      simpa only [expand_eq_comp_X_pow] using
        cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_refl 2) ℤ
    exact hred (h4 ▸ cyclotomic.irreducible (by decide))
  · have h8 : (cyclotomic 2 ℤ).comp (X ^ 4) = cyclotomic 8 ℤ := by
      have h4 : (cyclotomic 2 ℤ).comp (X ^ 2) = cyclotomic 4 ℤ := by
        simpa only [expand_eq_comp_X_pow] using
          cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_refl 2) ℤ
      have h42 : (cyclotomic 4 ℤ).comp (X ^ 2) = cyclotomic 8 ℤ := by
        simpa only [expand_eq_comp_X_pow] using
          cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 4) ℤ
      rw [show (X : ℤ[X]) ^ 4 = (X ^ 2).comp (X ^ 2) by simp [pow_comp]; ring,
        ← comp_assoc, h4, h42]
    exact hred (h8 ▸ cyclotomic.irreducible (by decide))

/-! ### Positive and boundary tests for `irreducible_comp_pow_two_pow_of_card_lt` (Theorem 1.1) -/

-- Helper: if `p = q * Q + R` with `R ≠ 0` and `R.natDegree < q.natDegree`, then `¬ (q ∣ p)`.
private theorem not_dvd_of_eq_mul_add {p q Q R : (ZMod 2)[X]} (heq : p = q * Q + R)
    (hR0 : R ≠ 0) (hdeg : R.natDegree < q.natDegree) : ¬ (q ∣ p) := by
  rintro ⟨S, hS⟩
  have hqR : q ∣ R := ⟨S - Q, by linear_combination -heq + hS⟩
  have hle : q.natDegree ≤ R.natDegree := natDegree_le_of_dvd hqR hR0
  omega

-- Helper: every element of `ZMod 2` is `0` or `1`.
private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

-- Helper: `p = X^8 + X^5 + X^4 + X^3 + 1` is irreducible over `ZMod 2`.
private theorem irreducible_sample_mod2 :
    Irreducible ((X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))) := by
  let p : (ZMod 2)[X] := X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1
  have hp_eq : (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = p := by
    simp [p]
  rw [hp_eq]
  have hp_deg : p.natDegree = 8 := by dsimp [p]; compute_degree!
  have hp_monic : p.Monic := by dsimp [p]; monicity!
  have h2z : (2 : (ZMod 2)[X]) = 0 := by
    rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from rfl,
      show (2 : ZMod 2) = 0 by decide, map_zero]
  have hno_div : ∀ q : (ZMod 2)[X], q.Monic → 1 ≤ q.natDegree → q.natDegree ≤ 4 → ¬ (q ∣ p) := by
    intro q hqm hq1 hq4 hdvd
    have hq0 : q.coeff 0 = 1 := by
      rcases hdvd with ⟨r, hr⟩
      have h0 : p.coeff 0 = q.coeff 0 * r.coeff 0 := by rw [hr, mul_coeff_zero]
      have hp0 : p.coeff 0 = 1 := by simp [p, coeff_X_pow]
      rw [hp0] at h0
      rcases zmod2_eq_zero_or_one (q.coeff 0) with h | h
      · rw [h, zero_mul] at h0; exact absurd h0 one_ne_zero
      · exact h
    have hq_ev1 : q.eval 1 = 1 := by
      rcases hdvd with ⟨r, hr⟩
      have h1 : p.eval 1 = q.eval 1 * r.eval 1 := by rw [hr, eval_mul]
      have hp1 : p.eval 1 = 1 := by simp [p]; decide
      rw [hp1] at h1
      rcases zmod2_eq_zero_or_one (q.eval 1) with h | h
      · rw [h, zero_mul] at h1; exact absurd h1 one_ne_zero
      · exact h
    have hq_eq : q = X ^ q.natDegree + ∑ i ∈ Finset.range q.natDegree, C (q.coeff i) * X ^ i := by
      ext i
      have hsum_coeff : (∑ j ∈ Finset.range q.natDegree, C (q.coeff j) * X ^ j).coeff i =
          ∑ j ∈ Finset.range q.natDegree, (C (q.coeff j) * X ^ j).coeff i := by
        simp
      rw [coeff_add, coeff_X_pow, hsum_coeff]
      rcases lt_trichotomy i q.natDegree with hlt | rfl | hgt
      · rw [ite_eq_right (ne_of_lt hlt), zero_add, Finset.sum_eq_single i]
        · simp [coeff_C_mul, coeff_X_pow]
        · intro j _ hj; simp [coeff_C_mul, coeff_X_pow, hj.symm]
        · intro hi; exact absurd (Finset.mem_range.mpr hlt) hi
      · rw [ite_eq_left rfl, Finset.sum_eq_zero]
        · simp [hqm.coeff_natDegree]
        · intro j hj
          have : j ≠ q.natDegree := ne_of_lt (Finset.mem_range.mp hj)
          simp [coeff_C_mul, coeff_X_pow, this.symm]
      · rw [coeff_eq_zero_of_natDegree_lt hgt, ite_eq_right (ne_of_gt hgt), zero_add,
          Finset.sum_eq_zero]
        intro j hj
        have : j ≠ i := ne_of_lt (lt_trans (Finset.mem_range.mp hj) hgt)
        simp [coeff_C_mul, coeff_X_pow, this.symm]
    have hdeg_cases : q.natDegree = 1 ∨ q.natDegree = 2 ∨ q.natDegree = 3 ∨ q.natDegree = 4 := by
      omega
    rcases hdeg_cases with hd | hd | hd | hd
    · rw [hd] at hq_eq
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, mul_one, pow_one, hq0, map_one] at hq_eq
      rw [hq_eq] at hq_ev1
      simp only [eval_add, eval_X, eval_one] at hq_ev1
      exact (by decide : (1 + 1 : ZMod 2) ≠ 1) hq_ev1
    · rw [hd] at hq_eq
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, mul_one, pow_one, hq0, map_one] at hq_eq
      rcases zmod2_eq_zero_or_one (q.coeff 1) with h1 | h1
      · rw [h1, map_zero, zero_mul, add_zero] at hq_eq
        rw [hq_eq] at hq_ev1; simp only [eval_add, eval_pow, eval_X, eval_one] at hq_ev1
        exact (by decide : (1 ^ 2 + 1 : ZMod 2) ≠ 1) hq_ev1
      · rw [h1, map_one, one_mul] at hq_eq
        exact not_dvd_of_eq_mul_add
          (Q := X ^ 6 + X ^ 5 + X ^ 2 + 1) (R := X)
          (by rw [hq_eq]; dsimp [p]; linear_combination -h2z * (X ^ 7 + X ^ 6 + X ^ 2 + X))
          X_ne_zero (by rw [hd, natDegree_X]; decide) hdvd
    · rw [hd] at hq_eq
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, mul_one, pow_one, hq0, map_one] at hq_eq
      rcases zmod2_eq_zero_or_one (q.coeff 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (q.coeff 2) with h2 | h2
      · rw [h1, h2] at hq_eq; simp only [map_zero, zero_mul, add_zero] at hq_eq
        rw [hq_eq] at hq_ev1; simp only [eval_add, eval_pow, eval_X, eval_one] at hq_ev1
        exact (by decide : (1 ^ 3 + 1 : ZMod 2) ≠ 1) hq_ev1
      · rw [h1, h2] at hq_eq; simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hq_eq
        exact not_dvd_of_eq_mul_add
          (Q := X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) (R := X)
          (by rw [hq_eq]; dsimp [p]
              linear_combination -h2z * (X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X))
          X_ne_zero (by rw [hd, natDegree_X]; decide) hdvd
      · rw [h1, h2] at hq_eq; simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hq_eq
        exact not_dvd_of_eq_mul_add
          (Q := X ^ 5 + X ^ 3) (R := 1)
          (by rw [hq_eq]; dsimp [p]; linear_combination -h2z * X ^ 6)
          one_ne_zero (by rw [hd, natDegree_one]; decide) hdvd
      · rw [h1, h2] at hq_eq; simp only [map_one, one_mul] at hq_eq
        rw [hq_eq] at hq_ev1; simp only [eval_add, eval_pow, eval_X, eval_one] at hq_ev1
        exact (by decide : (1 ^ 3 + (1 + 1 + 1 ^ 2) : ZMod 2) ≠ 1) hq_ev1
    · rw [hd] at hq_eq
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, mul_one, pow_one, hq0, map_one] at hq_eq
      rcases zmod2_eq_zero_or_one (q.coeff 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (q.coeff 2) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (q.coeff 3) with h3 | h3
      · rw [h1, h2, h3] at hq_eq; simp only [map_zero, zero_mul, add_zero] at hq_eq
        rw [hq_eq] at hq_ev1; simp only [eval_add, eval_pow, eval_X, eval_one] at hq_ev1
        exact (by decide : (1 ^ 4 + 1 : ZMod 2) ≠ 1) hq_ev1
      · rw [h1, h2, h3] at hq_eq
        simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hq_eq
        exact not_dvd_of_eq_mul_add
          (Q := X ^ 4 + X ^ 3 + X ^ 2) (R := X ^ 2 + 1)
          (by rw [hq_eq]; dsimp [p]; linear_combination -h2z * (X ^ 7 + X ^ 6 + X ^ 2))
          (by intro hz; have := congrArg (fun f => f.coeff 0) hz; simp [coeff_X_pow] at this)
          (by rw [hd]; have : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
              omega) hdvd
      · rw [h1, h2, h3] at hq_eq
        simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hq_eq
        exact not_dvd_of_eq_mul_add
          (Q := X ^ 4 + X ^ 2 + X + 1) (R := X)
          (by rw [hq_eq]; dsimp [p]
              linear_combination -h2z * (X ^ 6 + X ^ 4 + X ^ 2 + X))
          X_ne_zero (by rw [hd, natDegree_X]; decide) hdvd
      · rw [h1, h2, h3] at hq_eq
        simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hq_eq
        rw [hq_eq] at hq_ev1; simp only [eval_add, eval_pow, eval_X, eval_one] at hq_ev1
        exact (by decide : (1 ^ 4 + (1 + 1 ^ 2 + 1 ^ 3) : ZMod 2) ≠ 1) hq_ev1
      · rw [h1, h2, h3] at hq_eq
        simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hq_eq
        exact not_dvd_of_eq_mul_add
          (Q := X ^ 4) (R := X ^ 3 + 1)
          (by rw [hq_eq]; dsimp [p]; ring)
          (by intro hz; have := congrArg (fun f => f.coeff 0) hz; simp [coeff_X_pow] at this)
          (by rw [hd]; have : (X ^ 3 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
              omega) hdvd
      · rw [h1, h2, h3] at hq_eq
        simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hq_eq
        rw [hq_eq] at hq_ev1; simp only [eval_add, eval_pow, eval_X, eval_one] at hq_ev1
        exact (by decide : (1 ^ 4 + (1 + 1 + 1 ^ 3) : ZMod 2) ≠ 1) hq_ev1
      · rw [h1, h2, h3] at hq_eq
        simp only [map_zero, zero_mul, add_zero, map_one, one_mul] at hq_eq
        rw [hq_eq] at hq_ev1; simp only [eval_add, eval_pow, eval_X, eval_one] at hq_ev1
        exact (by decide : (1 ^ 4 + (1 + 1 + 1 ^ 2) : ZMod 2) ≠ 1) hq_ev1
      · rw [h1, h2, h3] at hq_eq; simp only [map_one, one_mul] at hq_eq
        exact not_dvd_of_eq_mul_add
          (Q := X ^ 4 + X ^ 3 + X) (R := X ^ 3 + X ^ 2 + X + 1)
          (by rw [hq_eq]; dsimp [p]
              linear_combination -h2z * (X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X))
          (by intro hz; have := congrArg (fun f => f.coeff 0) hz
              simp [coeff_X_pow, coeff_X] at this)
          (by rw [hd]
              have : (X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
              omega) hdvd
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hp_monic.ne_zero hab
  have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hp_monic.ne_zero hab
  have hdeg_sum : a.natDegree + b.natDegree = 8 := by
    rw [← natDegree_mul ha0 hb0, ← hab, hp_deg]
  by_contra hneither
  push Not at hneither
  have ha1 : 1 ≤ a.natDegree := by
    by_contra h
    have h0 : a.natDegree = 0 := by omega
    exact hneither.1 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, h0]; rfl))
  have hb1 : 1 ≤ b.natDegree := by
    by_contra h
    have h0 : b.natDegree = 0 := by omega
    exact hneither.2 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, h0]; rfl))
  have hlc_a : a.leadingCoeff = 1 := by
    have hne : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha0
    rcases zmod2_eq_zero_or_one a.leadingCoeff with h | h
    · exact absurd h hne
    · exact h
  have hlc_b : b.leadingCoeff = 1 := by
    have hne : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb0
    rcases zmod2_eq_zero_or_one b.leadingCoeff with h | h
    · exact absurd h hne
    · exact h
  rcases le_or_gt a.natDegree 4 with hle | hgt
  · exact hno_div a hlc_a ha1 hle ⟨b, hab⟩
  · exact hno_div b hlc_b hb1 (by omega) ⟨a, by rw [mul_comm]; exact hab⟩

-- Nonzero positive test for `irreducible_comp_pow_two_pow_of_card_lt`:
-- `f = X^8 + X^5 + X^4 + X^3 + 1` is an irreducible, reciprocal, non-cyclotomic `0,1`-polynomial
-- with `5 < 15` terms, so `f(X^(2^n))` is irreducible for every `n : ℕ`.
example (n : ℕ) :
    Irreducible ((X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1 : ℤ[X]).comp (X ^ (2 ^ n))) := by
  let f : ℤ[X] := X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + 1
  have hf_deg : f.natDegree = 8 := by dsimp [f]; compute_degree!
  have hf_monic : f.Monic := by dsimp [f]; monicity!
  have hf_01 : IsZeroOnePoly f := by
    intro i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [f, coeff_X_pow, coeff_one]
  have hf_rec : IsReciprocalPoly f := by
    rw [isReciprocalPoly_iff]
    ext i
    rw [coeff_reverse, hf_deg]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · rw [revAt_le (by omega)]; simp [f, coeff_X_pow, coeff_one]
    · rw [revAt_le (by omega)]; simp [f, coeff_X_pow, coeff_one]
    · rw [revAt_le (by omega)]; simp [f, coeff_X_pow, coeff_one]
    · rw [revAt_le (by omega)]; simp [f, coeff_X_pow, coeff_one]
    · rw [revAt_le (by omega)]
    · rw [revAt_le (by omega)]; simp [f, coeff_X_pow, coeff_one]
    · rw [revAt_le (by omega)]; simp [f, coeff_X_pow, coeff_one]
    · rw [revAt_le (by omega)]; simp [f, coeff_X_pow, coeff_one]
    · rw [revAt_le (by omega)]; simp [f, coeff_X_pow, coeff_one]
    · rw [revAt_eq_self_of_lt (by omega)]
  have : (nilradical ℤ).IsPrime := by
    rw [nilradical_eq_zero]
    exact ⟨by simp, fun {a b} h => by simpa [Ideal.mem_bot] using h⟩
  have hf_irr : Irreducible f :=
    Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical
      (Int.castRingHom (ZMod 2)) f hf_monic irreducible_sample_mod2
  have hf_nc : IsNoncyclotomic f := by
    intro k hk hfk
    have hphi : Nat.totient k = 8 := by
      have := congrArg natDegree hfk
      rw [hf_deg, natDegree_cyclotomic] at this
      exact this.symm
    have hev1 : (cyclotomic k ℤ).eval 1 = 5 := by
      rw [← hfk]; simp [f]
    by_cases hpp : ∃ p m : ℕ, p.Prime ∧ p ^ m = k
    · rcases hpp with ⟨p, m, hp, rfl⟩
      rcases m with _ | m
      · simp at hphi
      · have : Fact p.Prime := ⟨hp⟩
        have h1 : (cyclotomic (p ^ (m + 1)) ℤ).eval 1 = p :=
          eval_one_cyclotomic_prime_pow (R := ℤ) m
        have hp5 : p = 5 := by omega
        subst hp5
        rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (Nat.succ_pos m)] at hphi
        rcases m with _ | m
        · simp at hphi
        · have hge : 5 ≤ 5 ^ (m + 1) := by
            simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 5) (Nat.succ_pos m)
          simp only [Nat.succ_sub_one] at hphi
          nlinarith
    · have hnot : ∀ {p : ℕ}, p.Prime → ∀ m : ℕ, p ^ m ≠ k :=
        fun hp m h => hpp ⟨_, _, hp, h⟩
      have h1 : (cyclotomic k ℤ).eval 1 = 1 :=
        eval_one_cyclotomic_not_prime_pow (R := ℤ) hnot
      omega
  have hf_card : f.support.card < 15 := by
    have hsub : f.support ⊆ Finset.range 9 := by
      intro i hi
      exact Finset.mem_range.mpr (by have := le_natDegree_of_mem_supp i hi; omega)
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (by decide)
  exact irreducible_comp_pow_two_pow_of_card_lt f hf_01 hf_irr hf_rec hf_nc hf_card n

-- Genuine negative boundary test for `irreducible_comp_pow_two_pow_of_card_lt`:
-- `f = Φ₇ = X^6 + X^5 + X^4 + X^3 + X^2 + X + 1` satisfies `IsZeroOnePoly f`, `Irreducible f`,
-- `IsReciprocalPoly f`, and `f.support.card < 15`, dropping only `IsNoncyclotomic f`.
-- For `n = 1`, `f(X^2) = Φ₁₄ * Φ₇` is NOT irreducible.
example :
    let f : ℤ[X] := cyclotomic 7 ℤ
    IsZeroOnePoly f ∧ Irreducible f ∧ IsReciprocalPoly f ∧ f.support.card < 15 ∧
      ¬ IsNoncyclotomic f ∧ ¬ Irreducible (f.comp (X ^ (2 ^ 1))) := by
  intro f
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hf_eq : f = ∑ i ∈ Finset.range 7, X ^ i :=
    cyclotomic_prime ℤ 7
  have hf_coeff : ∀ i, f.coeff i = if i < 7 then 1 else 0 := by
    intro i
    have hsum_coeff : (∑ j ∈ Finset.range 7, (X : ℤ[X]) ^ j).coeff i =
        ∑ j ∈ Finset.range 7, ((X : ℤ[X]) ^ j).coeff i := by
      simp
    rw [hf_eq, hsum_coeff]
    by_cases hi : i < 7
    · rw [ite_eq_left hi, Finset.sum_eq_single i]
      · simp [coeff_X_pow]
      · intro j _ hj; simp [coeff_X_pow, hj.symm]
      · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
    · rw [ite_eq_right hi, Finset.sum_eq_zero]
      intro j hj
      have : j ≠ i := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hi))
      simp [coeff_X_pow, this.symm]
  have hf_01 : IsZeroOnePoly f := by
    intro i; rw [hf_coeff]; split_ifs <;> simp
  have hf_irr : Irreducible f := cyclotomic.irreducible (by decide)
  have hf_deg : f.natDegree = 6 := by
    dsimp [f]; rw [natDegree_cyclotomic]; decide
  have hf_rec : IsReciprocalPoly f := by
    rw [isReciprocalPoly_iff]
    ext i
    rw [coeff_reverse, hf_deg, hf_coeff]
    by_cases hi : i ≤ 6
    · rw [revAt_le hi, hf_coeff, ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [revAt_eq_self_of_lt (by omega), hf_coeff]
  have hf_card : f.support.card < 15 := by
    have hsub : f.support ⊆ Finset.range 7 := by
      intro i hi
      exact Finset.mem_range.mpr (by have := le_natDegree_of_mem_supp i hi; omega)
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (by decide)
  have hf_not_nc : ¬ IsNoncyclotomic f := fun h => h 7 (by decide) rfl
  have hf_red : ¬ Irreducible (f.comp (X ^ (2 ^ 1))) := by
    intro hsq
    have hfac : f.comp (X ^ 2) = cyclotomic 14 ℤ * cyclotomic 7 ℤ := by
      simpa only [expand_eq_comp_X_pow] using
        cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (n := 7) (by decide) ℤ
    exact (hsq.isUnit_or_isUnit hfac).elim
      (cyclotomic.irreducible (n := 14) (by decide)).not_isUnit hf_irr.not_isUnit
  exact ⟨hf_01, hf_irr, hf_rec, hf_card, hf_not_nc, hf_red⟩

end MathlibExtTest.PalindromicZeroOneComplete
