/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The support-sum argument and Vandermonde strategy are adapted from
`P2M/Sol/S_Polynomial_eq_of_forall_sum_roots_pow_eq.lean` in
anthropics/fermats-last-theorem, commit
6e837e75355538c7f80bab5b956861e86c4eacc2, lines 15-111.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: the source repository's AI agents; no individual author is named
for this file in its NOTICE or ATTRIBUTION.md.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Reconstruction from power sums

Over a characteristic-zero domain, a multiset with $d$ elements, including its
zero multiplicity, is determined by its cardinality and its power sums of
orders $1, \dots, d$. Consequently, split monic polynomials of equal degree $d$
are determined by the power sums of their roots of orders $1, \dots, d$. Over a
characteristic-zero field with every positive power sum agreeing, this is a
special case.
-/

public section

open scoped BigOperators

namespace Multiset

variable {K : Type*} [CommRing K]

/- Evaluating a power-sum polynomial at the entries of `s` gives the power sum of `s`. -/
private lemma aeval_psum_toList_get (s : Multiset K) (n : ℕ) :
    MvPolynomial.aeval s.toList.get (MvPolynomial.psum (Fin s.toList.length) K n) =
      (s.map (fun x => x ^ n)).sum := by
  have hs : (Finset.univ.val.map s.toList.get) = s := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  rw [MvPolynomial.psum, map_sum]
  simp only [map_pow, MvPolynomial.aeval_X]
  conv_rhs => rw [← hs]
  rw [Multiset.map_map]
  rfl

/- Newton's identities for the entries of a multiset. -/
private lemma mul_esymm_eq_sum (s : Multiset K) (j : ℕ) :
    (j : K) * s.esymm j = (-1) ^ (j + 1) *
      ∑ a ∈ Finset.antidiagonal j with a.1 < j,
        (-1) ^ a.1 * s.esymm a.1 * (s.map (fun x => x ^ a.2)).sum := by
  have hs : (Finset.univ.val.map s.toList.get) = s := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have := congrArg (MvPolynomial.aeval s.toList.get)
    (MvPolynomial.mul_esymm_eq_sum (Fin s.toList.length) K j)
  simpa only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, hs, aeval_psum_toList_get] using this

/-- Over a characteristic-zero domain, multisets of equal cardinality $d$ are
equal if their power sums of orders $1, \dots, d$ agree. Zero entries and
repeated entries are allowed. Over a characteristic-zero field with every
positive power sum agreeing, this is a special case. -/
theorem eq_of_card_eq_of_forall_sum_pow_eq [IsDomain K] [CharZero K] (s t : Multiset K)
    (hcard : s.card = t.card)
    (h : ∀ n : ℕ, 0 < n → n ≤ s.card →
      (s.map (fun x => x ^ n)).sum = (t.map (fun x => x ^ n)).sum) :
    s = t := by
  -- Newton's identities give the elementary symmetric functions up to the cardinality.
  have he : ∀ j, j ≤ s.card → s.esymm j = t.esymm j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [Multiset.esymm]
      · have hjK : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr hj0.ne'
        apply mul_left_cancel₀ hjK
        rw [mul_esymm_eq_sum, mul_esymm_eq_sum]
        congr 1
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
        have hsum := Finset.mem_antidiagonal.mp ha1
        rw [ih a.1 ha2 (by omega), h a.2 (by omega) (by omega)]
  -- By Vieta's formulas they determine the monic polynomial with these roots.
  have hprod : (s.map fun a => Polynomial.X - Polynomial.C a).prod =
      (t.map fun a => Polynomial.X - Polynomial.C a).prod := by
    ext n
    rcases le_or_gt n s.card with hn | hn
    · rw [Multiset.prod_X_sub_C_coeff s hn, Multiset.prod_X_sub_C_coeff t (hcard ▸ hn), ← hcard,
        he _ (Nat.sub_le _ _)]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rwa [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rwa [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, ← hcard])]
  rw [← Polynomial.roots_multiset_prod_X_sub_C s, hprod, Polynomial.roots_multiset_prod_X_sub_C]

end Multiset

namespace Polynomial

/-- Split monic polynomials of equal degree $d$ over a characteristic-zero
domain are equal if the power sums of their roots of orders $1, \dots, d$
agree.

The cited source states this over a characteristic-zero field, with every
positive power sum agreeing; that statement is a special case.

Source: anthropics/fermats-last-theorem, entry433,
`Theorems/Thm_Polynomial_eq_of_forall_sum_roots_pow_eq.lean`, lines 7-12,
at commit 6e837e75355538c7f80bab5b956861e86c4eacc2. -/
theorem eq_of_forall_sum_roots_pow_eq {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (P Q : Polynomial K) (hP : P.Monic) (hQ : Q.Monic)
    (hPs : P.Splits) (hQs : Q.Splits) (hdeg : P.natDegree = Q.natDegree)
    (h : ∀ n : ℕ, 0 < n → n ≤ P.natDegree →
      (P.roots.map (fun z => z ^ n)).sum =
        (Q.roots.map (fun z => z ^ n)).sum) : P = Q := by
  have hcard : P.roots.card = Q.roots.card := by
    rw [← hPs.natDegree_eq_card_roots, ← hQs.natDegree_eq_card_roots, hdeg]
  have hroots := Multiset.eq_of_card_eq_of_forall_sum_pow_eq _ _ hcard
    fun n hn hn' => h n hn (by rwa [hPs.natDegree_eq_card_roots])
  rw [hPs.eq_prod_roots_of_monic hP, hQs.eq_prod_roots_of_monic hQ, hroots]

end Polynomial
