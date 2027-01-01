/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.LinearCombination
import MathlibExt.FieldTheory.Finite.StickelbergerSwan

/-!
# Bluher's parity theorem for sparse binary polynomials

Let `n` be odd, and let `S` be a set of exponents strictly between `0` and `n`. Every `i` in `S` is
odd with `3 * i < n`, or congruent to `n` modulo four. Bluher's theorem says that the residue of `n`
modulo eight determines whether `X ^ n + ∑ i ∈ S, X ^ i + 1` has an odd or an even number of
irreducible factors over the field with two elements.

The proof computes the discriminant modulo eight of the polynomial `F` with the same exponents and
integer coefficients, and applies the Stickelberger–Swan theorem. A power of `n` times this
discriminant is, up to sign, the resultant of `F` and `n * (n * F - X * F')`. The second polynomial
has few coefficients that do not vanish modulo eight. Newton's identities show that many power sums
of the complex roots of `F` vanish, and so this resultant is `1` modulo eight. In the source this
last step is a computation with a Sylvester matrix, by means of the lemma on determinants below.

## Main definitions

* `Polynomial.IsBluherExponentSet`: the condition on the exponents.
* `Polynomial.ofExponents`: the polynomial with these exponents.

## Main results

* `Matrix.det_eq_prod_diag_of_even`: a determinant with few terms modulo eight.
* `Polynomial.IsBluherExponentSet.coeff_auxiliary_modEq`: the coefficients modulo eight.
* `Polynomial.pow_mul_discr_ofExponents`: the discriminant as a resultant.
* `Polynomial.IsBluherExponentSet.resultant_modEq_one`: this resultant modulo eight.
* `Polynomial.IsBluherExponentSet.discr_modEq`: the discriminant modulo eight.
* `Polynomial.IsBluherExponentSet.parity_card_irreducible_dvd`: the number of factors.

## References

* [A. W. Bluher, *A Swan-like Theorem* (§§1–3, pp. 1–4, and §4, Lemma 4.1, p. 4)][bluher2006swan]
-/

public section

open Finset

namespace Matrix

/-- **When only the diagonal contributes modulo eight.** Let `D` be a square matrix over a
commutative ring in which `8 = 0`, such as the integers modulo eight. For all `i ≠ j`, let the entry
`D i j` be even and let `D i j * D j i = 0`. Then the determinant of `D` is the product of its
diagonal entries.

Source: [A. W. Bluher, *A Swan-like Theorem* (§4, Lemma 4.1 and its proof, p. 4)][bluher2006swan].
The form for other rings than the integers modulo eight is derived here. -/
theorem det_eq_prod_diag_of_even {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (h8 : (8 : R) = 0) (D : Matrix m m R) (heven : ∀ i j, i ≠ j → Even (D i j))
    (hzero : ∀ i j, i ≠ j → D i j * D j i = 0) : D.det = ∏ i, D i i := by
  rw [det_apply, sum_eq_single 1 (fun σ _ hσ => ?_) fun h => absurd (mem_univ _) h]
  · simp
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra! h
    exact hσ (Equiv.ext h)
  have h1 : σ (σ i) ≠ σ i := fun h => hi (σ.injective h)
  rw [smul_eq_zero_of_right]
  by_cases h2 : σ (σ i) = i
  · rw [← prod_sdiff (subset_univ {i, σ i}), prod_pair hi.symm, h2, hzero _ _ hi, mul_zero]
  · have h3 : σ (σ (σ i)) ≠ σ (σ i) := fun h => h1 (σ.injective h)
    obtain ⟨a, ha⟩ := heven _ _ hi
    obtain ⟨b, hb⟩ := heven _ _ h1
    obtain ⟨c, hc⟩ := heven _ _ h3
    rw [← prod_sdiff (subset_univ {i, σ i, σ (σ i)}), prod_insert (by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hi.symm, fun h => h2 h.symm⟩),
      prod_pair h1.symm, ha, hb, hc,
      show (a + a) * ((b + b) * (c + c)) = 8 * (a * b * c) by ring, h8, zero_mul, mul_zero]

end Matrix

namespace Polynomial

/-- **The allowed exponents and the zero–one lift.** Let `n` be a natural number and `S` a finite
set of natural numbers. The set `S` is allowed for the degree `n` when every `i` in `S` satisfies
`0 < i < n` and, in addition, `i` is odd with `3 * i < n` or `i` is congruent to `n` modulo four. In
the source `n` is odd. The polynomials with these exponents over the field with two elements and
over the integers are given by `Polynomial.ofExponents`.

Source: [A. W. Bluher, *A Swan-like Theorem* (§1, main theorem, (1), pp. 1–2, and §3, (3),
p. 3)][bluher2006swan]. The form for even `n` is defined here. -/
@[expose]
def IsBluherExponentSet (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, 0 < i ∧ i < n ∧ (Odd i ∧ 3 * i < n ∨ i ≡ n [MOD 4])

/-- **The polynomial with given exponents.** Let `R` be a semiring, `n` a natural number and `S` a
finite set of natural numbers. This is the polynomial `X ^ n + ∑ i ∈ S, X ^ i + 1` over `R`. In the
source `n` is odd, `S` is an allowed set of exponents, and `R` is the field with two elements or,
for the zero–one lift, the ring of integers.

Source: [A. W. Bluher, *A Swan-like Theorem* (§1, (1), pp. 1–2, and §3, (3), p. 3)][bluher2006swan].
The general form is defined here. -/
@[expose]
noncomputable def ofExponents (R : Type*) [Semiring R] (n : ℕ) (S : Finset ℕ) : R[X] :=
  X ^ n + ∑ i ∈ S, X ^ i + 1

variable {n : ℕ} {S : Finset ℕ}

private theorem IsBluherExponentSet.odd (hS : IsBluherExponentSet n S) (hn : Odd n) {i : ℕ}
    (hi : i ∈ S) : Odd i := by
  rcases (hS i hi).2.2 with h | h
  · exact h.1
  · rw [Nat.odd_iff] at hn ⊢
    unfold Nat.ModEq at h
    omega

private theorem IsBluherExponentSet.pos_lt (hS : IsBluherExponentSet n S) :
    ∀ i ∈ S, 0 < i ∧ i < n :=
  fun i hi => ⟨(hS i hi).1, (hS i hi).2.1⟩

/-- `n (n F - X F')`, term by term. -/
private theorem auxiliary_eq (hS : ∀ i ∈ S, 0 < i ∧ i < n) :
    C (n : ℤ) * (C (n : ℤ) * ofExponents ℤ n S - X * derivative (ofExponents ℤ n S)) =
      C ((n : ℤ) ^ 2) + ∑ i ∈ S, C (((n * (n - i) : ℕ) : ℤ)) * X ^ i := by
  have h1 (i : ℕ) : (X : ℤ[X]) * derivative (X ^ i) = C (i : ℤ) * X ^ i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp
    · rw [derivative_X_pow, mul_left_comm, mul_pow_sub_one h.ne']
  have h2 : ∀ i ∈ S, C (((n * (n - i) : ℕ) : ℤ)) * (X : ℤ[X]) ^ i =
      C (n : ℤ) * (C (n : ℤ) * X ^ i) - C (n : ℤ) * (C (i : ℤ) * X ^ i) := by
    intro i hi
    rw [Nat.cast_mul, Nat.cast_sub (hS i hi).2.le, C_mul, C_sub]
    ring
  rw [sum_congr rfl h2, sum_sub_distrib, ofExponents]
  simp only [derivative_add, derivative_sum, derivative_one, add_zero, mul_add, mul_sum, h1,
    mul_sub]
  rw [C_pow]
  ring

/-- `n (n F - X F')` modulo eight, as an identity of polynomials. -/
private theorem dvd_auxiliary (hn : Odd n) (hS : IsBluherExponentSet n S) :
    (8 : ℤ[X]) ∣ (1 +
      2 * (∑ i ∈ S with n - i ≡ 2 [MOD 4], C (((n * (n - i) / 2 : ℕ) : ℤ)) * X ^ i) +
      4 * ∑ i ∈ S with n - i ≡ 4 [MOD 8], C (((n * (n - i) / 4 : ℕ) : ℤ)) * X ^ i) -
      C (n : ℤ) * (C (n : ℤ) * ofExponents ℤ n S - X * derivative (ofExponents ℤ n S)) := by
  rw [auxiliary_eq hS.pos_lt]
  simp only [sum_filter, mul_sum]
  have h1 : (1 + ∑ i ∈ S, 2 * (if n - i ≡ 2 [MOD 4] then
        C (((n * (n - i) / 2 : ℕ) : ℤ)) * X ^ i else 0) +
      ∑ i ∈ S, 4 * (if n - i ≡ 4 [MOD 8] then
        C (((n * (n - i) / 4 : ℕ) : ℤ)) * X ^ i else 0) : ℤ[X]) -
      (C ((n : ℤ) ^ 2) + ∑ i ∈ S, C (((n * (n - i) : ℕ) : ℤ)) * X ^ i) =
      C (1 - (n : ℤ) ^ 2) + ∑ i ∈ S, C ((2 * (if n - i ≡ 2 [MOD 4] then n * (n - i) / 2 else 0) +
        4 * (if n - i ≡ 4 [MOD 8] then n * (n - i) / 4 else 0) : ℕ) - ((n * (n - i) : ℕ) : ℤ)) *
          X ^ i := by
    have h2 : ∀ i ∈ S, (C (((2 * (if n - i ≡ 2 [MOD 4] then n * (n - i) / 2 else 0) +
        4 * (if n - i ≡ 4 [MOD 8] then n * (n - i) / 4 else 0) : ℕ) : ℤ) -
          ((n * (n - i) : ℕ) : ℤ)) * X ^ i : ℤ[X]) =
        2 * (if n - i ≡ 2 [MOD 4] then C (((n * (n - i) / 2 : ℕ) : ℤ)) * X ^ i else 0) +
        4 * (if n - i ≡ 4 [MOD 8] then C (((n * (n - i) / 4 : ℕ) : ℤ)) * X ^ i else 0) -
        C (((n * (n - i) : ℕ) : ℤ)) * X ^ i := by
      intro i _
      split_ifs <;> simp [sub_mul, add_mul, mul_assoc]
    rw [sum_congr rfl h2, sum_sub_distrib, sum_add_distrib, C_sub, C_1]
    ring
  rw [h1]
  have h8 {c : ℤ} (h : (8 : ℤ) ∣ c) (p : ℤ[X]) : (8 : ℤ[X]) ∣ C c * p := by
    obtain ⟨d, rfl⟩ := h
    exact ⟨C d * p, by rw [C_mul, mul_assoc]; rfl⟩
  refine dvd_add ?_ (dvd_sum fun i hi => h8 ?_ _)
  · rw [← mul_one (C _)]
    refine h8 ?_ _
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self (k : ℤ)
    exact ⟨-r, by push_cast; linear_combination -4 * hr⟩
  · have h3 := (hS i hi).2.1
    have h4 : (n - i) % 2 = 0 := by
      have := Nat.odd_iff.1 (hS.odd hn hi)
      have := Nat.odd_iff.1 hn
      omega
    obtain ⟨t, ht⟩ : ∃ t, n - i = 2 * t := ⟨(n - i) / 2, by omega⟩
    obtain ⟨m, hm⟩ := hn
    rw [ht]
    have h5 : n * (2 * t) / 2 = n * t := by
      rw [mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · have h6 : n * (2 * (2 * s)) / 4 = n * s := by
        rw [show n * (2 * (2 * s)) = 4 * (n * s) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [ite_eq_right (by unfold Nat.ModEq; omega), h6]
      rcases Nat.even_or_odd' s with ⟨r, rfl | rfl⟩
      · rw [ite_eq_right (by unfold Nat.ModEq; omega)]
        exact ⟨-(n * r), by push_cast; ring⟩
      · rw [ite_eq_left (by unfold Nat.ModEq; omega)]
        exact ⟨0, by push_cast; ring⟩
    · rw [ite_eq_left (by unfold Nat.ModEq; omega), ite_eq_right (by unfold Nat.ModEq; omega), h5]
      exact ⟨0, by push_cast; ring⟩

/-- **The coefficients that survive modulo eight.** Let `n` be odd, let `S` be an allowed set of
exponents, and let `F` be the polynomial `X ^ n + ∑ i ∈ S, X ^ i + 1` over the integers. Let `G₂` be
the sum of the `(n * (n - i) / 2) * X ^ i` over the `i` in `S` with `n - i` congruent to `2` modulo
four, and let `G₄` be the sum of the `(n * (n - i) / 4) * X ^ i` over the `i` in `S` with `n - i`
congruent to `4` modulo eight. These divisions are exact. Then every coefficient of
`n * (n * F - X * F')` is congruent modulo eight to the one of `1 + 2 * G₂ + 4 * G₄`. Every exponent
`i` that occurs in `G₂` satisfies `3 * i < n`, and every exponent that occurs in `G₄` is less than
`n`.

Source: [A. W. Bluher, *A Swan-like Theorem* (§3, p. 4, the first display, the definitions of the
two auxiliary polynomials and the bounds following them)][bluher2006swan]. -/
theorem IsBluherExponentSet.coeff_auxiliary_modEq (hS : IsBluherExponentSet n S) (hn : Odd n) :
    let F := ofExponents ℤ n S
    let G₂ : ℤ[X] := ∑ i ∈ S with n - i ≡ 2 [MOD 4], C (((n * (n - i) / 2 : ℕ) : ℤ)) * X ^ i
    let G₄ : ℤ[X] := ∑ i ∈ S with n - i ≡ 4 [MOD 8], C (((n * (n - i) / 4 : ℕ) : ℤ)) * X ^ i
    (∀ k, (C (n : ℤ) * (C (n : ℤ) * F - X * derivative F)).coeff k ≡
        (1 + 2 * G₂ + 4 * G₄).coeff k [ZMOD 8]) ∧
      (∀ i ∈ G₂.support, 3 * i < n) ∧ ∀ i ∈ G₄.support, i < n := by
  intro F G₂ G₄
  have hsupp (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℤ) {i : ℕ}
      (hi : i ∈ (∑ i ∈ S with p i, C (c i) * X ^ i : ℤ[X]).support) : i ∈ S ∧ p i := by
    rw [mem_support_iff, finsetSum_coeff] at hi
    obtain ⟨j, hj, h⟩ := exists_ne_zero_of_sum_ne_zero hi
    rw [coeff_C_mul_X_pow] at h
    obtain rfl : i = j := by by_contra h'; exact h (ite_eq_right h')
    exact mem_filter.1 hj
  refine ⟨fun k => ?_, fun i hi => ?_, fun i hi => (hS i (hsupp _ _ hi).1).2.1⟩
  · obtain ⟨p, hp⟩ := dvd_auxiliary hn hS
    refine (Int.modEq_iff_dvd.2 ⟨p.coeff k, ?_⟩)
    rw [← coeff_sub, hp, show (8 : ℤ[X]) = C 8 from rfl, coeff_C_mul]
  · obtain ⟨h1, h2⟩ := hsupp _ _ hi
    rcases (hS i h1).2.2 with h | h
    · exact h.2
    · have := (hS i h1).2.1
      unfold Nat.ModEq at h h2
      omega

section Roots

variable (n S) in
/-- The complex roots of the lift. -/
private noncomputable def complexRoots : Multiset ℂ :=
  ((ofExponents ℤ n S).map (Int.castRingHom ℂ)).roots

private theorem monic_ofExponents {R : Type*} [CommRing R] [Nontrivial R] (hn : 0 < n)
    (hS : ∀ i ∈ S, 0 < i ∧ i < n) :
    (ofExponents R n S).Monic ∧ (ofExponents R n S).natDegree = n := by
  have h : (∑ i ∈ S, (X : R[X]) ^ i + 1).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_sum_le _ _)
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i hi => ?_)
      rw [degree_X_pow]
      exact Nat.cast_lt.2 (hS i hi).2
    · rw [degree_one]
      exact_mod_cast hn
  rw [ofExponents, add_assoc]
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

private theorem coeff_ofExponents {R : Type*} [Semiring R] {k : ℕ} (h0 : 0 < k) (hk : k < n) :
    (ofExponents R n S).coeff k = if k ∈ S then 1 else 0 := by
  rw [ofExponents, coeff_add, coeff_add, coeff_X_pow, ite_eq_right hk.ne, coeff_one,
    ite_eq_right h0.ne', finsetSum_coeff]
  simp [coeff_X_pow]

variable (hn : 0 < n) (hS : ∀ i ∈ S, 0 < i ∧ i < n)
include hn hS

private theorem monic_map : ((ofExponents ℤ n S).map (Int.castRingHom ℂ)).Monic ∧
    ((ofExponents ℤ n S).map (Int.castRingHom ℂ)).natDegree = n := by
  obtain ⟨h1, h2⟩ := monic_ofExponents (R := ℤ) hn hS
  exact ⟨h1.map _, by rw [h1.natDegree_map, h2]⟩

private theorem card_complexRoots : Multiset.card (complexRoots n S) = n := by
  rw [complexRoots, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, (monic_map hn hS).2]

omit hn hS in
private theorem aeval_eq_zero {a : ℂ} (ha : a ∈ complexRoots n S) :
    aeval a (ofExponents ℤ n S) = 0 := by
  rw [aeval_def, ← eval_map]
  exact (mem_roots'.1 ha).2

private theorem isIntegral_of_mem {a : ℂ} (ha : a ∈ complexRoots n S) : IsIntegral ℤ a :=
  ⟨_, (monic_ofExponents hn hS).1, aeval_eq_zero ha⟩

/-- The resultant with the lift is the product of the values at its roots. -/
private theorem resultant_ofExponents (g : ℤ[X]) {k : ℕ} (hk : g.natDegree ≤ k) :
    ((resultant (ofExponents ℤ n S) g n k : ℤ) : ℂ) =
      ((complexRoots n S).map fun a => aeval a g).prod := by
  have h := resultant_eq_prod_eval ((ofExponents ℤ n S).map (Int.castRingHom ℂ))
    (g.map (Int.castRingHom ℂ)) k (natDegree_map_le.trans hk) (IsAlgClosed.splits _)
  rw [(monic_map hn hS).2, resultant_map_map, (monic_map hn hS).1.leadingCoeff, one_pow,
    one_mul] at h
  refine h.trans (congrArg _ (Multiset.map_congr rfl fun a _ => ?_))
  rw [eval_map, aeval_def]
  rfl

private theorem esymm_complexRoots {k : ℕ} (hk : k ≤ n) :
    (complexRoots n S).esymm k = (-1) ^ k * ((ofExponents ℤ n S).coeff (n - k) : ℂ) := by
  have h := coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits ((ofExponents ℤ n S).map
    (Int.castRingHom ℂ))) (k := n - k) (by rw [(monic_map hn hS).2]; omega)
  rw [(monic_map hn hS).2, (monic_map hn hS).1.leadingCoeff, one_mul, coeff_map,
    Nat.sub_sub_self hk, eq_intCast] at h
  rw [h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, complexRoots]

private theorem prod_complexRoots : (complexRoots n S).prod = (-1) ^ n := by
  have h := (IsAlgClosed.splits ((ofExponents ℤ n S).map
    (Int.castRingHom ℂ))).coeff_zero_eq_prod_roots_of_monic (monic_map hn hS).1
  have h0 : (ofExponents ℤ n S).coeff 0 = 1 := by
    rw [ofExponents, coeff_add, coeff_add, coeff_X_pow, ite_eq_right hn.ne, coeff_one,
      ite_eq_left rfl, finsetSum_coeff, sum_eq_zero fun i hi => by
        rw [coeff_X_pow, ite_eq_right (hS i hi).1.ne], zero_add, zero_add]
  rw [coeff_map, h0, (monic_map hn hS).2, map_one] at h
  change (1 : ℂ) = (-1) ^ n * (complexRoots n S).prod at h
  have h2 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination -(-1) ^ n * h - (complexRoots n S).prod * h2

omit hn hS in
/-- Newton's identity for the power sums of a finite family of complex numbers. -/
private theorem newton (s : Multiset ℂ) {m : ℕ} (hm : 0 < m) :
    (s.map (· ^ m)).sum = (-1) ^ (m + 1) * m * s.esymm m -
      ∑ a ∈ antidiagonal m with a.1 ∈ Set.Ioo 0 m,
        (-1) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = s := Quot.exists_rep s
  have h1 : (univ.val.map l.get : Multiset ℂ) = (l : Multiset ℂ) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  have h2 (k : ℕ) : MvPolynomial.aeval l.get (MvPolynomial.psum (Fin l.length) ℂ k) =
      ((l : Multiset ℂ).map (· ^ k)).sum := by
    rw [MvPolynomial.psum, map_sum, ← h1, Multiset.map_map]
    simp only [map_pow, MvPolynomial.aeval_X]
    rfl
  have h := congrArg (MvPolynomial.aeval l.get)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin l.length) ℂ m hm)
  simpa only [map_sub, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, h2,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, h1] using h

/-- The power sums of the roots that vanish. -/
private theorem sum_pow_complexRoots (ho : Odd n) (hA : IsBluherExponentSet n S) :
    ∀ m, 0 < m → m < n → Odd m ∨ m % 4 = 2 ∧ 3 * m < 2 * n →
      ((complexRoots n S).map (· ^ m)).sum = 0 := by
  have hn2 := Nat.odd_iff.1 ho
  have hesymm {k : ℕ} (h0 : 0 < k) (hk : k < n) (h : n - k ∉ S) :
      (complexRoots n S).esymm k = 0 := by
    rw [esymm_complexRoots hn hS hk.le, coeff_ofExponents (by omega) (by omega), ite_eq_right h]
    simp
  have hmem {k : ℕ} (hk : k < n) (h : n - k ∈ S) : k % 4 = 0 ∨ k % 2 = 0 ∧ 2 * n < 3 * k := by
    have h1 := Nat.odd_iff.1 (hA.odd ho h)
    rcases (hA _ h).2.2 with h2 | h2
    · exact Or.inr ⟨by omega, by omega⟩
    · unfold Nat.ModEq at h2
      exact Or.inl (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h0 hmn h
    rw [Nat.odd_iff] at h
    rw [newton _ h0, hesymm h0 hmn (fun hm => by have := hmem hmn hm; omega), mul_zero, zero_sub,
      neg_eq_zero]
    refine sum_eq_zero fun a ha => ?_
    obtain ⟨ha, h1, h2⟩ := mem_filter.1 ha
    have ha := mem_antidiagonal.1 ha
    by_cases h3 : n - a.1 ∈ S
    · have h4 := hmem (h2.trans hmn) h3
      rw [ih a.2 (by omega) (by omega) (by omega) (by rw [Nat.odd_iff]; omega), mul_zero]
    · rw [hesymm h1 (h2.trans hmn) h3, mul_zero, zero_mul]

/-- **The signed resultant identity for the zero–one lift.** Let `n` be positive, let `S` be a
finite set of natural numbers strictly between `0` and `n`, and let `F` be the polynomial
`X ^ n + ∑ i ∈ S, X ^ i + 1` over the integers. Then `n ^ n` times the discriminant of `F` is
`(-1) ^ (n * (n - 1) / 2)` times the resultant of `F` and `n * (n * F - X * F')`. In the source `n`
is odd and `S` is an allowed set of exponents.

Source: [A. W. Bluher, *A Swan-like Theorem* (§2, pp. 2–3, for the monic discriminant and resultant
conventions; §3, immediately after (3), p. 3, for this identity)][bluher2006swan]. The form for the
other degrees and exponents is derived here. -/
theorem pow_mul_discr_ofExponents :
    let F := ofExponents ℤ n S
    (n : ℤ) ^ n * F.discr = (-1) ^ (n * (n - 1) / 2) *
      resultant F (C (n : ℤ) * (C (n : ℤ) * F - X * derivative F)) := by
  intro F
  obtain ⟨h1, h2⟩ := monic_ofExponents (R := ℤ) hn hS
  have h3 := resultant_deriv (f := F) (natDegree_pos_iff_degree_pos.1 (h2.symm ▸ hn))
  have h4 := resultant_ofExponents hn hS (C (n : ℤ) * (C (n : ℤ) * F - X * derivative F)) le_rfl
  have h5 := resultant_ofExponents hn hS (derivative F) (k := n - 1)
    ((natDegree_derivative_le F).trans_eq (by rw [h2]))
  rw [show F.natDegree = n from h2, show F.leadingCoeff = 1 from h1, mul_one] at h3
  have h6 : (complexRoots n S).map (fun a => aeval a (C (n : ℤ) * (C (n : ℤ) * F -
      X * derivative F))) =
      (complexRoots n S).map fun a => -(n : ℂ) * (a * aeval a (derivative F)) :=
    Multiset.map_congr rfl fun a ha => by
      rw [map_mul, map_sub, map_mul, map_mul, aeval_eq_zero ha, aeval_X, aeval_C]
      simp
  rw [h6, Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.map_const',
    Multiset.prod_replicate, card_complexRoots hn hS, Multiset.map_id',
    prod_complexRoots hn hS, ← h5, h3, ← mul_assoc,
    ← mul_pow, neg_mul_neg, mul_one] at h4
  have h7 : resultant F (C (n : ℤ) * (C (n : ℤ) * F - X * derivative F)) =
      (n : ℤ) ^ n * ((-1) ^ (n * (n - 1) / 2) * F.discr) := by
    rw [resultant, show F.natDegree = n from h2]
    exact_mod_cast h4
  rw [h7, mul_left_comm, ← mul_assoc ((-1 : ℤ) ^ _), ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_mul]

end Roots

section Congruence

/-- A product of factors `1 + 2 x + 8 y` modulo eight. -/
private theorem exists_prod_eq (O : Subalgebra ℤ ℂ) (s : Multiset ℂ) (x y : ℂ → ℂ)
    (h : ∀ a ∈ s, x a ∈ O ∧ y a ∈ O) : (s.map x).sum ∈ O ∧ ∃ e ∈ O, ∃ w ∈ O,
      (s.map x).sum ^ 2 - (s.map fun a => x a ^ 2).sum = 2 * e ∧
      (s.map fun a => 1 + 2 * x a + 8 * y a).prod = 1 + 2 * (s.map x).sum + 4 * e + 8 * w := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨by simp, 0, zero_mem _, 0, zero_mem _, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨hS, e, he, w, hw, h1, h2⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    obtain ⟨hx, hy⟩ := h a (Multiset.mem_cons_self a s)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    refine ⟨add_mem hx hS, e + x a * (s.map x).sum, add_mem he (mul_mem hx hS),
      w + x a * e + 2 * x a * w + y a * (1 + 2 * (s.map x).sum + 4 * e + 8 * w), ?_, ?_, ?_⟩
    · exact add_mem (add_mem (add_mem hw (mul_mem hx he)) (mul_mem (mul_mem (ofNat_mem _ 2) hx) hw))
        (mul_mem hy (add_mem (add_mem (add_mem (one_mem _) (mul_mem (ofNat_mem _ 2) hS))
          (mul_mem (ofNat_mem _ 4) he)) (mul_mem (ofNat_mem _ 8) hw)))
    · linear_combination h1
    · rw [h2]; ring

variable (n S) in
/-- The sum of the values of an integer polynomial at the complex roots of the lift. -/
private noncomputable def rootSum : ℤ[X] →+ ℂ where
  toFun g := ((complexRoots n S).map fun a => aeval a g).sum
  map_zero' := by simp
  map_add' g h := by simp [Multiset.sum_map_add]

private theorem rootSum_C_mul_X_pow (c : ℤ) (i : ℕ) :
    rootSum n S (C c * X ^ i) = c * ((complexRoots n S).map (· ^ i)).sum := by
  simp [rootSum, Multiset.sum_map_mul_left]

/-- **The auxiliary resultant is one modulo eight.** Let `n` be odd, let `S` be an allowed set of
exponents, and let `F` be the polynomial `X ^ n + ∑ i ∈ S, X ^ i + 1` over the integers. Then the
resultant of `F` and `n * (n * F - X * F')` is congruent to `1` modulo eight.

Source: [A. W. Bluher, *A Swan-like Theorem* (§3, pp. 3–4, for the construction and congruence; §4,
Lemma 4.1, p. 4, and Lemma 4.4, pp. 7–9, for the general matrix argument)][bluher2006swan]. -/
theorem IsBluherExponentSet.resultant_modEq_one (hS : IsBluherExponentSet n S) (hn : Odd n) :
    let F := ofExponents ℤ n S
    resultant F (C (n : ℤ) * (C (n : ℤ) * F - X * derivative F)) ≡ 1 [ZMOD 8] := by
  intro F
  obtain ⟨hcoeff, -, -⟩ := hS.coeff_auxiliary_modEq hn
  set G₂ : ℤ[X] := ∑ i ∈ S with n - i ≡ 2 [MOD 4], C (((n * (n - i) / 2 : ℕ) : ℤ)) * X ^ i
  set G₄ : ℤ[X] := ∑ i ∈ S with n - i ≡ 4 [MOD 8], C (((n * (n - i) / 4 : ℕ) : ℤ)) * X ^ i
  have h0 : 0 < n := hn.pos
  obtain ⟨p, hp⟩ : C (8 : ℤ) ∣ C (n : ℤ) * (C (n : ℤ) * F - X * derivative F) -
      (1 + 2 * G₂ + 4 * G₄) := by
    refine C_dvd_iff_dvd_coeff _ _ |>.2 fun k => ?_
    rw [coeff_sub]
    exact (hcoeff k).symm.dvd
  let h : ℤ[X] := G₂ + 2 * G₄
  -- the sums over the roots
  have hmono {i : ℕ} (hi : i ∈ S) : ((complexRoots n S).map (· ^ i)).sum = 0 :=
    sum_pow_complexRoots h0 hS.pos_lt hn hS i (hS i hi).1 (hS i hi).2.1 (Or.inl (hS.odd hn hi))
  have h2 : rootSum n S G₂ = 0 := by
    rw [map_sum]
    exact sum_eq_zero fun i hi => by
      rw [rootSum_C_mul_X_pow, hmono (mem_filter.1 hi).1, mul_zero]
  have h4 : rootSum n S G₄ = 0 := by
    rw [map_sum]
    exact sum_eq_zero fun i hi => by
      rw [rootSum_C_mul_X_pow, hmono (mem_filter.1 hi).1, mul_zero]
  have h22 : rootSum n S (G₂ * G₂) = 0 := by
    rw [sum_mul_sum, map_sum]
    refine sum_eq_zero fun i hi => ?_
    rw [map_sum]
    refine sum_eq_zero fun j hj => ?_
    obtain ⟨hi, hi'⟩ := mem_filter.1 hi
    obtain ⟨hj, hj'⟩ := mem_filter.1 hj
    have hi2 := hS i hi
    have hj2 := hS j hj
    have hn2 := Nat.odd_iff.1 hn
    unfold Nat.ModEq at hi' hj' hi2 hj2
    rw [mul_mul_mul_comm, ← C_mul, ← pow_add, rootSum_C_mul_X_pow,
      sum_pow_complexRoots h0 hS.pos_lt hn hS (i + j) (by omega) (by omega)
        (Or.inr ⟨by omega, by omega⟩), mul_zero]
  have hsum : ((complexRoots n S).map fun a => aeval a h).sum = 0 := by
    change rootSum n S (G₂ + 2 * G₄) = 0
    rw [map_add, two_mul, map_add, h2, h4, add_zero, add_zero]
  have hsq : ((complexRoots n S).map fun a => aeval a h ^ 2).sum =
      4 * rootSum n S (G₂ * G₄ + G₄ * G₄) := by
    have h5 : ((complexRoots n S).map fun a => aeval a h ^ 2).sum = rootSum n S (h * h) :=
      congrArg _ (Multiset.map_congr rfl fun a _ => by rw [map_mul, pow_two])
    have h6 : h * h = G₂ * G₂ + 4 • (G₂ * G₄ + G₄ * G₄) := by
      simp only [h, nsmul_eq_mul]
      push_cast
      ring
    rw [h5, h6, map_add, h22, map_nsmul, zero_add, nsmul_eq_mul]
    norm_num
  -- the values at the roots are algebraic integers
  have hO {a : ℂ} (ha : a ∈ complexRoots n S) (g : ℤ[X]) : aeval a g ∈ integralClosure ℤ ℂ := by
    have h5 := aeval_algHom_apply (integralClosure ℤ ℂ).val ⟨a, isIntegral_of_mem h0 hS.pos_lt ha⟩ g
    exact h5 ▸ SetLike.coe_mem _
  obtain ⟨-, e, -, w, hw, h6, h7⟩ := exists_prod_eq (integralClosure ℤ ℂ) (complexRoots n S)
    (fun a => aeval a h) (fun a => aeval a p) fun a ha => ⟨hO ha h, hO ha p⟩
  have h8 := resultant_ofExponents h0 hS.pos_lt
    (C (n : ℤ) * (C (n : ℤ) * F - X * derivative F)) le_rfl
  have h9 : ((complexRoots n S).map fun a => aeval a (C (n : ℤ) * (C (n : ℤ) * F -
      X * derivative F))) = (complexRoots n S).map fun a => 1 + 2 * aeval a h + 8 * aeval a p :=
    Multiset.map_congr rfl fun a _ => by
      rw [sub_eq_iff_eq_add.1 hp]
      simp only [h, map_add, map_mul, map_one, map_ofNat]
      ring
  rw [h9, h7, hsum] at h8
  rw [hsum, hsq] at h6
  have h10 : w - rootSum n S (G₂ * G₄ + G₄ * G₄) ∈ integralClosure ℤ ℂ :=
    sub_mem hw (multiset_sum_mem _ fun b hb => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
      exact hO ha _)
  rw [show F.natDegree = n from (monic_ofExponents h0 hS.pos_lt).2]
  set r : ℤ := resultant F (C (n : ℤ) * (C (n : ℤ) * F - X * derivative F)) n _
  have h11 : w - rootSum n S (G₂ * G₄ + G₄ * G₄) = (((r - 1 : ℤ) / 8 : ℚ) : ℂ) := by
    push_cast
    linear_combination -h8 / 8 + h6 / 4
  obtain ⟨k, hk⟩ := (IsIntegral.mem_range_ratCast_iff h10).1 ⟨_, h11.symm⟩
  refine (Int.modEq_iff_dvd.2 ⟨-k, ?_⟩)
  have h12 : ((1 - r : ℤ) : ℂ) = ((8 * -k : ℤ) : ℂ) := by
    have h13 := hk.trans h11
    push_cast at h13 ⊢
    linear_combination 8 * h13
  exact_mod_cast h12

/-- **The discriminant residues of the zero–one lift.** Let `n` be odd, let `S` be an allowed set of
exponents, and let `F` be the polynomial `X ^ n + ∑ i ∈ S, X ^ i + 1` over the integers. Its
discriminant is congruent to `n * (-1) ^ (n * (n - 1) / 2)` modulo eight. So it is congruent to `1`
if `n` is congruent to `1` or `7` modulo eight, and to `5` if `n` is congruent to `3` or `5`.

Source: [A. W. Bluher, *A Swan-like Theorem* (§3, pp. 3–4, especially the computation after the
auxiliary resultant congruence, p. 4)][bluher2006swan]. -/
theorem IsBluherExponentSet.discr_modEq (hS : IsBluherExponentSet n S) (hn : Odd n) :
    let F := ofExponents ℤ n S
    F.discr ≡ n * (-1) ^ (n * (n - 1) / 2) [ZMOD 8] ∧
      (n % 8 = 1 ∨ n % 8 = 7 → F.discr ≡ 1 [ZMOD 8]) ∧
      (n % 8 = 3 ∨ n % 8 = 5 → F.discr ≡ 5 [ZMOD 8]) := by
  intro F
  obtain ⟨k, hk⟩ := hn
  have hsq : (n : ℤ) ^ 2 ≡ 1 [ZMOD 8] := by
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self (k : ℤ)
    exact (Int.modEq_iff_dvd.2 ⟨-r, by rw [hk]; push_cast; linear_combination -4 * hr⟩)
  have hpow : (n : ℤ) ^ n ≡ n [ZMOD 8] := by
    have h := (hsq.pow k).mul_right (n : ℤ)
    rwa [← pow_mul, ← pow_succ, ← hk, one_pow, one_mul] at h
  have h1 : F.discr ≡ n * (-1) ^ (n * (n - 1) / 2) [ZMOD 8] := by
    have h2 := pow_mul_discr_ofExponents (n := n) (S := S) (by omega) hS.pos_lt
    have h3 := (hS.resultant_modEq_one ⟨k, hk⟩).mul_left ((-1 : ℤ) ^ (n * (n - 1) / 2))
    rw [← h2, mul_one] at h3
    calc F.discr ≡ (n : ℤ) ^ 2 * F.discr [ZMOD 8] := by simpa using (hsq.mul_right F.discr).symm
      _ = n * (n * F.discr) := by ring
      _ ≡ n * ((n : ℤ) ^ n * F.discr) [ZMOD 8] := ((hpow.mul_right _).mul_left _).symm
      _ ≡ n * (-1) ^ (n * (n - 1) / 2) [ZMOD 8] := h3.mul_left _
  have h4 : n * (n - 1) / 2 = n * k := by
    rw [show n - 1 = 2 * k by omega, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  have h5 := h1
  rw [h4, pow_mul, Odd.neg_one_pow ⟨k, hk⟩] at h5
  refine ⟨h1, fun h => ?_, fun h => ?_⟩ <;> unfold Int.ModEq at h5 ⊢ <;>
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow] at h5; omega
  · rw [pow_succ, pow_mul, neg_one_sq, one_pow] at h5; omega
  · rw [pow_mul, neg_one_sq, one_pow] at h5; omega
  · rw [pow_succ, pow_mul, neg_one_sq, one_pow] at h5; omega

/-- **Bluher's factor-count parity theorem.** Let `n` be odd, let `S` be an allowed set of
exponents, and let `f` be the polynomial `X ^ n + ∑ i ∈ S, X ^ i + 1` over the field with two
elements. Then `f` has no repeated root in an algebraic closure. The number of monic irreducible
polynomials that divide `f` is odd if `n` is congruent to `1` or `7` modulo eight. It is even if `n`
is congruent to `3` or `5` modulo eight, and in this case `f` is not irreducible.

Source: [A. W. Bluher, *A Swan-like Theorem* (§1, main theorem and (1), pp. 1–2; §3, pp. 3–4, for
the reduction of the lifted discriminant and the use of the Stickelberger–Swan theorem recalled in
§2, p. 3)][bluher2006swan]. -/
theorem IsBluherExponentSet.parity_card_irreducible_dvd (hS : IsBluherExponentSet n S)
    (hn : Odd n) :
    let f := ofExponents (ZMod 2) n S
    (f.aroots (AlgebraicClosure (ZMod 2))).Nodup ∧
      (n % 8 = 1 ∨ n % 8 = 7 →
        Odd (Nat.card {g : (ZMod 2)[X] // g.Monic ∧ Irreducible g ∧ g ∣ f})) ∧
      (n % 8 = 3 ∨ n % 8 = 5 →
        Even (Nat.card {g : (ZMod 2)[X] // g.Monic ∧ Irreducible g ∧ g ∣ f}) ∧
          ¬ Irreducible f) := by
  intro f
  obtain ⟨h1, h2⟩ := monic_ofExponents (R := ℤ) hn.pos hS.pos_lt
  obtain ⟨h3, h4⟩ := monic_ofExponents (R := ZMod 2) hn.pos hS.pos_lt
  have h5 : (ofExponents ℤ n S).map (Int.castRingHom (ZMod 2)) = f := by
    simp [f, ofExponents, Polynomial.map_sum]
  obtain ⟨-, h6, h7⟩ := hS.discr_modEq hn
  obtain ⟨h8, h8', h9⟩ := card_irreducible_dvd_modEq_natDegree_iff h1 h5
  have hd : f.discr ≠ 0 := by
    rw [h8, Int.odd_iff]
    have h := Nat.odd_iff.1 hn
    unfold Int.ModEq at h6 h7
    omega
  have h10 := h9 hd
  rw [show f.natDegree = n from h4] at h10
  have h := Nat.odd_iff.1 hn
  refine ⟨h8'.1 hd, fun h11 => ?_, fun h11 => ?_⟩
  · have h12 := h10.2 (h6 h11)
    unfold Nat.ModEq at h12
    rw [Nat.odd_iff, h12, h]
  · have h12 : ¬ (ofExponents ℤ n S).discr ≡ 1 [ZMOD 8] := fun h13 => by
      have := (h7 h11).symm.trans h13
      unfold Int.ModEq at this
      omega
    have h13 : Even (Nat.card {g : (ZMod 2)[X] // g.Monic ∧ Irreducible g ∧ g ∣ f}) := by
      rw [← Nat.not_odd_iff_even, Nat.odd_iff]
      exact fun h15 => h12 (h10.1 (h15.trans h.symm))
    refine ⟨h13, fun hi => ?_⟩
    have h14 : Nat.card {g : (ZMod 2)[X] // g.Monic ∧ Irreducible g ∧ g ∣ f} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext ((eq_of_monic_of_associated a.2.1 h3
        (a.2.2.1.associated_of_dvd hi a.2.2.2)).trans (eq_of_monic_of_associated b.2.1 h3
          (b.2.2.1.associated_of_dvd hi b.2.2.2)).symm)⟩, ⟨⟨f, h3, hi, dvd_rfl⟩⟩⟩
    rw [h14] at h13
    exact absurd h13 (by decide)

end Congruence

end Polynomial
