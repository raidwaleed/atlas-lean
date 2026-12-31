/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Weighted substitution in a rational function field

For coprime polynomials $A,B$ with $\deg A>\deg B>0$, the weight $B^n$ clears the
substitution of $A/B$ into a rational function exactly for polynomials of degree at most $n$.
-/

open Polynomial

namespace WeightedSubstitution

variable {K : Type*} [Field K] {A B : K[X]}

local notation "ι" => algebraMap K[X] (RatFunc K)

private lemma map_cleared (A : K[X]) (hB : B ≠ 0) (P : K[X]) :
    ι (∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * A ^ i * B ^ (P.natDegree - i)) =
      ι B ^ P.natDegree * aeval (ι A / ι B) P := by
  rw [aeval_eq_sum_range, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul,
    pow_sub₀ _ (RatFunc.algebraMap_ne_zero hB) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
    div_pow, div_eq_mul_inv]
  ring

-- Clear the two coefficients of a Bézout identity as well as the denominator.
private lemma cleared_denom_isUnit (hB : B ≠ 0) {N D H J : K[X]} (n : ℕ)
    (hND : IsCoprime N D) (hJ : ι J = ι B ^ D.natDegree * aeval (ι A / ι B) D)
    (hJB : IsCoprime J B)
    (hH : ι H * aeval (ι A / ι B) D = ι B ^ n * aeval (ι A / ι B) N) :
    IsUnit J := by
  let E := aeval (R := K) (ι A / ι B)
  obtain ⟨U, V, h⟩ := hND
  have hbez : E U * E N + E V * E D = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, h, map_one]
  have heq : E D * (E U * ι H + E V * ι B ^ n) = ι B ^ n := by
    calc
      _ = E U * (ι H * E D) + E V * E D * ι B ^ n := by ring
      _ = (E U * E N + E V * E D) * ι B ^ n := by rw [hH]; ring
      _ = _ := by rw [hbez, one_mul]
  let L (P : K[X]) := ∑ i ∈ Finset.range (P.natDegree + 1),
    C (P.coeff i) * A ^ i * B ^ (P.natDegree - i)
  have hL (P : K[X]) : ι (L P) = ι B ^ P.natDegree * E P := map_cleared A hB P
  apply (hJB.pow_right (n := D.natDegree + U.natDegree + V.natDegree + n)).isUnit_of_dvd
  refine ⟨L U * B ^ V.natDegree * H + L V * B ^ U.natDegree * B ^ n,
    RatFunc.algebraMap_injective K ?_⟩
  simp only [map_mul, map_add, map_pow, hL, hJ, pow_add]
  change _ = ι B ^ D.natDegree * E D * _
  conv_lhs => rw [← heq]
  ring

private lemma degree_arithmetic {i m e d : ℕ} (hi : i ≤ m) (hd : e ≤ d) :
    i * d + (m - i) * e = m * e + i * (d - e) := by
  rw [Nat.sub_mul, Nat.mul_sub_left_distrib]
  have := Nat.mul_le_mul_right e hi
  have := Nat.mul_le_mul_left i hd
  omega

private theorem cleared_of_coprime (h : IsCoprime A B)
    (hd : B.natDegree < A.natDegree) {P : K[X]} (hP : P ≠ 0) :
    let m := P.natDegree
    let t := fun i ↦ C (P.coeff i) * A ^ i * B ^ (m - i)
    let H := ∑ i ∈ Finset.range (m + 1), t i
    let y := aeval (ι A / ι B) P
    ι H = ι B ^ m * y ∧ H ≠ 0 ∧ H.natDegree = m * A.natDegree ∧ IsCoprime H B ∧
      (∀ i ∈ P.support, (t i).natDegree = m * B.natDegree + i * (A.natDegree - B.natDegree)) ∧
      Set.InjOn (fun i ↦ (t i).natDegree) (↑P.support : Set ℕ) ∧
      y = ι H / ι (B ^ m) ∧ IsCoprime H (B ^ m) ∧ Associated y.denom (B ^ m) ∧
      (m = 0 → H = C (P.coeff 0) ∧ y.num = C (P.coeff 0) ∧ y.denom = 1) := by
  intro m t H y
  have hA := ne_zero_of_natDegree_gt hd
  have hB : B ≠ 0 := by
    rintro rfl
    exact hd.not_ge (natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp h) ▸ Nat.zero_le _)
  have hdeg (i) (hi : i ∈ P.support) :
      (t i).natDegree = m * B.natDegree + i * (A.natDegree - B.natDegree) := by
    dsimp only [t]
    rw [mul_assoc, natDegree_C_mul (mem_support_iff.mp hi),
      natDegree_mul (pow_ne_zero _ hA) (pow_ne_zero _ hB), natDegree_pow, natDegree_pow]
    exact degree_arithmetic (le_natDegree_of_mem_supp i hi) hd.le
  have hinc : StrictMonoOn (fun i ↦ (t i).natDegree) (↑P.support : Set ℕ) := by
    intro i hi j hj hij
    change (t i).natDegree < (t j).natDegree
    rw [hdeg i hi, hdeg j hj]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij (Nat.sub_pos_of_lt hd)) _
  have htop : t m = C P.leadingCoeff * A ^ m := by simp [t, m]
  have hl := leadingCoeff_ne_zero.mpr hP
  have ht : t m ≠ 0 := by
    rw [htop]
    exact mul_ne_zero (C_ne_zero.mpr hl) (pow_ne_zero _ hA)
  have split : H = (∑ i ∈ Finset.range m, t i) + t m := Finset.sum_range_succ _ _
  have hdegree : H.degree = (t m).degree := by
    rw [split]
    apply degree_add_eq_right_of_degree_lt
    have hp := bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr ht)
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hp).mpr fun i hi ↦ ?_)
    by_cases hmem : i ∈ P.support
    · exact degree_lt_degree (hinc hmem (natDegree_mem_support_of_ne_zero hP)
        (Finset.mem_range.mp hi))
    · rw [mem_support_iff, not_not] at hmem
      simpa [t, hmem] using hp
  have hH : H ≠ 0 := degree_ne_bot.mp (hdegree ▸ degree_ne_bot.mpr ht)
  have hnat := natDegree_eq_of_degree_eq hdegree
  rw [htop, natDegree_C_mul hl, natDegree_pow] at hnat
  have hcop : IsCoprime H B := by
    have hdiv : B ∣ ∑ i ∈ Finset.range m, t i :=
      Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right
        (dvd_pow_self B (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi))) _
    obtain ⟨Q, hQ⟩ := hdiv
    rw [split, hQ]
    apply IsCoprime.mul_add_left_left
    rw [htop, isCoprime_mul_unit_left_left (hl.isUnit.map C)]
    exact h.pow_left
  have he : ι H = ι B ^ m * y := map_cleared A hB P
  have hq := pow_ne_zero m hB
  have hy : y = ι H / ι (B ^ m) := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hq), map_pow, mul_comm, he]
  have hred : IsCoprime H (B ^ m) := hcop.pow_right
  refine ⟨he, hH, hnat, hcop, hdeg, hinc.injOn, hy, hred, ?_, ?_⟩
  · refine associated_of_dvd_dvd ((RatFunc.denom_dvd hq).mpr ⟨H, hy⟩) ?_
    apply hred.symm.dvd_of_dvd_mul_left
    rw [← (RatFunc.num_mul_eq_mul_denom_iff hq).mpr hy]
    exact dvd_mul_left _ _
  · intro hm
    have hc : H = C (P.coeff 0) := by simp [H, t, hm]
    rw [hm, pow_zero, map_one, div_one, hc] at hy
    rw [hy, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
    exact ⟨hc, rfl, rfl⟩

/-- **Weighted polynomial substitution with distinct numerator degrees.** Let $K$ be a field,
$A,B$ nonzero coprime polynomials of degrees $d>e>0$, and $P$ nonzero of degree $m$.
The polynomial $H=\sum_{i=0}^m p_i A^i B^{m-i}$, with $p_i$ the coefficients of $P$, represents
$B^m P(A/B)$ in $K(X)$. It is nonzero of degree $md$ and coprime to $B$. The summands with
$p_i\ne 0$ have pairwise distinct degrees $me+i(d-e)$. The fraction $H/B^m$ for $P(A/B)$
is in lowest terms, with reduced denominator equal to $B^m$ up to a nonzero scalar. When
$m=0$ its numerator is $p_0$ and its denominator is one.

The nonzero hypotheses on $A,B$ follow from coprimality and $d>e$. Positivity of $e$ is
retained for the stated setting but not needed for these formulas.

Source: derived here. For the definitions only, see Mathlib at revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `RatFunc` in `Mathlib/FieldTheory/RatFunc/Defs.lean`
and `IsCoprime` in `Mathlib/RingTheory/Coprime/Basic.lean`. -/
public theorem cleared_aeval_natDegree_and_coprime (_hA : A ≠ 0) (_hB : B ≠ 0)
    (h : IsCoprime A B) (hd : B.natDegree < A.natDegree) (_he : 0 < B.natDegree)
    {P : K[X]} (hP : P ≠ 0) :
    let m := P.natDegree
    let t := fun i ↦ C (P.coeff i) * A ^ i * B ^ (m - i)
    let H := ∑ i ∈ Finset.range (m + 1), t i
    let y := aeval (ι A / ι B) P
    ι H = ι B ^ m * y ∧ H ≠ 0 ∧ H.natDegree = m * A.natDegree ∧ IsCoprime H B ∧
      (∀ i ∈ P.support, (t i).natDegree = m * B.natDegree + i * (A.natDegree - B.natDegree)) ∧
      Set.InjOn (fun i ↦ (t i).natDegree) (↑P.support : Set ℕ) ∧
      y = ι H / ι (B ^ m) ∧ IsCoprime H (B ^ m) ∧ Associated y.denom (B ^ m) ∧
      (m = 0 → H = C (P.coeff 0) ∧ y.num = C (P.coeff 0) ∧ y.denom = 1) :=
  cleared_of_coprime h hd hP

private theorem weighted_of_coprime (h : IsCoprime A B) (hd : B.natDegree < A.natDegree)
    (he : 0 < B.natDegree) (n : ℕ) {r : RatFunc K} (hr : r ≠ 0) :
    let x := ι A / ι B
    let Y := ι B ^ n * RatFunc.eval RatFunc.C x r
    aeval x r.denom ≠ 0 ∧
      ((∃ H : K[X], ι H = Y) ↔ ∃ P : K[X], ι P = r ∧ P.natDegree ≤ n) ∧
      (∀ P H : K[X], ι P = r → ι H = Y → H ≠ 0 ∧
        H.natDegree = n * B.natDegree + (A.natDegree - B.natDegree) * P.natDegree) ∧
      (n = 0 → ((∃ H : K[X], ι H = Y) ↔ ∃ c : K, c ≠ 0 ∧ ι (C c) = r)) := by
  intro x Y
  have hB := ne_zero_of_natDegree_gt he
  obtain ⟨hJ, hJ0, hdeg, hcop, -⟩ := cleared_of_coprime h hd r.denom_ne_zero
  have hden : aeval x r.denom ≠ 0 := by
    intro hz
    apply RatFunc.algebraMap_ne_zero hJ0
    rw [hJ, hz, mul_zero]
  have hpoly (P : K[X]) (hp : ι P = r) : Y = ι B ^ n * aeval x P := by
    dsimp only [Y]
    rw [← hp, RatFunc.eval_algebraMap, Algebra.algebraMap_self_apply]
    rfl
  -- First exclude a nonconstant denominator of the original rational function.
  have necessary (H : K[X]) (hH : ι H = Y) : ι r.num = r ∧ r.num.natDegree ≤ n := by
    have cross : ι H * aeval x r.denom = ι B ^ n * aeval x r.num := by
      rw [hH]
      change ι B ^ n * (aeval x r.num / aeval x r.denom) * _ = _
      rw [mul_assoc, div_mul_cancel₀ _ hden]
    have hu := cleared_denom_isUnit hB n r.isCoprime_num_denom hJ hcop cross
    have hzero := natDegree_eq_zero_of_isUnit hu
    rw [hdeg] at hzero
    have hone := eq_one_of_monic_natDegree_zero r.monic_denom
      ((Nat.mul_eq_zero.mp hzero).resolve_right (he.trans hd).ne')
    have hn : ι r.num = r := by
      simpa only [hone, map_one, div_one] using r.num_div_denom
    -- The reduced denominator after substitution is associated to B ^ r.num.natDegree.
    obtain ⟨_, _, _, _, _, _, _, _, hassoc, -⟩ := cleared_of_coprime h hd (RatFunc.num_ne_zero hr)
    have hdiv : B ^ r.num.natDegree ∣ B ^ n := by
      apply hassoc.dvd_iff_dvd_left.mp
      refine (RatFunc.denom_dvd (pow_ne_zero n hB)).mpr ⟨H, ?_⟩
      rw [hH, hpoly _ hn, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero n
        (RatFunc.algebraMap_ne_zero hB))]
    have hle := natDegree_le_of_dvd hdiv (pow_ne_zero n hB)
    rw [natDegree_pow, natDegree_pow] at hle
    exact ⟨hn, Nat.le_of_mul_le_mul_right hle he⟩
  have sufficient (P : K[X]) (hp : ι P = r) (hm : P.natDegree ≤ n) :
      ∃ H : K[X], ι H = Y ∧ H ≠ 0 ∧
        H.natDegree = n * B.natDegree + (A.natDegree - B.natDegree) * P.natDegree := by
    have hp0 : P ≠ 0 := fun hz ↦ hr (by rw [← hp, hz, map_zero])
    obtain ⟨hL, hL0, hLdeg, -⟩ := cleared_of_coprime h hd hp0
    let L := ∑ i ∈ Finset.range (P.natDegree + 1),
      C (P.coeff i) * A ^ i * B ^ (P.natDegree - i)
    refine ⟨B ^ (n - P.natDegree) * L, ?_, mul_ne_zero (pow_ne_zero _ hB) hL0, ?_⟩
    · rw [map_mul, map_pow, hpoly P hp, show ι L = _ from hL, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hm]
    · rw [natDegree_mul (pow_ne_zero _ hB) hL0, natDegree_pow, hLdeg, add_comm,
        degree_arithmetic hm hd.le, mul_comm P.natDegree]
  have criterion : (∃ H : K[X], ι H = Y) ↔ ∃ P : K[X], ι P = r ∧ P.natDegree ≤ n := by
    constructor
    · rintro ⟨H, hH⟩
      exact ⟨r.num, necessary H hH⟩
    · rintro ⟨P, hp, hm⟩
      obtain ⟨H, hH, -⟩ := sufficient P hp hm
      exact ⟨H, hH⟩
  refine ⟨hden, criterion, ?_, ?_⟩
  · intro P H hp hH
    obtain ⟨hn, hm⟩ := necessary H hH
    have hpn := RatFunc.algebraMap_injective K (hp.trans hn.symm)
    obtain ⟨Q, hQ, hrest⟩ := sufficient P hp (hpn ▸ hm)
    exact RatFunc.algebraMap_injective K (hQ.trans hH.symm) ▸ hrest
  · intro hn
    rw [criterion, hn]
    constructor
    · rintro ⟨P, hp, hm⟩
      have hc := eq_C_of_natDegree_le_zero hm
      exact ⟨P.coeff 0, fun hz ↦ hr (by rw [← hp, hc, hz, map_zero, map_zero]),
        by rw [← hc, hp]⟩
    · rintro ⟨c, -, hc⟩
      exact ⟨C c, hc, (natDegree_C c).le⟩

/-- **Polynomial criterion for weighted rational substitution.** Let $A,B$ be nonzero
coprime polynomials over a field $K$, of degrees $d>e>0$. The two nonzero assumptions
are retained for clarity but follow from the degree bounds. For $n\ge 0$ and nonzero
$r\in K(Y)$ the reduced denominator of $r$ does not vanish at $A/B$ in $K(X)$.
The rational function $B^n r(A/B)$ belongs to $K[X]$ exactly when $r$ is a polynomial $P$
of degree at most $n$. The resulting polynomial is nonzero of degree $ne+(d-e)\deg P$.
For $n=0$ exactly the nonzero constants qualify.

Source: derived here. For the definitions only, see Mathlib at revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `RatFunc` in `Mathlib/FieldTheory/RatFunc/Defs.lean`
and `IsCoprime` in `Mathlib/RingTheory/Coprime/Basic.lean`. -/
public theorem weighted_substitution_polynomial_iff (_hA : A ≠ 0) (_hB : B ≠ 0)
    (h : IsCoprime A B) (hd : B.natDegree < A.natDegree) (he : 0 < B.natDegree)
    (n : ℕ) {r : RatFunc K} (hr : r ≠ 0) :
    let x := ι A / ι B
    let Y := ι B ^ n * RatFunc.eval RatFunc.C x r
    aeval x r.denom ≠ 0 ∧
      ((∃ H : K[X], ι H = Y) ↔ ∃ P : K[X], ι P = r ∧ P.natDegree ≤ n) ∧
      (∀ P H : K[X], ι P = r → ι H = Y → H ≠ 0 ∧
        H.natDegree = n * B.natDegree + (A.natDegree - B.natDegree) * P.natDegree) ∧
      (n = 0 → ((∃ H : K[X], ι H = Y) ↔ ∃ c : K, c ≠ 0 ∧ ι (C c) = r)) :=
  weighted_of_coprime h hd he n hr

end WeightedSubstitution
