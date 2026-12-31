/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.ContinuedFractions.RationalFunctionFareyPath
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Continued fraction along a Farey path of polynomials

We prove `MetaMathlibExt.polyContFract_of_farey_path`. Let `u v : ℕ → F[X]` and
`c : ℕ → F` with `v 0 = 1` and, for `1 ≤ i ≤ n`, `c i ≠ 0`, `degree (v (i - 1)) < degree (v i)`
and `u i * v (i - 1) - u (i - 1) * v i = C (c i)`, so adjacent determinants are nonzero
constants. Let `a : ℕ → F[X]` satisfy the prescribed formulas for `a 0`, for `a 1` (if `1 ≤ n`),
for `a 2` (if `2 ≤ n`) and for `a i` with `3 ≤ i ≤ n`. Then `a i` is nonconstant for
`1 ≤ i ≤ n` (`a 0 = u 0` may be constant), and for every `i ≤ n` the `i`th numerator and
denominator of `polyContFract a n` are the images in `RatFunc F` of `C (t i) * u i` and
`C (t i) * v i`, where `t i` is the sign (`1` if `i % 4` is `0` or `1`, else `-1`) times
`∏ j ∈ Icc 1 i, c j ^ (-1) ^ (i - j + 1)`; hence the `i`th convergent is `u i / v i`. The proof
uses a private auxiliary alternating product of the `c j`.

Source: Tuangrat Chaichana, Arlisa Janjing and Teeraphong Phongpattanacharoen,
*An Interpretation of Continued Fractions and Farey Graphs in the Field of
Rational Functions*, INTEGERS 26 (2026), Article A3, Theorem 6.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial

variable {F : Type*}

/-- The alternating product `∏ j ∈ Icc 1 i, c j ^ (-1) ^ (i - j + 1)`. -/
private def fareyProd [CommGroupWithZero F] (c : ℕ → F) (i : ℕ) : F :=
  ∏ j ∈ Finset.Icc 1 i, c j ^ ((-1 : ℤ) ^ (i - j + 1))

/-- `(-1 : ℤ) ^ (k + 1) = -(-1) ^ k`. -/
private theorem neg_one_zpow_succ (k : ℕ) : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by
  rw [pow_succ]
  ring

/-- `(-1 : ℤ) ^ (k + 2) = (-1) ^ k`. -/
private theorem neg_one_zpow_add_two (k : ℕ) : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by
  rw [pow_add]
  norm_num

/-- `fareyProd c 0 = 1`. -/
private theorem fareyProd_zero [CommGroupWithZero F] (c : ℕ → F) : fareyProd c 0 = 1 := by
  simp [fareyProd]

/-- `fareyProd c (i + 1) = (c (i + 1))⁻¹ * (fareyProd c i)⁻¹`. -/
private theorem fareyProd_succ [CommGroupWithZero F] (c : ℕ → F) (i : ℕ) :
    fareyProd c (i + 1) = (c (i + 1))⁻¹ * (fareyProd c i)⁻¹ := by
  unfold fareyProd
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ i + 1)]
  have hexp : ∀ j ∈ Finset.Icc 1 i, ((-1 : ℤ) ^ (i + 1 - j + 1)) = -(((-1 : ℤ) ^ (i - j + 1))) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hsub : i + 1 - j + 1 = (i - j + 1) + 1 := by omega
    rw [hsub, neg_one_zpow_succ]
  have hterm : ∀ j ∈ Finset.Icc 1 i,
      c j ^ ((-1 : ℤ) ^ (i + 1 - j + 1)) = (c j ^ ((-1 : ℤ) ^ (i - j + 1)))⁻¹ := by
    intro j hj
    rw [hexp j hj, zpow_neg]
  rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib]
  have hlast : ((-1 : ℤ) ^ (i + 1 - (i + 1) + 1)) = -1 := by
    simp
  rw [hlast]
  simp [zpow_neg, mul_comm]

/-- `fareyProd c (i + 2) = (c (i + 2))⁻¹ * c (i + 1) * fareyProd c i`. -/
private theorem fareyProd_two_step [CommGroupWithZero F] (c : ℕ → F) (i : ℕ) :
    fareyProd c (i + 2) = (c (i + 2))⁻¹ * c (i + 1) * fareyProd c i := by
  rw [fareyProd_succ, fareyProd_succ, mul_inv_rev, inv_inv, inv_inv,
    mul_comm (fareyProd c i), ← mul_assoc]

/-- `fareyProd c i ≠ 0` for `i ≤ n` when `c j ≠ 0` for `1 ≤ j ≤ n`. -/
private theorem fareyProd_ne_zero [CommGroupWithZero F] (c : ℕ → F) (n : ℕ)
    (hc : ∀ i, 1 ≤ i → i ≤ n → c i ≠ 0) (i : ℕ) (hi : i ≤ n) :
    fareyProd c i ≠ 0 := by
  unfold fareyProd
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  simp only [Finset.mem_Icc] at hj
  exact zpow_ne_zero _ (hc j hj.1 (by omega))

/-- `∏ j ∈ Icc 1 k, c j ^ (2 * (-1) ^ (k + 2 - j + 1)) = fareyProd c k ^ 2`. -/
private theorem fareyProd_sq [CommGroupWithZero F] (c : ℕ → F) (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, c j ^ (2 * (-1 : ℤ) ^ (k + 2 - j + 1))) =
      (fareyProd c k) ^ 2 := by
  unfold fareyProd
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_Icc] at hj
  have hsub : k + 2 - j + 1 = (k - j + 1) + 2 := by omega
  rw [hsub, neg_one_zpow_add_two, mul_comm, zpow_mul, zpow_two, pow_two]

/-- **Continued fraction along a Farey path of polynomials.** Let $F$ be a field, let
$n \in \mathbb N$, let $u_i, v_i \in F[X]$ for $i \ge 0$, and let $c_i \in F$ for $i \ge 1$.
Suppose that $v_0 = 1$ and that for $1 \le i \le n$ we have $c_i \ne 0$,
$\deg v_{i-1} < \deg v_i$ and $u_i v_{i-1} - u_{i-1} v_i = c_i$. Let $a_0, a_1, \ldots \in F[X]$
satisfy $a_0 = u_0$, $a_1 = c_1^{-1} v_1$ if $n \ge 1$, $a_2 = -c_2^{-1} c_1 (u_2 v_0 - u_0 v_2)$
if $n \ge 2$ and, for $3 \le i \le n$,
$$a_i = (-1)^{i+1}c_i^{-1}c_{i-1}(u_i v_{i-2} - u_{i-2} v_i)\prod_{j=1}^{i-2} c_j^{2(-1)^{i-j+1}}.$$
Then $a_i$ is nonconstant for $1 \le i \le n$. Moreover, for every $i \le n$ let
$t_i = \varepsilon_i \prod_{j=1}^{i} c_j^{(-1)^{i-j+1}}$, where $\varepsilon_i = 1$ if
$i \equiv 0, 1 \pmod 4$ and $\varepsilon_i = -1$ if $i \equiv 2, 3 \pmod 4$. Then the numerator
$A_i$ and the denominator $B_i$ of the $i$th convergent of the continued fraction
$[a_0; a_1, \ldots, a_n]$ over $F(X)$ are $A_i = t_i u_i$ and $B_i = t_i v_i$, and this
convergent equals $u_i / v_i$.

The paper's coprimality hypothesis $(u_i, v_i) = 1$ is omitted: it follows from the determinant
condition. The formulas for $a_1$ and $a_2$ are needed only when $n \ge 1$ and $n \ge 2$
respectively.

Source: Tuangrat Chaichana, Arlisa Janjing and Teeraphong Phongpattanacharoen,
*An Interpretation of Continued Fractions and Farey Graphs in the Field of
Rational Functions*, INTEGERS 26 (2026), Article A3, Theorem 6. -/
public theorem polyContFract_of_farey_path [Field F] (u v : ℕ → F[X]) (c : ℕ → F) (n : ℕ)
    (hv0 : v 0 = 1) (hc : ∀ i, 1 ≤ i → i ≤ n → c i ≠ 0)
    (hdeg : ∀ i, 1 ≤ i → i ≤ n → (v (i - 1)).degree < (v i).degree)
    (hdet : ∀ i, 1 ≤ i → i ≤ n → u i * v (i - 1) - u (i - 1) * v i = C (c i))
    (a : ℕ → F[X]) (ha0 : a 0 = u 0) (ha1 : 1 ≤ n → a 1 = C (c 1)⁻¹ * v 1)
    (ha2 : 2 ≤ n → a 2 = -C ((c 2)⁻¹ * c 1) * (u 2 * v 0 - u 0 * v 2))
    (ha : ∀ i, 3 ≤ i → i ≤ n →
      a i = C ((-1) ^ (i + 1) * (c i)⁻¹ * c (i - 1) *
        ∏ j ∈ Finset.Icc 1 (i - 2), c j ^ (2 * (-1 : ℤ) ^ (i - j + 1))) *
        (u i * v (i - 2) - u (i - 2) * v i)) :
    (∀ i, 1 ≤ i → i ≤ n → 0 < (a i).natDegree) ∧
      ∀ i ≤ n, ∃ t : F,
        t = (if i % 4 = 0 ∨ i % 4 = 1 then 1 else -1) *
          ∏ j ∈ Finset.Icc 1 i, c j ^ ((-1 : ℤ) ^ (i - j + 1)) ∧
        (polyContFract a n).nums i = algebraMap F[X] (RatFunc F) (C t * u i) ∧
        (polyContFract a n).dens i = algebraMap F[X] (RatFunc F) (C t * v i) ∧
        (polyContFract a n).convs i =
          algebraMap F[X] (RatFunc F) (u i) / algebraMap F[X] (RatFunc F) (v i) := by
  let sign (i : ℕ) : F := if i % 4 = 0 ∨ i % 4 = 1 then 1 else -1
  let cross (i : ℕ) : F[X] := u (i + 2) * v i - u i * v (i + 2)
  let t (i : ℕ) := sign i * fareyProd c i
  let coeff (i : ℕ) := (-1 : F) ^ (i + 3) * (c (i + 2))⁻¹ * c (i + 1) * (fareyProd c i) ^ 2
  have hquot (i : ℕ) (hi : i + 2 ≤ n) : a (i + 2) = C (coeff i) * cross i := by
    by_cases hi0 : i = 0
    · subst i
      rw [ha2 hi]
      norm_num [coeff, cross, fareyProd_zero]
    · rw [ha (i + 2) (by omega) hi, Nat.add_sub_cancel i 2, fareyProd_sq]
      rfl
  have hstep (i : ℕ) (hi : i + 2 ≤ n) :
      C (c (i + 1)) * u (i + 2) + C (c (i + 2)) * u i = cross i * u (i + 1) ∧
      C (c (i + 1)) * v (i + 2) + C (c (i + 2)) * v i = cross i * v (i + 1) := by
    have hprev : u (i + 1) * v i - u i * v (i + 1) = C (c (i + 1)) :=
      hdet (i + 1) (by omega) (by omega)
    have hcurr : u (i + 2) * v (i + 1) - u (i + 1) * v (i + 2) = C (c (i + 2)) :=
      hdet (i + 2) (by omega) hi
    dsimp only [cross]
    constructor
    · linear_combination -u (i + 2) * hprev - u i * hcurr
    · linear_combination -v (i + 2) * hprev - v i * hcurr
  have hsign (i : ℕ) :
      sign (i + 2) = (-1) ^ (i + 3) * sign (i + 1) ∧ sign i = -sign (i + 2) := by
    simp only [sign, neg_one_pow_eq_ite, Nat.even_iff]
    constructor <;> split_ifs <;> (try simp only [one_mul, neg_one_mul, neg_neg]) <;> omega
  have hne (i : ℕ) (hi : i + 2 ≤ n) : c (i + 1) ≠ 0 ∧ c (i + 2) ≠ 0 ∧ fareyProd c i ≠ 0 :=
    ⟨hc (i + 1) (by omega) (by omega), hc (i + 2) (by omega) hi,
      fareyProd_ne_zero c n hc i (by omega)⟩
  have hrec (i : ℕ) (hi : i + 2 ≤ n) {p q r : F[X]}
      (h : C (c (i + 1)) * r + C (c (i + 2)) * p = cross i * q) :
      a (i + 2) * (C (t (i + 1)) * q) + C (t i) * p = C (t (i + 2)) * r := by
    obtain ⟨hc1, hc2, hPi⟩ := hne i hi
    -- Both coefficients come from scaling the same determinant identity.
    have hscale : coeff i * t (i + 1) = sign (i + 2) * (c (i + 2))⁻¹ * fareyProd c i := by
      dsimp only [coeff, t]
      rw [fareyProd_succ, (hsign i).1]
      field_simp
    have hr : coeff i * t (i + 1) * c (i + 1) = t (i + 2) := by
      rw [hscale]
      dsimp only [t]
      rw [fareyProd_two_step]
      ring
    have hp : coeff i * t (i + 1) * c (i + 2) = -t i := by
      rw [hscale, mul_right_comm, mul_assoc (sign _), inv_mul_cancel₀ hc2, mul_one]
      simp only [t, (hsign i).2, neg_mul, neg_neg]
    rw [hquot i hi, mul_mul_mul_comm, ← C_mul, ← h, mul_add]
    rw [← mul_assoc, ← C_mul, hr, ← mul_assoc, ← C_mul, hp]
    rw [map_neg, neg_mul, add_assoc, neg_add_cancel, add_zero]
  refine ⟨?_, ?_⟩
  · intro i hi hin
    obtain _ | _ | i := i
    · omega
    · have hc1 : c 1 ≠ 0 := hc 1 hi hin
      have hcinv : (c 1)⁻¹ ≠ 0 := inv_ne_zero hc1
      simpa [natDegree_pos_iff_degree_pos, hv0, ha1 hin, natDegree_C_mul hcinv] using hdeg 1 hi hin
    · obtain ⟨hc1, hc2, hPi⟩ := hne i hin
      have hs : coeff i ≠ 0 := by
        simp [coeff, hc1, hc2, hPi]
      have hprev : (v i).degree < (v (i + 1)).degree := hdeg (i + 1) (by omega) (by omega)
      have hcurr : (v (i + 1)).degree < (v (i + 2)).degree := hdeg (i + 2) (by omega) hin
      have hdeg_lt : (C (c (i + 2)) * v i).degree < (C (c (i + 1)) * v (i + 2)).degree := by
        rw [degree_C_mul hc2, degree_C_mul hc1]
        exact hprev.trans hcurr
      have hprod : (cross i * v (i + 1)).natDegree = (v (i + 2)).natDegree := by
        rw [← (hstep i hin).2]
        rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, natDegree_C_mul hc1]
      have hlt := natDegree_lt_natDegree (ne_zero_of_degree_gt hprev) hcurr
      have hle : (cross i * v (i + 1)).natDegree ≤
          (cross i).natDegree + (v (i + 1)).natDegree :=
        natDegree_mul_le
      have hcross : 0 < (cross i).natDegree := by omega
      rw [hquot i hin, natDegree_C_mul hs]
      exact hcross
  · intro i hi
    -- Cancel the common scalar once, leaving just the two recurrences for induction.
    suffices h : (polyContFract a n).nums i = algebraMap F[X] (RatFunc F) (C (t i) * u i) ∧
        (polyContFract a n).dens i = algebraMap F[X] (RatFunc F) (C (t i) * v i) by
      refine ⟨t i, rfl, h.1, h.2, ?_⟩
      rw [GenContFract.conv_eq_num_div_den, h.1, h.2, map_mul _ _ (u i), map_mul _ _ (v i)]
      apply mul_div_mul_left
      have hs : sign i ≠ 0 := by
        unfold sign
        split <;> simp
      exact mt (FaithfulSMul.algebraMap_eq_zero_iff _ _).mp
        (C_ne_zero.mpr (mul_ne_zero hs (fareyProd_ne_zero c n hc i hi)))
    induction i using Nat.twoStepInduction with
    | zero => simp [t, sign, fareyProd_zero, polyContFract_h, ha0, hv0]
    | one =>
      have hc1 := hc 1 le_rfl hi
      have ht1 : t 1 = (c 1)⁻¹ := by simp [t, sign, fareyProd_succ c 0, fareyProd_zero]
      have h : u 1 * v 0 - u 0 * v 1 = C (c 1) := hdet 1 le_rfl hi
      rw [hv0, mul_one] at h
      have hC : C ((c 1)⁻¹ : F) * C (c 1) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc1, C_1]
      rw [polyContFract_nums_one a hi, polyContFract_dens_one a hi, ha0, ha1 hi, ht1]
      refine ⟨congrArg (algebraMap F[X] (RatFunc F)) ?_, rfl⟩
      linear_combination -C (c 1)⁻¹ * h - hC
    | more k ih0 ih1 =>
      obtain ⟨hu0, hv0'⟩ := ih0 (by omega)
      obtain ⟨hu1, hv1⟩ := ih1 (by omega)
      have hs : (polyContFract a n).s.get? (k + 1) =
          some ⟨1, algebraMap F[X] (RatFunc F) (a (k + 2))⟩ := by
        simp [polyContFract_s_get?, show k + 1 < n by omega]
      obtain ⟨hstep_u, hstep_v⟩ := hstep k hi
      rw [GenContFract.nums_recurrence hs hu0 hu1, GenContFract.dens_recurrence hs hv0' hv1]
      simpa only [map_add, map_mul, one_mul] using
        And.intro (congrArg (algebraMap F[X] (RatFunc F)) (hrec k hi hstep_u))
          (congrArg (algebraMap F[X] (RatFunc F)) (hrec k hi hstep_v))

end

end MetaMathlibExt
