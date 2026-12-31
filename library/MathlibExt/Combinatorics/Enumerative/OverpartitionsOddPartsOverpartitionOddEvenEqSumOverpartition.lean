/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

/-!
# Overpartitions of even numbers into odd parts

The even-degree odd-part overpartition counts are a convolution of unrestricted
overpartition counts with the square theta series at `X²`.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, Theorem 10.
-/

namespace MetaMathlibExt

open PowerSeries

/-- A natural number `m` lies in the image of `k ↦ k ^ 2` on `[1, m]` if and only if
`m = k ^ 2` for some natural number `k ≥ 1`. -/
private lemma mem_image_sq_Icc_self_iff (m : ℕ) :
    m ∈ (Finset.Icc 1 m).image (fun k => k ^ 2) ↔ ∃ k, 1 ≤ k ∧ k ^ 2 = m := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
    exact ⟨k, (Finset.mem_Icc.mp hk).1, he⟩
  · rintro ⟨k, hk, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_self_pow two_ne_zero k⟩, rfl⟩

open scoped Classical in
/-- For `d ≠ 0` and `a : ℤ`, the series `θ(a X^d)` has constant term `1`, coefficient
`2 * a ^ (i / d)` at degrees `i = d * k ^ 2` with `k ≥ 1`, and zero elsewhere. -/
private lemma coeff_expand_rescale_theta (d : ℕ) (hd : d ≠ 0) (a : ℤ) (i : ℕ) :
    (expand d hd (rescale a squareThetaSeries)).coeff i =
      (if i = 0 then 1 else 0) +
        if ∃ k, 1 ≤ k ∧ d * k ^ 2 = i then 2 * a ^ (i / d) else 0 := by
  by_cases hdiv : d ∣ i
  · obtain ⟨j, rfl⟩ := hdiv
    have hd' := Nat.pos_of_ne_zero hd
    rw [coeff_expand_mul, coeff_rescale, coeff_squareThetaSeries]
    simp only [mem_image_sq_Icc_self_iff, Nat.mul_left_cancel_iff hd',
      Nat.mul_div_cancel_left _ hd']
    by_cases hj : j = 0
    · simp [hj]
    · simp [hd, hj, mul_ite, mul_comm]
  · have hi : i ≠ 0 := fun h => hdiv (by rw [h]; exact dvd_zero d)
    have hs : ¬ ∃ k, 1 ≤ k ∧ d * k ^ 2 = i := by
      rintro ⟨k, _, h⟩
      exact hdiv ⟨k ^ 2, h.symm⟩
    simp [coeff_expand, hdiv, hi, hs]

open scoped Classical in
private lemma theta_coeff_window (d : ℕ) (hd : d ≠ 0) (a : ℤ) (n i : ℕ) (hi : i ≤ n) :
    (if ∃ k, 1 ≤ k ∧ d * k ^ 2 = i then 2 * a ^ (i / d) else 0) =
      ∑ k ∈ Finset.Icc 1 n, if d * k ^ 2 = i then 2 * a ^ (k ^ 2) else 0 := by
  split_ifs with hs
  · obtain ⟨k, hk, rfl⟩ := hs
    have hd' := Nat.pos_of_ne_zero hd
    have hkn : k ≤ n := (Nat.le_self_pow two_ne_zero k).trans
      ((Nat.le_mul_of_pos_left _ hd').trans hi)
    simp only [Nat.mul_div_cancel_left _ hd', Nat.mul_left_cancel_iff hd',
      (Nat.pow_left_injective two_ne_zero).eq_iff, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_Icc.mpr ⟨hk, hkn⟩)]
  · symm
    refine Finset.sum_eq_zero fun k hk => ite_eq_right fun h => ?_
    exact hs ⟨k, (Finset.mem_Icc.mp hk).1, h⟩

private lemma theta_convolution (d : ℕ) (hd : d ≠ 0) (a : ℤ) (F : ℤ⟦X⟧) (n : ℕ) :
    (expand d hd (rescale a squareThetaSeries) * F).coeff n =
      F.coeff n + 2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => d * k ^ 2 ≤ n),
        a ^ (k ^ 2) * F.coeff (n - d * k ^ 2) := by
  classical
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ i ∈ Finset.range (n + 1),
        ((if i = 0 then 1 else 0) +
          ∑ k ∈ Finset.Icc 1 n, if d * k ^ 2 = i then 2 * a ^ (k ^ 2) else 0) *
            F.coeff (n - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [coeff_expand_rescale_theta,
        theta_coeff_window d hd a n i (Finset.mem_range_succ_iff.mp hi)]
    _ = _ := by
      simp_rw [add_mul, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
      simp [Finset.sum_ite_eq, mul_assoc]

private lemma square_shift_indices (n : ℕ) :
    (Finset.Icc 1 (2 * n)).filter (fun k => 2 * k ^ 2 ≤ 2 * n) =
      (Finset.Icc 1 n).filter (fun k => k ^ 2 ≤ n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hk := Nat.le_self_pow (by decide : 2 ≠ 0) k
  omega

private lemma even_counts_theta_identity :
    rescale (-1 : ℤ) squareThetaSeries *
        mk (fun n => (overpartitionOddPartsCount (2 * n) : ℤ)) =
      mk (fun n => squareThetaSeries.coeff (2 * n)) := by
  ext n
  have h := theta_convolution 1 one_ne_zero (-1)
    (mk (fun n => (overpartitionOddPartsCount (2 * n) : ℤ))) n
  simp only [expand_one_apply, coeff_mk, one_mul] at h
  rw [h, coeff_mk]
  have hr := overpartitionOdd_square_recurrence (2 * n)
  rw [square_shift_indices, ← coeff_squareThetaSeries] at hr
  refine Eq.trans ?_ hr
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.mul_sub]
  congr 1
  apply neg_one_pow_congr
  simp [sq, parity_simps]

private lemma theta_even_coeff (n : ℕ) :
    squareThetaSeries.coeff (2 * n) = (expand 2 two_ne_zero squareThetaSeries).coeff n := by
  classical
  have hs : (∃ k, 1 ≤ k ∧ k ^ 2 = 2 * n) ↔ ∃ l, 1 ≤ l ∧ 2 * l ^ 2 = n := by
    constructor
    · rintro ⟨k, hk, he⟩
      have heven : Even (k ^ 2) := ⟨n, by omega⟩
      obtain ⟨l, hl⟩ := (Nat.even_pow.mp heven).1
      exact ⟨l, by omega, by nlinarith [hl]⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨2 * l, by omega, by ring⟩
  have h₁ := coeff_expand_rescale_theta 1 one_ne_zero 1 (2 * n)
  have h₂ := coeff_expand_rescale_theta 2 two_ne_zero 1 n
  simp [hs] at h₁ h₂
  exact h₁.trans h₂.symm

/-- **Overpartitions of even numbers into odd parts.** Let $\mathrm{po}(m)$ be the number of
overpartitions of $m$ into odd parts and $\overline{p}(m)$ the number of overpartitions of $m$.
For every natural number $n$,
$\mathrm{po}(2n) = \overline{p}(n) + 2 \sum_k \overline{p}(n - 2k^2)$, the sum running over
the integers $k \ge 1$ with $2k^2 \le n$.

The sum cannot start at $k = 0$: at $n = 0$ that would give
$\overline{p}(0) + 2 \, \overline{p}(0) = 3$, whereas $\mathrm{po}(0) = 1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 10 (`integers-2026-A60-thm-10`). -/
public theorem overpartitionOdd_even_eq_sum_overpartition (n : ℕ) :
    overpartitionOddPartsCount (2 * n) =
      Nat.card (Nat.Overpartition n) +
        2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => 2 * k ^ 2 ≤ n),
          Nat.card (Nat.Overpartition (n - 2 * k ^ 2)) := by
  let E : ℤ⟦X⟧ := mk fun j => (overpartitionOddPartsCount (2 * j) : ℤ)
  let G : ℤ⟦X⟧ := Nat.Partition.genFun (fun _ _ => (2 : ℤ))
  have htheta : rescale (-1 : ℤ) squareThetaSeries * G = 1 := by
    have h := congrArg (rescale (-1 : ℤ))
      overpartitionOdd_square_recurrence.theta_mul_rescale_genFun
    simpa only [map_mul, rescale_rescale, neg_mul_neg, one_mul, rescale_one,
      RingHom.id_apply, map_one] using h
  have he : rescale (-1 : ℤ) squareThetaSeries * E =
      expand 2 two_ne_zero squareThetaSeries :=
    even_counts_theta_identity.trans (PowerSeries.ext fun j => by
      simpa only [coeff_mk] using theta_even_coeff j)
  have hE : E = expand 2 two_ne_zero squareThetaSeries * G := by
    calc
      E = 1 * E := (one_mul E).symm
      _ = (rescale (-1 : ℤ) squareThetaSeries * G) * E := by rw [htheta]
      _ = (rescale (-1 : ℤ) squareThetaSeries * E) * G := by ring
      _ = expand 2 two_ne_zero squareThetaSeries * G := by rw [he]
  have hc := congrArg (coeff n) hE
  have hconv := theta_convolution 2 two_ne_zero 1 G n
  simp only [rescale_one, RingHom.id_apply, one_pow, one_mul] at hconv
  rw [hconv] at hc
  simp only [E, coeff_mk, G, ← overpartition_card_eq_coeff_genFun] at hc
  exact_mod_cast hc

end MetaMathlibExt
