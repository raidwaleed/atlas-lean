/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct
public import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitionPrimePower
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct

/-!
# Complete identities and congruences for 2-regular partition triples

This module proves the remaining formal-series identities and congruence families from Paudel,
Sellers, and Wang (2026) on triples of $2$-regular partitions:

* `qEulerProduct_two_square_identity`: $f_2^2 = f_4(1 + 2\sum_{n \ge 1} (-1)^n q^{2n^2})$,
  obtained by substituting $q \mapsto q^2$ in Gauss's theta identity.
* `qEulerProduct_fifth_power_identity`:
  $f_1^5 = f_2^2 \sum_{m \in \mathbb{Z}} (6m+1) q^{m(3m+1)/2}$, proved purely combinatorially
  by pairing Jacobi's cube series with Gauss's theta series and slicing by $n = m + 2k$.
* `tripleTwo_primePower_mod_eight_and_twentyFour`: modulo $8$ (and modulo $24$ when $3 \nmid n$)
  congruences for $T_2(p^{2\alpha+1} n + (p^{2\alpha+2}-1)/8)$, $p \equiv 3, 5, 7 \pmod 8$.
* `tripleTwo_mod_twentyFour` and `tripleTwo_nine_primePower_mod_twentyFour`: modulo $24$
  congruences deduced as corollaries of the prime-power theorem.

## References

* Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
  and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, pp. 1–10,
  Theorems 1–2, Lemma 3, and Corollaries 2–3.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

/-! ### Corollary 3: The theta identity for the second Euler product -/

private theorem expand_two_positiveUnilateralSeries_sq :
    expand 2 two_ne_zero
        (positiveUnilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m)) =
      positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n) := by
  ext n
  by_cases h : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_expand_mul, coeff_positiveUnilateralSeries, coeff_positiveUnilateralSeries]
    have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 (2 * k) :=
      Finset.Icc_subset_Icc_right (by omega)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hiff : m ^ 2 = k ↔ 2 * m ^ 2 = 2 * k := by omega
      simp only [hiff]
    · intro m hm0 hm
      refine ite_eq_right fun he => hm ?_
      have hsq : m ^ 2 = k := by omega
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm0).1
      exact Finset.mem_Icc.mpr ⟨hm1, by nlinarith⟩
  · rw [coeff_expand_of_not_dvd _ _ _ h, coeff_positiveUnilateralSeries]
    symm
    refine Finset.sum_eq_zero fun m _ => ite_eq_right fun he => h ⟨m ^ 2, he.symm⟩

/--
**The theta identity for the second Euler product.** Write
$f_k = \prod_{i \ge 1} (1 - q^{ki})$ for the Euler products, as integer power series in $q$. Then
$$f_2^2 = f_4 \left(1 + 2 \sum_{n \ge 1} (-1)^n q^{2n^2}\right).$$
This is the identity for $f_2^2 / f_4$ with the denominator cleared.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Corollary 3, equation
f22/f4.
-/
public theorem qEulerProduct_two_square_identity :
    qEulerProduct 2 ^ 2 = qEulerProduct 4 *
      (1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n)) := by
  obtain ⟨h1, h2⟩ := qEulerProduct_square_theta_identity
  rw [h2] at h1
  have h := congrArg (expand 2 two_ne_zero) h1
  simp only [map_pow, map_mul, map_add, map_one, map_ofNat,
    expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
    expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
    expand_two_positiveUnilateralSeries_sq] at h
  simpa using h

/-! ### Lemma 3: The fifth-power Euler product identity -/

section FifthPowerIdentity

private lemma coe_negOnePow_nat (t : ℕ) : (Int.negOnePow (t : ℤ) : ℤ) = (-1 : ℤ) ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.cast_succ, Int.negOnePow_add, Units.val_mul, ih, pow_succ]
    rfl

private lemma coe_negOnePow_eq_pow_natAbs (k : ℤ) :
    (Int.negOnePow k : ℤ) = (-1 : ℤ) ^ k.natAbs := by
  cases k with
  | ofNat t => exact coe_negOnePow_nat t
  | negSucc t =>
    change (Int.negOnePow (-((t + 1 : ℕ) : ℤ)) : ℤ) = (-1 : ℤ) ^ (t + 1)
    rw [Int.negOnePow_neg]
    exact coe_negOnePow_nat (t + 1)

private lemma int_mul_pred_nonneg (m : ℤ) : 0 ≤ m * (m - 1) := by
  rcases le_or_gt m 0 with hm | hm
  · exact mul_nonneg_of_nonpos_of_nonpos hm (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma bound_of_tri_add_sq {m k N : ℤ}
    (h : m * (m - 1) + 2 * k ^ 2 = 2 * N) :
    |k| ≤ N + 1 ∧ |m| ≤ N + 1 := by
  have hm0 : 0 ≤ m * (m - 1) := int_mul_pred_nonneg m
  have hk2 : k ^ 2 ≤ N := by nlinarith
  have hkabs : |k| ≤ N + 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hm2 : m * (m - 1) ≤ 2 * N := by nlinarith [sq_nonneg k]
  have hmabs : |m| ≤ N + 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  exact ⟨hkabs, hmabs⟩

private def dSum (n N : ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc (-N - 1) (N + 1),
    if (n - 2 * k) * (n - 2 * k - 1) + 2 * k ^ 2 = 2 * N then
      (Int.negOnePow (n - k) : ℤ)
    else 0

private lemma dSum_eq_sum_of_subset (n N : ℤ) (s : Finset ℤ)
    (hs : ∀ k : ℤ, (n - 2 * k) * (n - 2 * k - 1) + 2 * k ^ 2 = 2 * N → k ∈ s) :
    dSum n N = ∑ k ∈ s,
      if (n - 2 * k) * (n - 2 * k - 1) + 2 * k ^ 2 = 2 * N then
        (Int.negOnePow (n - k) : ℤ)
      else 0 := by
  unfold dSum
  let u := Finset.Icc (-N - 1) (N + 1) ∪ s
  have h1 : (∑ k ∈ Finset.Icc (-N - 1) (N + 1),
      if (n - 2 * k) * (n - 2 * k - 1) + 2 * k ^ 2 = 2 * N then
        (Int.negOnePow (n - k) : ℤ)
      else 0) =
      ∑ k ∈ u,
      if (n - 2 * k) * (n - 2 * k - 1) + 2 * k ^ 2 = 2 * N then
        (Int.negOnePow (n - k) : ℤ)
      else 0 := by
    refine Finset.sum_subset Finset.subset_union_left fun k _ hk => ite_eq_right fun he => hk ?_
    have ⟨hkabs, _⟩ := bound_of_tri_add_sq he
    rw [Finset.mem_Icc]
    rw [abs_le] at hkabs
    exact ⟨by linarith, by linarith⟩
  have h2 : (∑ k ∈ s,
      if (n - 2 * k) * (n - 2 * k - 1) + 2 * k ^ 2 = 2 * N then
        (Int.negOnePow (n - k) : ℤ)
      else 0) =
      ∑ k ∈ u,
      if (n - 2 * k) * (n - 2 * k - 1) + 2 * k ^ 2 = 2 * N then
        (Int.negOnePow (n - k) : ℤ)
      else 0 :=
    Finset.sum_subset Finset.subset_union_right fun k _ hk => ite_eq_right fun he => hk (hs k he)
  exact h1.trans h2.symm

private lemma dSum_eq_zero_of_neg (n N : ℤ) (hN : N < 0) : dSum n N = 0 := by
  rw [dSum_eq_sum_of_subset n N ∅]
  · simp
  · intro k hk
    have hm0 := int_mul_pred_nonneg (n - 2 * k)
    nlinarith [sq_nonneg k]

private lemma dSum_shift (n N : ℤ) : dSum (n + 3) N = dSum n (N - (n + 1)) := by
  let M : ℤ := max (|N|) (|N - (n + 1)|) + 3
  have hL : ∀ k : ℤ,
      (n + 3 - 2 * k) * (n + 3 - 2 * k - 1) + 2 * k ^ 2 = 2 * N →
      k ∈ Finset.Icc (-M) M := by
    intro k hk
    have ⟨hkabs, _⟩ := bound_of_tri_add_sq hk
    rw [Finset.mem_Icc]
    have hN : N ≤ |N| := le_abs_self N
    have hM : |N| + 3 ≤ M := by omega
    exact abs_le.mp (by linarith)
  have hR : ∀ k : ℤ,
      (n - 2 * k) * (n - 2 * k - 1) + 2 * k ^ 2 = 2 * (N - (n + 1)) →
      k ∈ Finset.Icc (-M - 1) (M - 1) := by
    intro k hk
    have ⟨hkabs, _⟩ := bound_of_tri_add_sq hk
    rw [Finset.mem_Icc]
    have h1 : N - (n + 1) ≤ |N - (n + 1)| := le_abs_self _
    have h2 : |N - (n + 1)| + 3 ≤ M := by omega
    rw [abs_le] at hkabs
    constructor <;> linarith
  rw [dSum_eq_sum_of_subset (n + 3) N (Finset.Icc (-M) M) hL,
    dSum_eq_sum_of_subset n (N - (n + 1)) (Finset.Icc (-M - 1) (M - 1)) hR]
  refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro a _ b _ hab
    omega
  · intro k hk
    refine ⟨k + 1, ?_, by ring⟩
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k _
    have hcond : ((n + 3 - 2 * k) * (n + 3 - 2 * k - 1) + 2 * k ^ 2 = 2 * N) ↔
        ((n - 2 * (k - 1)) * (n - 2 * (k - 1) - 1) + 2 * (k - 1) ^ 2 = 2 * (N - (n + 1))) := by
      constructor <;> intro h <;> linarith
    have hsign : (Int.negOnePow (n + 3 - k) : ℤ) = (Int.negOnePow (n - (k - 1)) : ℤ) := by
      rw [show n + 3 - k = (n - (k - 1)) + 2 by ring, Int.negOnePow_add, Units.val_mul]
      simp [show Int.negOnePow 2 = 1 from rfl]
    simp only [hcond, hsign]

private lemma dSum_neg (n N : ℤ) : dSum (-n) N = -dSum (n + 1) N := by
  let M : ℤ := |N| + 2
  have hL : ∀ k : ℤ,
      (-n - 2 * k) * (-n - 2 * k - 1) + 2 * k ^ 2 = 2 * N → k ∈ Finset.Icc (-M) M := by
    intro k hk
    have ⟨hkabs, _⟩ := bound_of_tri_add_sq hk
    rw [Finset.mem_Icc]
    have : N ≤ |N| := le_abs_self N
    rw [abs_le] at hkabs
    constructor <;> linarith
  have hR : ∀ k : ℤ,
      (n + 1 - 2 * k) * (n + 1 - 2 * k - 1) + 2 * k ^ 2 = 2 * N → k ∈ Finset.Icc (-M) M := by
    intro k hk
    have ⟨hkabs, _⟩ := bound_of_tri_add_sq hk
    rw [Finset.mem_Icc]
    have : N ≤ |N| := le_abs_self N
    rw [abs_le] at hkabs
    constructor <;> linarith
  rw [dSum_eq_sum_of_subset (-n) N (Finset.Icc (-M) M) hL,
    dSum_eq_sum_of_subset (n + 1) N (Finset.Icc (-M) M) hR, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro a _ b _ hab
    omega
  · intro k hk
    refine ⟨-k, ?_, by ring⟩
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k _
    have hcond : ((-n - 2 * k) * (-n - 2 * k - 1) + 2 * k ^ 2 = 2 * N) ↔
        ((n + 1 - 2 * -k) * (n + 1 - 2 * -k - 1) + 2 * (-k) ^ 2 = 2 * N) := by
      constructor <;> intro h <;> linarith
    have hsign : (Int.negOnePow (-n - k) : ℤ) = -(Int.negOnePow (n + 1 - -k) : ℤ) := by
      rw [show -n - k = -(n + 1 - -k) + 1 by ring, Int.negOnePow_add, Int.negOnePow_neg,
        Units.val_mul]
      simp
    simp only [hcond, hsign]
    split_ifs <;> ring

private lemma dSum_two (N : ℤ) : dSum 2 N = 0 := by
  have h1 : dSum 2 N = dSum (-1) N := by
    have := dSum_shift (-1) N
    simpa using this
  have h2 : dSum (-1) N = -dSum 2 N := by
    have := dSum_neg 1 N
    simpa using this
  omega

private lemma dSum_one (N : ℤ) : dSum 1 N = -dSum 0 N := by
  have h := dSum_neg 0 N
  simp only [neg_zero, zero_add] at h
  omega

private lemma dSum_three_mul_add (r m N : ℤ) :
    dSum (3 * m + r) N = dSum r (N - (m * (3 * m + 2 * r - 1)) / 2) := by
  induction m using Int.induction_on generalizing N with
  | zero => simp
  | succ k ih =>
    have hshift := dSum_shift (3 * (k : ℤ) + r) N
    rw [show (3 * (k : ℤ) + r) + 3 = 3 * ((k : ℤ) + 1) + r by ring] at hshift
    rw [hshift, ih]
    congr 1
    have heven1 : 2 ∣ (k : ℤ) * (3 * (k : ℤ) + 2 * r - 1) := by
      rcases Int.even_or_odd (k : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (3 * (k : ℤ) + 2 * r - 1), by rw [ht]; ring⟩
      · exact ⟨(k : ℤ) * (3 * t + r + 1), by rw [ht]; ring⟩
    have heven2 : 2 ∣ ((k : ℤ) + 1) * (3 * ((k : ℤ) + 1) + 2 * r - 1) := by
      rcases Int.even_or_odd ((k : ℤ) + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (3 * ((k : ℤ) + 1) + 2 * r - 1), by rw [ht]; ring⟩
      · exact ⟨((k : ℤ) + 1) * (3 * t + r + 1), by rw [ht]; ring⟩
    obtain ⟨a, ha⟩ := heven1
    obtain ⟨b, hb⟩ := heven2
    rw [ha, hb]
    have hab : 2 * b = 2 * a + 2 * (3 * (k : ℤ) + r + 1) := by linarith
    omega
  | pred k ih =>
    have hshift := dSum_shift (3 * (-(k : ℤ) - 1) + r) (N + (3 * (-(k : ℤ) - 1) + r + 1))
    rw [show 3 * (-(k : ℤ) - 1) + r + 3 = 3 * (-(k : ℤ)) + r by ring,
      show N + (3 * (-(k : ℤ) - 1) + r + 1) - (3 * (-(k : ℤ) - 1) + r + 1) = N by ring] at hshift
    rw [← hshift, ih]
    congr 1
    have heven1 : 2 ∣ (-(k : ℤ)) * (3 * (-(k : ℤ)) + 2 * r - 1) := by
      rcases Int.even_or_odd (-(k : ℤ)) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (3 * (-(k : ℤ)) + 2 * r - 1), by rw [ht]; ring⟩
      · exact ⟨(-(k : ℤ)) * (3 * t + r + 1), by rw [ht]; ring⟩
    have heven2 : 2 ∣ (-(k : ℤ) - 1) * (3 * (-(k : ℤ) - 1) + 2 * r - 1) := by
      rcases Int.even_or_odd (-(k : ℤ) - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (3 * (-(k : ℤ) - 1) + 2 * r - 1), by rw [ht]; ring⟩
      · exact ⟨(-(k : ℤ) - 1) * (3 * t + r + 1), by rw [ht]; ring⟩
    obtain ⟨a, ha⟩ := heven1
    obtain ⟨b, hb⟩ := heven2
    rw [ha, hb]
    have hab : 2 * a = 2 * b + 2 * (3 * (-(k : ℤ) - 1) + r + 1) := by linarith
    omega

private lemma dSum_zero_eq_coeff_f2 (N : ℕ) :
    dSum 0 (N : ℤ) = coeff N (qEulerProduct 2) := by
  rw [qEulerProduct_eq_expand 2 two_ne_zero]
  by_cases h2 : 2 ∣ N
  · obtain ⟨M, rfl⟩ := h2
    rw [coeff_expand_mul]
    by_cases hp : M ∈ Set.range pentagonal
    · obtain ⟨j, hj⟩ := hp
      rw [← hj, coeff_pentagonalSeries_pentagonal]
      have hj2 : (j * (3 * j - 1) : ℤ) = 2 * (pentagonal j : ℤ) := by
        simpa [mul_comm] using (two_mul_natCast_pentagonal j).symm
      have hsol : ∀ k : ℤ,
          (0 - 2 * k) * (0 - 2 * k - 1) + 2 * k ^ 2 = 2 * ((2 * pentagonal j : ℕ) : ℤ) ↔
          k = -j := by
        intro k
        constructor
        · intro hk
          have h1 : k * (3 * k + 1) = j * (3 * j - 1) := by push_cast at hk; linarith
          have h2 : (k + j) * (3 * k - 3 * j + 1) = 0 := by linarith
          rcases mul_eq_zero.mp h2 with hkj | hkj
          · linarith
          · omega
        · rintro rfl
          push_cast
          linarith
      rw [dSum_eq_sum_of_subset 0 ((2 * pentagonal j : ℕ) : ℤ) {-j}
        (fun k hk => Finset.mem_singleton.mpr ((hsol k).mp hk))]
      rw [Finset.sum_singleton, ite_eq_left ((hsol (-j)).mpr rfl), sub_neg_eq_add, zero_add]
      rfl
    · rw [coeff_pentagonalSeries_eq_zero _ hp]
      rw [dSum_eq_sum_of_subset 0 ((2 * M : ℕ) : ℤ) ∅]
      · simp
      · intro k hk
        exfalso
        apply hp
        refine ⟨-k, ?_⟩
        have h1 : 2 * (pentagonal (-k) : ℤ) = (-k) * (3 * (-k) - 1) :=
          two_mul_natCast_pentagonal (-k)
        have h2 : (pentagonal (-k) : ℤ) = (M : ℤ) := by push_cast at hk; linarith
        exact_mod_cast h2
  · rw [coeff_expand_of_not_dvd _ _ _ h2]
    rw [dSum_eq_sum_of_subset 0 (N : ℤ) ∅]
    · simp
    · intro k hk
      exfalso
      have heven : 2 ∣ (k * (3 * k + 1)) := by
        rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (3 * k + 1), by rw [ht]; ring⟩
        · exact ⟨k * (3 * t + 2), by rw [ht]; ring⟩
      obtain ⟨t, ht⟩ := heven
      have hN : (N : ℤ) = 2 * t := by linarith
      have ht0 : 0 ≤ t := by omega
      exact h2 ⟨t.toNat, by omega⟩

private lemma coeff_jacobiCubeSeries_eq_triSum (r : ℕ) :
    coeff r jacobiCubeSeries =
      -∑ m ∈ Finset.Icc (-(r : ℤ) - 1) ((r : ℤ) + 1),
        if m * (m - 1) = 2 * (r : ℤ) then (Int.negOnePow m : ℤ) * m else 0 := by
  by_cases h : ∃ t : ℕ, (t + 1).choose 2 = r
  · obtain ⟨t, rfl⟩ := h
    rw [coeff_jacobiCubeSeries_triangle]
    have ht2 : 2 * ((t + 1).choose 2 : ℤ) = ((t : ℤ) + 1) * (t : ℤ) := by
      have := Nat.choose_two_right (t + 1)
      have h2 : 2 * (t + 1).choose 2 = (t + 1) * t := by
        rw [this, Nat.add_sub_cancel]
        exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (t + 1)))
      exact_mod_cast h2
    have hsol : ∀ m : ℤ, m * (m - 1) = 2 * ((t + 1).choose 2 : ℤ) ↔
        m = (t : ℤ) + 1 ∨ m = -(t : ℤ) := by
      intro m
      rw [ht2]
      constructor
      · intro hm
        have hfac : (m - ((t : ℤ) + 1)) * (m + (t : ℤ)) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; linarith
        · right; linarith
      · rintro (rfl | rfl) <;> ring
    have hpair : ({((t : ℤ) + 1), -(t : ℤ)} : Finset ℤ) ⊆
        Finset.Icc (-((t + 1).choose 2 : ℤ) - 1) (((t + 1).choose 2 : ℤ) + 1) := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Icc]
      constructor <;> constructor <;> nlinarith
    rw [← Finset.sum_subset hpair]
    · have hne : ((t : ℤ) + 1) ≠ -(t : ℤ) := by omega
      rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton,
        ite_eq_left ((hsol _).mpr (Or.inl rfl)), ite_eq_left ((hsol _).mpr (Or.inr rfl))]
      have hp1 : (Int.negOnePow ((t : ℤ) + 1) : ℤ) = -((-1 : ℤ) ^ t) := by
        rw [Int.negOnePow_add, Units.val_mul, coe_negOnePow_nat]
        simp
      have hp2 : (Int.negOnePow (-(t : ℤ)) : ℤ) = (-1 : ℤ) ^ t := by
        rw [Int.negOnePow_neg, coe_negOnePow_nat]
      rw [hp1, hp2]
      ring
    · intro m _ hm
      refine ite_eq_right fun he => hm ?_
      simpa using (hsol m).mp he
  · push Not at h
    rw [coeff_jacobiCubeSeries_eq_zero h]
    symm
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun m _ => ite_eq_right fun hm => ?_
    rcases le_or_gt m 0 with hm0 | hm0
    · refine h (-m).toNat ?_
      have h2 : 2 * ((-m).toNat + 1).choose 2 = ((-m).toNat + 1) * (-m).toNat := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self ((-m).toNat + 1)))
      have hcast : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have h2z : (2 * ((-m).toNat + 1).choose 2 : ℤ) = 2 * (r : ℤ) := by
        have h2' : (2 * ((-m).toNat + 1).choose 2 : ℤ) =
            (((-m).toNat : ℤ) + 1) * ((-m).toNat : ℤ) := by exact_mod_cast h2
        rw [h2', hcast]
        linarith
      omega
    · refine h (m - 1).toNat ?_
      have h2 : 2 * ((m - 1).toNat + 1).choose 2 = ((m - 1).toNat + 1) * (m - 1).toNat := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self ((m - 1).toNat + 1)))
      have hcast : ((m - 1).toNat : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
      have h2z : (2 * ((m - 1).toNat + 1).choose 2 : ℤ) = 2 * (r : ℤ) := by
        have h2' : (2 * ((m - 1).toNat + 1).choose 2 : ℤ) =
            (((m - 1).toNat : ℤ) + 1) * ((m - 1).toNat : ℤ) := by exact_mod_cast h2
        rw [h2', hcast]
        linarith
      omega

private lemma coeff_jacobiCube_mul_theta (N : ℕ) :
    coeff N (jacobiCubeSeries *
        boundedBilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m.natAbs)) =
      -∑ n ∈ Finset.Icc (-(3 * (N : ℤ) + 3)) (3 * (N : ℤ) + 3), n * dSum n (N : ℤ) := by
  let I := Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)
  let W := ∑ m ∈ I, ∑ k ∈ I,
    if m * (m - 1) + 2 * k ^ 2 = 2 * (N : ℤ) then
      (Int.negOnePow (m + k) : ℤ) * (m + 2 * k)
    else 0
  have hLHS : coeff N (jacobiCubeSeries *
      boundedBilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m.natAbs)) = -W := by
    have hsplit : W =
        (∑ m ∈ I, ∑ k ∈ I,
          if m * (m - 1) + 2 * k ^ 2 = 2 * (N : ℤ) then
            (Int.negOnePow (m + k) : ℤ) * m else 0) +
        2 * (∑ m ∈ I, ∑ k ∈ I,
          if m * (m - 1) + 2 * k ^ 2 = 2 * (N : ℤ) then
            (Int.negOnePow (m + k) : ℤ) * k else 0) := by
      simp only [W, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    have hzero : (∑ m ∈ I, ∑ k ∈ I,
        if m * (m - 1) + 2 * k ^ 2 = 2 * (N : ℤ) then
          (Int.negOnePow (m + k) : ℤ) * k else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hneg : (∑ k ∈ I,
          if m * (m - 1) + 2 * k ^ 2 = 2 * (N : ℤ) then
            (Int.negOnePow (m + k) : ℤ) * k else 0) =
          -(∑ k ∈ I,
          if m * (m - 1) + 2 * k ^ 2 = 2 * (N : ℤ) then
            (Int.negOnePow (m + k) : ℤ) * k else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [I, Finset.mem_Icc] at hk ⊢; omega
        · intro a _ b _ hab; omega
        · intro k hk; exact ⟨-k, by simp only [I, Finset.mem_Icc] at hk ⊢; omega, by ring⟩
        · intro k _
          have hsign : (Int.negOnePow (m + -k) : ℤ) = (Int.negOnePow (m + k) : ℤ) := by
            conv_rhs =>
              rw [show m + k = 2 * k + (m + -k) by ring, Int.negOnePow_add,
                Int.negOnePow_even _ (even_two_mul k), one_mul]
          simp only [neg_sq, hsign]
          split_ifs <;> ring
      omega
    rw [hsplit, hzero, mul_zero, add_zero]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [coeff_jacobiCubeSeries_eq_triSum, coeff_boundedBilateralSeries, neg_mul,
      Finset.sum_neg_distrib]
    congr 1
    have hinner : ∀ r ∈ Finset.range (N + 1),
        (∑ m ∈ Finset.Icc (-(r : ℤ) - 1) ((r : ℤ) + 1),
          if m * (m - 1) = 2 * (r : ℤ) then (Int.negOnePow m : ℤ) * m else 0) *
        (∑ k ∈ Finset.Icc (-((N - r : ℕ) : ℤ) - 1) (((N - r : ℕ) : ℤ) + 1),
          if k ^ 2 = ((N - r : ℕ) : ℤ) then (-1 : ℤ) ^ k.natAbs else 0) =
        ∑ m ∈ I, ∑ k ∈ I,
          if m * (m - 1) = 2 * (r : ℤ) ∧ k ^ 2 = ((N - r : ℕ) : ℤ) then
            (Int.negOnePow (m + k) : ℤ) * m else 0 := by
      intro r hr
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsubm : Finset.Icc (-(r : ℤ) - 1) ((r : ℤ) + 1) ⊆ I :=
        Finset.Icc_subset_Icc (by omega) (by omega)
      have hsubk : Finset.Icc (-((N - r : ℕ) : ℤ) - 1) (((N - r : ℕ) : ℤ) + 1) ⊆ I :=
        Finset.Icc_subset_Icc (by omega) (by omega)
      rw [Finset.sum_subset hsubm, Finset.sum_subset hsubk]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpow : (Int.negOnePow (m + k) : ℤ) =
            (Int.negOnePow m : ℤ) * (-1 : ℤ) ^ k.natAbs := by
          rw [Int.negOnePow_add, Units.val_mul, coe_negOnePow_eq_pow_natAbs k]
        by_cases hm : m * (m - 1) = 2 * (r : ℤ)
        · by_cases hk : k ^ 2 = ((N - r : ℕ) : ℤ)
          · rw [ite_eq_left hm, ite_eq_left hk, ite_eq_left ⟨hm, hk⟩, hpow]; ring
          · rw [ite_eq_left hm, ite_eq_right hk, ite_eq_right (fun h => hk h.2), mul_zero]
        · rw [ite_eq_right hm, zero_mul, ite_eq_right (fun h => hm h.1)]
      · intro k _ hk
        refine ite_eq_right fun he => hk ?_
        rw [Finset.mem_Icc]
        constructor <;> nlinarith
      · intro m _ hm
        refine ite_eq_right fun he => hm ?_
        rw [Finset.mem_Icc]
        constructor <;> nlinarith
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases he : m * (m - 1) + 2 * k ^ 2 = 2 * (N : ℤ)
    · have hk2 : k ^ 2 ≤ (N : ℤ) := by nlinarith [int_mul_pred_nonneg m]
      have hr0 : 0 ≤ (N : ℤ) - k ^ 2 := by linarith
      let r0 : ℕ := ((N : ℤ) - k ^ 2).toNat
      have hr0_cast : (r0 : ℤ) = (N : ℤ) - k ^ 2 := Int.toNat_of_nonneg hr0
      have hr0_le : r0 ≤ N := by nlinarith [sq_nonneg k]
      rw [ite_eq_left he, Finset.sum_eq_single r0]
      · rw [ite_eq_left]
        exact ⟨by linarith, by omega⟩
      · intro r hr hne
        refine ite_eq_right fun ⟨_, hk⟩ => hne ?_
        have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        omega
      · intro hmem
        exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hr0_le))).elim
    · rw [ite_eq_right he]
      refine Finset.sum_eq_zero fun r hr => ite_eq_right fun ⟨hm, hk⟩ => he ?_
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      omega
  have hRHS : W = ∑ n ∈ Finset.Icc (-(3 * (N : ℤ) + 3)) (3 * (N : ℤ) + 3),
      n * dSum n (N : ℤ) := by
    simp only [dSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : W = ∑ k ∈ I, ∑ m ∈ I,
        if m * (m - 1) + 2 * k ^ 2 = 2 * (N : ℤ) then
          (Int.negOnePow (m + k) : ℤ) * (m + 2 * k) else 0 := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun k hk => ?_
    let J := Finset.Icc (-(3 * (N : ℤ) + 3)) (3 * (N : ℤ) + 3)
    have hsub : (I.image (fun m => m + 2 * k)) ⊆ J := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
      simp only [I, J, Finset.mem_Icc] at hk hm ⊢
      constructor <;> omega
    have h1 : (∑ m ∈ I,
        if m * (m - 1) + 2 * k ^ 2 = 2 * (N : ℤ) then
          (Int.negOnePow (m + k) : ℤ) * (m + 2 * k) else 0) =
        ∑ n ∈ I.image (fun m => m + 2 * k),
          n * (if (n - 2 * k) * (n - 2 * k - 1) + 2 * k ^ 2 = 2 * (N : ℤ) then
            (Int.negOnePow (n - k) : ℤ) else 0) := by
      refine Finset.sum_bij (fun m _ => m + 2 * k) ?_ ?_ ?_ ?_
      · intro m hm; exact Finset.mem_image_of_mem _ hm
      · intro a _ b _ hab; omega
      · intro n hn
        obtain ⟨m, hm, hmn⟩ := Finset.mem_image.mp hn
        exact ⟨m, hm, hmn⟩
      · intro m _
        have h1' : m + 2 * k - 2 * k = m := by ring
        have h2' : m + 2 * k - k = m + k := by ring
        rw [h1', h2']
        split_ifs <;> ring
    rw [h1]
    refine Finset.sum_subset hsub fun n _ hn => ?_
    refine mul_eq_zero_of_right _ (ite_eq_right fun he => hn ?_)
    have ⟨_, hmabs⟩ := bound_of_tri_add_sq he
    refine Finset.mem_image.mpr ⟨n - 2 * k, ?_, by ring⟩
    simp only [I, Finset.mem_Icc]
    rw [abs_le] at hmabs
    exact ⟨by linarith, by linarith⟩
  rw [hLHS, hRHS]

private lemma coeff_f2_mul_fifthSeries (N : ℕ) :
    coeff N (qEulerProduct 2 * boundedBilateralSeries
        (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1)) =
      -∑ n ∈ Finset.Icc (-(3 * (N : ℤ) + 3)) (3 * (N : ℤ) + 3), n * dSum n (N : ℤ) := by
  let M : ℤ := (N : ℤ) + 2
  have hbound : ∀ n : ℤ, n * dSum n (N : ℤ) ≠ 0 →
      n ∈ Finset.Icc (-(3 * (N : ℤ) + 3)) (3 * (N : ℤ) + 3) := by
    intro n hn
    by_contra hmem
    apply hn
    refine mul_eq_zero_of_right _ ?_
    rw [dSum_eq_sum_of_subset n (N : ℤ) ∅]
    · simp
    · intro k hk
      exfalso
      apply hmem
      have ⟨hkabs, hmabs⟩ := bound_of_tri_add_sq hk
      rw [Finset.mem_Icc]
      rw [abs_le] at hkabs hmabs
      constructor <;> linarith
  have hRHS_ext : (∑ n ∈ Finset.Icc (-(3 * (N : ℤ) + 3)) (3 * (N : ℤ) + 3), n * dSum n (N : ℤ)) =
      ∑ m ∈ Finset.Icc (-M) M,
        ((3 * m) * dSum (3 * m) (N : ℤ) +
          (3 * m + 1) * dSum (3 * m + 1) (N : ℤ) +
          (3 * m + 2) * dSum (3 * m + 2) (N : ℤ)) := by
    have hbig : Finset.Icc (-(3 * (N : ℤ) + 3)) (3 * (N : ℤ) + 3) ⊆
        Finset.Icc (-3 * M) (3 * M + 2) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    rw [Finset.sum_subset hbig fun n _ hn => by
      by_contra hne; exact hn (hbound n hne)]
    let S3 := (Finset.Icc (-M) M) ×ˢ ({0, 1, 2} : Finset ℤ)
    have hbij : (∑ n ∈ Finset.Icc (-3 * M) (3 * M + 2), n * dSum n (N : ℤ)) =
        ∑ p ∈ S3, (3 * p.1 + p.2) * dSum (3 * p.1 + p.2) (N : ℤ) := by
      symm
      refine Finset.sum_bij (fun p _ => 3 * p.1 + p.2) ?_ ?_ ?_ ?_
      · intro ⟨m, r⟩ hp
        simp only [S3, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton] at hp
        rw [Finset.mem_Icc]
        omega
      · intro ⟨m1, r1⟩ hp1 ⟨m2, r2⟩ hp2 heq
        simp only [S3, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton] at hp1 hp2
        ext <;> omega
      · intro n hn
        rw [Finset.mem_Icc] at hn
        refine ⟨(n / 3, n % 3), ?_, by omega⟩
        simp only [S3, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [add_assoc]
  rw [hRHS_ext]
  have hmod : ∀ m : ℤ,
      (3 * m) * dSum (3 * m) (N : ℤ) +
        (3 * m + 1) * dSum (3 * m + 1) (N : ℤ) +
        (3 * m + 2) * dSum (3 * m + 2) (N : ℤ) =
      (3 * m) * dSum 0 ((N : ℤ) - m * (3 * m - 1) / 2) -
        (3 * m + 1) * dSum 0 ((N : ℤ) - m * (3 * m + 1) / 2) := by
    intro m
    have h0 := dSum_three_mul_add 0 m (N : ℤ)
    have h1 := dSum_three_mul_add 1 m (N : ℤ)
    have h2 := dSum_three_mul_add 2 m (N : ℤ)
    simp only [add_zero, mul_zero] at h0
    rw [h0, h1, h2, dSum_one, dSum_two]
    have h1' : m * (3 * m + 2 * 1 - 1) = m * (3 * m + 1) := by ring
    rw [h1']
    ring
  simp_rw [hmod]
  rw [Finset.sum_sub_distrib, neg_sub]
  have hneg : (∑ m ∈ Finset.Icc (-M) M, (3 * m) * dSum 0 ((N : ℤ) - m * (3 * m - 1) / 2)) =
      -(∑ m ∈ Finset.Icc (-M) M, (3 * m) * dSum 0 ((N : ℤ) - m * (3 * m + 1) / 2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro a _ b _ hab; omega
    · intro m hm; exact ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; omega, by ring⟩
    · intro m _
      have heq : (-m) * (3 * (-m) + 1) = m * (3 * m - 1) := by ring
      rw [heq]
      ring
  rw [hneg, sub_neg_eq_add, ← Finset.sum_add_distrib]
  have hcomb : (∑ m ∈ Finset.Icc (-M) M,
      ((3 * m + 1) * dSum 0 ((N : ℤ) - m * (3 * m + 1) / 2) +
        (3 * m) * dSum 0 ((N : ℤ) - m * (3 * m + 1) / 2))) =
      ∑ m ∈ Finset.Icc (-M) M, (6 * m + 1) * dSum 0 ((N : ℤ) - m * (3 * m + 1) / 2) := by
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hcomb]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeff_boundedBilateralSeries, Finset.mul_sum]
  have hsub : ∀ r ∈ Finset.range (N + 1),
      (∑ m ∈ Finset.Icc (-((N - r : ℕ) : ℤ) - 1) (((N - r : ℕ) : ℤ) + 1),
        coeff r (qEulerProduct 2) *
          if m * (3 * m + 1) / 2 = ((N - r : ℕ) : ℤ) then 6 * m + 1 else 0) =
      ∑ m ∈ Finset.Icc (-M) M,
        if m * (3 * m + 1) / 2 = ((N - r : ℕ) : ℤ) then
          (6 * m + 1) * coeff r (qEulerProduct 2) else 0 := by
    intro r hr
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsubM : Finset.Icc (-((N - r : ℕ) : ℤ) - 1) (((N - r : ℕ) : ℤ) + 1) ⊆
        Finset.Icc (-M) M := Finset.Icc_subset_Icc (by omega) (by omega)
    rw [Finset.sum_subset hsubM]
    · refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    · intro m _ hm
      have hne : m * (3 * m + 1) / 2 ≠ ((N - r : ℕ) : ℤ) := by
        intro he
        apply hm
        rw [Finset.mem_Icc]
        have heven : 2 ∣ m * (3 * m + 1) := by
          rcases Int.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t * (3 * m + 1), by rw [ht]; ring⟩
          · exact ⟨m * (3 * t + 2), by rw [ht]; ring⟩
        obtain ⟨t, ht⟩ := heven
        have ht' : t = ((N - r : ℕ) : ℤ) := by omega
        constructor <;> nlinarith
      simp [hne]
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have heven : 2 ∣ m * (3 * m + 1) := by
    rcases Int.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (3 * m + 1), by rw [ht]; ring⟩
    · exact ⟨m * (3 * t + 2), by rw [ht]; ring⟩
  have hnonneg : 0 ≤ m * (3 * m + 1) / 2 := by
    obtain ⟨t, ht⟩ := heven
    have : 0 ≤ m * (3 * m + 1) := by
      rcases lt_trichotomy m 0 with hm | rfl | hm
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · simp
      · exact mul_nonneg (by omega) (by omega)
    omega
  by_cases hle : m * (3 * m + 1) / 2 ≤ (N : ℤ)
  · let r0 : ℕ := ((N : ℤ) - m * (3 * m + 1) / 2).toNat
    have hr0_cast : (r0 : ℤ) = (N : ℤ) - m * (3 * m + 1) / 2 := Int.toNat_of_nonneg (by omega)
    have hr0_le : r0 ≤ N := by
      have : (r0 : ℤ) ≤ (N : ℤ) := by linarith
      exact_mod_cast this
    rw [Finset.sum_eq_single r0]
    · rw [ite_eq_left (by omega), ← hr0_cast, dSum_zero_eq_coeff_f2]
    · intro r hr hne
      refine ite_eq_right fun he => hne ?_
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      omega
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hr0_le))).elim
  · rw [dSum_eq_zero_of_neg 0 _ (by omega), mul_zero]
    refine Finset.sum_eq_zero fun r hr => ite_eq_right fun he => hle ?_
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    omega

end FifthPowerIdentity

/--
**A fifth-power Euler product identity.** Write $f_k = \prod_{i \ge 1} (1 - q^{ki})$ for the
Euler products, as integer power series in $q$. Then
$$f_1^5 = f_2^2 \sum_{m \in \mathbb{Z}} (6m + 1)\, q^{m(3m+1)/2}.$$
This is the identity $f_1^5 / f_2^2 = \sum_{m \in \mathbb{Z}} (6m + 1)\, q^{m(3m+1)/2}$ with the
denominator cleared. The coefficient of $q^n$ in the sum is computed over the integers $m$ with
$|m| \le n + 1$, which include every solution of $m(3m+1)/2 = n$.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Lemma 3, equation
f15/f22.
-/
public theorem qEulerProduct_fifth_power_identity :
    qEulerProduct 1 ^ 5 = qEulerProduct 2 ^ 2 * boundedBilateralSeries
      (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1) := by
  have hJθ : jacobiCubeSeries *
      boundedBilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m.natAbs) =
      qEulerProduct 2 * boundedBilateralSeries
        (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1) := by
    ext N
    rw [coeff_jacobiCube_mul_theta, coeff_f2_mul_fifthSeries]
  have h1 : qEulerProduct 1 ^ 3 = jacobiCubeSeries := by
    rw [qEulerProduct_one, pentagonalSeries_pow_three]
  have h2 := qEulerProduct_square_theta_identity.1
  calc
    qEulerProduct 1 ^ 5 = qEulerProduct 1 ^ 3 * qEulerProduct 1 ^ 2 := by ring
    _ = jacobiCubeSeries * (qEulerProduct 2 *
          boundedBilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m.natAbs)) := by
      rw [h1, h2]
    _ = qEulerProduct 2 * (jacobiCubeSeries *
          boundedBilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m.natAbs)) := by ring
    _ = qEulerProduct 2 * (qEulerProduct 2 * boundedBilateralSeries
          (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1)) := by rw [hJθ]
    _ = qEulerProduct 2 ^ 2 * boundedBilateralSeries
          (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1) := by ring

/-! ### Theorem 2, Theorem 1, and Corollary 2: Congruences for `T_2` -/

section TripleTwoCongruences

private theorem qEulerProduct_one_mul_twoRegularSeries' :
    qEulerProduct 1 * lRegularPartitionSeries ℤ 2 = qEulerProduct 2 := by
  have heq : lRegularPartitionSeries ℤ 2 =
      mk fun n => ((Nat.Partition.restricted n (¬ 2 ∣ ·)).card : ℤ) := by
    ext n
    rw [coeff_lRegularPartitionSeries, coeff_mk]
    rfl
  have hparts : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (i + 1)) (lRegularPartitionSeries ℤ 2) := by
    rw [heq]
    simpa only [Nat.Partition.card_restricted_eq_card_countRestricted _ (by decide : 0 < 2),
      Finset.sum_range_succ, Finset.sum_range_zero, mul_zero, mul_one, pow_zero, pow_one,
      zero_add] using (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2)
        (by decide))
  have hprod := (WithPiTopology.hasProd_one_sub_X_pow ℤ).mul hparts
  rw [qEulerProduct_one, qEulerProduct]
  refine (hprod.congr_fun fun i => ?_).tprod_eq.symm
  rw [mul_comm 2 (i + 1), pow_mul]
  ring

private theorem isUnit_qEulerProduct_zmod8 (k : ℕ) (hk : 1 ≤ k) :
    IsUnit (map (Int.castRingHom (ZMod 8)) (qEulerProduct k)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, coeff_map,
    coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct hk, map_one]
  exact isUnit_one

private theorem qEulerProduct_pow8_mod8 (l : ℕ) (hl : 0 < l) :
    map (Int.castRingHom (ZMod 8)) (qEulerProduct l ^ 8) =
      map (Int.castRingHom (ZMod 8)) (qEulerProduct (2 * l) ^ 4) := by
  ext n
  simp only [coeff_map, Int.coe_castRingHom]
  have h := qEulerProduct_iterated_primePower_congruence 2 3 l 1 1 Nat.prime_two hl
    (by decide) (by decide) (by decide) n
  rw [mul_comm 2 l]
  exact (ZMod.intCast_eq_intCast_iff _ _ 8).mpr (by simpa using h)

private theorem tripleTwo_series_mod8_sq :
    map (Int.castRingHom (ZMod 8)) (lRegularPartitionSeries ℤ 2 ^ 3) =
      map (Int.castRingHom (ZMod 8))
        (rescale (-1) jacobiCubeSeries *
          (1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n))) := by
  let φ := map (Int.castRingHom (ZMod 8))
  change φ (lRegularPartitionSeries ℤ 2 ^ 3) = _
  have hS : qEulerProduct 1 ^ 3 * lRegularPartitionSeries ℤ 2 ^ 3 = qEulerProduct 2 ^ 3 := by
    rw [← mul_pow, qEulerProduct_one_mul_twoRegularSeries']
  have hL4 : rescale (-1) (qEulerProduct 1) ^ 3 * qEulerProduct 1 ^ 3 * qEulerProduct 4 ^ 3 =
      qEulerProduct 2 ^ 9 := by
    have h := congrArg (· ^ 3) rescale_neg_one_qEulerProduct_identity
    simpa [mul_pow, ← pow_mul] using h
  have hJ : rescale (-1) (qEulerProduct 1) ^ 3 = rescale (-1) jacobiCubeSeries := by
    rw [← map_pow, qEulerProduct_one, pentagonalSeries_pow_three]
  have h8 : φ (qEulerProduct 2 ^ 8) = φ (qEulerProduct 4 ^ 4) := by
    simpa using qEulerProduct_pow8_mod8 2 (by decide)
  have hu1 : IsUnit (φ (qEulerProduct 1 ^ 3)) := by
    rw [map_pow]; exact (isUnit_qEulerProduct_zmod8 1 (by decide)).pow 3
  have hu2 : IsUnit (φ (qEulerProduct 2 ^ 6)) := by
    rw [map_pow]; exact (isUnit_qEulerProduct_zmod8 2 (by decide)).pow 6
  have hu4 : IsUnit (φ (qEulerProduct 4)) := isUnit_qEulerProduct_zmod8 4 (by decide)
  apply ((hu1.mul hu2).mul hu4).mul_left_cancel
  calc
    φ (qEulerProduct 1 ^ 3) * φ (qEulerProduct 2 ^ 6) * φ (qEulerProduct 4) *
        φ (lRegularPartitionSeries ℤ 2 ^ 3)
      = φ (qEulerProduct 2 ^ 6) * φ (qEulerProduct 4) *
          φ (qEulerProduct 1 ^ 3 * lRegularPartitionSeries ℤ 2 ^ 3) := by rw [map_mul]; ring
    _ = φ (qEulerProduct 2 ^ 9) * φ (qEulerProduct 4) := by
      rw [hS, show φ (qEulerProduct 2 ^ 6) * φ (qEulerProduct 4) * φ (qEulerProduct 2 ^ 3) =
        (φ (qEulerProduct 2 ^ 6) * φ (qEulerProduct 2 ^ 3)) * φ (qEulerProduct 4) by ring,
        ← map_mul, show qEulerProduct 2 ^ 6 * qEulerProduct 2 ^ 3 = qEulerProduct 2 ^ 9 by ring]
    _ = φ (rescale (-1) (qEulerProduct 1) ^ 3) * φ (qEulerProduct 1 ^ 3) *
          φ (qEulerProduct 4 ^ 4) := by
      rw [← hL4, map_mul, map_mul]
      have h4 : φ (qEulerProduct 4 ^ 3) * φ (qEulerProduct 4) = φ (qEulerProduct 4 ^ 4) := by
        rw [← map_mul]; ring_nf
      rw [← h4]; ring
    _ = φ (rescale (-1) jacobiCubeSeries) * φ (qEulerProduct 1 ^ 3) *
          φ (qEulerProduct 2 ^ 8) := by rw [hJ, ← h8]
    _ = φ (qEulerProduct 1 ^ 3) * φ (qEulerProduct 2 ^ 6) *
          (φ (rescale (-1) jacobiCubeSeries) * φ (qEulerProduct 2 ^ 2)) := by
      have h28 : φ (qEulerProduct 2 ^ 8) = φ (qEulerProduct 2 ^ 6) * φ (qEulerProduct 2 ^ 2) := by
        rw [← map_mul]; ring_nf
      rw [h28]; ring
    _ = φ (qEulerProduct 1 ^ 3) * φ (qEulerProduct 2 ^ 6) * φ (qEulerProduct 4) *
          φ (rescale (-1) jacobiCubeSeries *
            (1 + 2 * positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n))) := by
      rw [qEulerProduct_two_square_identity, map_mul, map_mul]; ring

private theorem tripleTwo_series_mod8_fifth :
    map (Int.castRingHom (ZMod 8)) (lRegularPartitionSeries ℤ 2 ^ 3) =
      map (Int.castRingHom (ZMod 8))
        (qEulerProduct 2 * boundedBilateralSeries
          (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1)) := by
  let φ := map (Int.castRingHom (ZMod 8))
  change φ (lRegularPartitionSeries ℤ 2 ^ 3) = _
  have hS : qEulerProduct 1 ^ 3 * lRegularPartitionSeries ℤ 2 ^ 3 = qEulerProduct 2 ^ 3 := by
    rw [← mul_pow, qEulerProduct_one_mul_twoRegularSeries']
  have h8 : φ (qEulerProduct 1 ^ 8) = φ (qEulerProduct 2 ^ 4) := by
    simpa using qEulerProduct_pow8_mod8 1 (by decide)
  have hu1 : IsUnit (φ (qEulerProduct 1 ^ 3)) := by
    rw [map_pow]; exact (isUnit_qEulerProduct_zmod8 1 (by decide)).pow 3
  have hu2 : IsUnit (φ (qEulerProduct 2 ^ 4)) := by
    rw [map_pow]; exact (isUnit_qEulerProduct_zmod8 2 (by decide)).pow 4
  apply (hu1.mul hu2).mul_left_cancel
  calc
    φ (qEulerProduct 1 ^ 3) * φ (qEulerProduct 2 ^ 4) * φ (lRegularPartitionSeries ℤ 2 ^ 3)
      = φ (qEulerProduct 2 ^ 4) * φ (qEulerProduct 1 ^ 3 * lRegularPartitionSeries ℤ 2 ^ 3) := by
        rw [map_mul]; ring
    _ = φ (qEulerProduct 2 ^ 4) * φ (qEulerProduct 2 ^ 3) := by rw [hS]
    _ = φ (qEulerProduct 1 ^ 8) * φ (qEulerProduct 2 ^ 3) := by rw [← h8]
    _ = φ (qEulerProduct 1 ^ 3) * φ (qEulerProduct 1 ^ 5) * φ (qEulerProduct 2 ^ 3) := by
      have h18 : φ (qEulerProduct 1 ^ 8) = φ (qEulerProduct 1 ^ 3) * φ (qEulerProduct 1 ^ 5) := by
        rw [← map_mul]; ring_nf
      rw [h18]
    _ = φ (qEulerProduct 1 ^ 3) * φ (qEulerProduct 2 ^ 4) *
          φ (qEulerProduct 2 * boundedBilateralSeries
            (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1)) := by
      rw [qEulerProduct_fifth_power_identity]
      simp only [map_mul, map_pow]
      ring

private theorem not_odd_val_sq_add_sq {p α : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 3)
    (a b : ℤ) (hdvd : (p : ℤ) ^ (2 * α + 1) ∣ a ^ 2 + b ^ 2) :
    (p : ℤ) ^ (2 * α + 2) ∣ a ^ 2 + b ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hstep : ∀ x y : ℤ, (p : ℤ) ∣ x ^ 2 + y ^ 2 → (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
    intro x y hxy
    have hmod : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
      have h0 : ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hxy
      simpa using h0
    by_cases hy : (p : ℤ) ∣ y
    · have hy0 : (y : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hy
      rw [hy0, zero_pow two_ne_zero, add_zero] at hmod
      have hx0 : (x : ZMod p) = 0 := eq_zero_of_pow_eq_zero hmod
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hx0, hy⟩
    · exfalso
      have hyne : (y : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hy
      have hsq : ((x : ZMod p) * (y : ZMod p)⁻¹) ^ 2 = -1 := by
        rw [mul_pow, inv_pow, eq_neg_iff_add_eq_zero]
        have : (x : ZMod p) ^ 2 * ((y : ZMod p) ^ 2)⁻¹ + 1 =
            ((x : ZMod p) ^ 2 + (y : ZMod p) ^ 2) * ((y : ZMod p) ^ 2)⁻¹ := by
          rw [add_mul, mul_inv_cancel₀ (pow_ne_zero 2 hyne)]
        rw [this, hmod, zero_mul]
      have hex : IsSquare (-1 : ZMod p) := ⟨(x : ZMod p) * (y : ZMod p)⁻¹, by rw [← pow_two, hsq]⟩
      rw [ZMod.exists_sq_eq_neg_one_iff] at hex
      omega
  induction α generalizing a b with
  | zero =>
    obtain ⟨ha, hb⟩ := hstep a b (by simpa using hdvd)
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' ^ 2 + b' ^ 2, by ring⟩
  | succ α ih =>
    have hp1 : (p : ℤ) ∣ a ^ 2 + b ^ 2 :=
      dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hdvd
    obtain ⟨ha, hb⟩ := hstep a b hp1
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    have hfac : ((p : ℤ) * a') ^ 2 + ((p : ℤ) * b') ^ 2 = (p : ℤ) ^ 2 * (a' ^ 2 + b' ^ 2) := by
      ring
    rw [hfac] at hdvd ⊢
    have hp2ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hdvd' : (p : ℤ) ^ (2 * α + 1) ∣ a' ^ 2 + b' ^ 2 := by
      rw [show 2 * (α + 1) + 1 = 2 + (2 * α + 1) by omega, pow_add] at hdvd
      exact (mul_dvd_mul_iff_left hp2ne).mp hdvd
    have hres := ih a' b' hdvd'
    rw [show 2 * (α + 1) + 2 = 2 + (2 * α + 2) by omega, pow_add]
    exact mul_dvd_mul_left ((p : ℤ) ^ 2) hres

private theorem not_odd_val_sq_add_two_sq {p α : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 5)
    (a b : ℤ) (hdvd : (p : ℤ) ^ (2 * α + 1) ∣ a ^ 2 + 2 * b ^ 2) :
    (p : ℤ) ^ (2 * α + 2) ∣ a ^ 2 + 2 * b ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hleg : legendreSym p (-2) = -1 := by
    rw [show (-2 : ℤ) = (-1) * 2 by ring, legendreSym.mul,
      legendreSym.at_neg_one hp2, legendreSym.at_two hp2]
    have hp4 : (p : ZMod 4) = 1 := by
      have : p % 4 = 1 := by omega
      rw [← Nat.div_add_mod p 4, this]
      push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      rw [h4, zero_mul, zero_add]
    have hp8z : (p : ZMod 8) = 5 := by
      rw [← Nat.div_add_mod p 8, hp8]
      push_cast
      have h8 : (8 : ZMod 8) = 0 := rfl
      rw [h8, zero_mul, zero_add]
    rw [hp4, hp8z]
    decide
  have hstep : ∀ x y : ℤ, (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 → (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
    intro x y hxy
    have hmod : (x : ZMod p) ^ 2 + 2 * (y : ZMod p) ^ 2 = 0 := by
      have h0 : ((x ^ 2 + 2 * y ^ 2 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hxy
      simpa using h0
    by_cases hy : (p : ℤ) ∣ y
    · have hy0 : (y : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hy
      rw [hy0, zero_pow two_ne_zero, mul_zero, add_zero] at hmod
      have hx0 : (x : ZMod p) = 0 := eq_zero_of_pow_eq_zero hmod
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hx0, hy⟩
    · exfalso
      have hyne : (y : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hy
      have hsq : IsSquare ((-2 : ℤ) : ZMod p) := by
        refine ⟨(x : ZMod p) * (y : ZMod p)⁻¹, ?_⟩
        rw [← pow_two, mul_pow, inv_pow]
        have h1 : (x : ZMod p) ^ 2 = -2 * (y : ZMod p) ^ 2 := by
          rw [neg_mul, eq_neg_iff_add_eq_zero]
          exact hmod
        rw [h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hyne), mul_one]
        simp
      exact (legendreSym.eq_neg_one_iff p).mp hleg hsq
  induction α generalizing a b with
  | zero =>
    obtain ⟨ha, hb⟩ := hstep a b (by simpa using hdvd)
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' ^ 2 + 2 * b' ^ 2, by ring⟩
  | succ α ih =>
    have hp1 : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2 :=
      dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hdvd
    obtain ⟨ha, hb⟩ := hstep a b hp1
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    have hfac : ((p : ℤ) * a') ^ 2 + 2 * ((p : ℤ) * b') ^ 2 =
        (p : ℤ) ^ 2 * (a' ^ 2 + 2 * b' ^ 2) := by ring
    rw [hfac] at hdvd ⊢
    have hp2ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hdvd' : (p : ℤ) ^ (2 * α + 1) ∣ a' ^ 2 + 2 * b' ^ 2 := by
      rw [show 2 * (α + 1) + 1 = 2 + (2 * α + 1) by omega, pow_add] at hdvd
      exact (mul_dvd_mul_iff_left hp2ne).mp hdvd
    have hres := ih a' b' hdvd'
    rw [show 2 * (α + 1) + 2 = 2 + (2 * α + 2) by omega, pow_add]
    exact mul_dvd_mul_left ((p : ℤ) ^ 2) hres

private theorem odd_prime_pow_sub_one_dvd8 {p : ℕ} (hodd : p % 2 = 1) (α : ℕ) :
    8 ∣ p ^ (2 * α + 2) - 1 := by
  have hp2 : p ^ 2 % 8 = 1 := by
    have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases hr with h | h | h | h <;> simp [h]
  have hpow : p ^ (2 * α + 2) % 8 = 1 := by
    rw [show 2 * α + 2 = 2 * (α + 1) by omega, pow_mul, Nat.pow_mod, hp2]
    simp
  omega

private theorem eight_mul_index_add_one {p n α : ℕ} (hodd : p % 2 = 1) :
    8 * (p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) - 1) / 8) + 1 =
      p ^ (2 * α + 1) * (8 * n + p) := by
  have h8 := odd_prime_pow_sub_one_dvd8 hodd α
  have hpos : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ _ (by omega)
  have hmul := Nat.mul_div_cancel' h8
  calc
    8 * (p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) - 1) / 8) + 1
      = 8 * (p ^ (2 * α + 1) * n) + (8 * ((p ^ (2 * α + 2) - 1) / 8) + 1) := by ring
    _ = 8 * (p ^ (2 * α + 1) * n) + p ^ (2 * α + 2) := by omega
    _ = p ^ (2 * α + 1) * (8 * n + p) := by rw [pow_succ]; ring

private theorem tripleTwo_mod_three_of_not_dvd {i : ℕ} (hi : ¬ 3 ∣ i) :
    Nat.ModEq 3 (tripleRegularPartitionCount 2 i) 0 := by
  have hr : 1 ≤ i % 3 ∧ i % 3 ≤ 2 := by omega
  have hdiv : 3 * (i / 3) + i % 3 = i := Nat.div_add_mod i 3
  rw [tripleRegularPartitionCount, ← hdiv]
  simpa using kTupleRegularPartition_primePower_congruent 3 1 2 1 1 (i % 3) (i / 3)
    Nat.prime_three (by decide) (by decide) (by decide) (by decide) hr.1 hr.2

end TripleTwoCongruences

/--
**Congruences modulo 8 and 24 for triples of 2-regular partitions.** Let $T_2(n)$ be the
number of triples of $2$-regular partitions (partitions with no even part) whose sizes add up to
$n$. Let $p$ be a prime with $p \equiv 3$, $5$ or $7 \pmod 8$, and let $n$ and $\alpha$ be
natural numbers with $p \nmid n$. Then
$$T_2\left(p^{2\alpha+1} n + \frac{p^{2\alpha+2}-1}{8}\right) \equiv 0 \pmod 8,$$
and if moreover $3 \nmid n$, this value is also $\equiv 0 \pmod{24}$.

The division by $8$ is exact because $p$ is odd.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Theorem 2, equations
thm.p357mod8 and mod24.
-/
public theorem tripleTwo_primePower_mod_eight_and_twentyFour (p n α : ℕ)
    (hp : Nat.Prime p) (hres : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) (hpn : ¬ p ∣ n) :
    let index := p ^ (2 * α + 1) * n + (p ^ (2 * α + 2) - 1) / 8
    Nat.ModEq 8 (tripleRegularPartitionCount 2 index) 0 ∧
      (¬ 3 ∣ n → Nat.ModEq 24 (tripleRegularPartitionCount 2 index) 0) := by
  intro index
  have hodd : p % 2 = 1 := by omega
  have h8idx : 8 * index + 1 = p ^ (2 * α + 1) * (8 * n + p) :=
    eight_mul_index_add_one hodd
  have h8ndvd : ¬ p ∣ 8 * n + p := by
    intro h
    have h1 : p ∣ 8 * n := (Nat.dvd_add_left (dvd_refl p)).mp h
    rcases hp.dvd_mul.mp h1 with hp8 | hpn'
    · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hp8)
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
      omega
    · exact hpn hpn'
  have hndvd_pow : ¬ (p : ℤ) ^ (2 * α + 2) ∣ (8 * index + 1 : ℤ) := by
    intro hdvd
    apply h8ndvd
    have h1 : (p : ℤ) ^ (2 * α + 1) * (p : ℤ) ∣ (p : ℤ) ^ (2 * α + 1) * (8 * n + p : ℤ) := by
      have h8z : (8 * index + 1 : ℤ) = (p : ℤ) ^ (2 * α + 1) * (8 * n + p : ℤ) := by
        exact_mod_cast h8idx
      rw [← pow_succ, ← h8z]
      exact hdvd
    have hpne : (p : ℤ) ^ (2 * α + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have h2 : (p : ℤ) ∣ (8 * n + p : ℤ) := (mul_dvd_mul_iff_left hpne).mp h1
    exact_mod_cast h2
  have hdvd_pow : (p : ℤ) ^ (2 * α + 1) ∣ (8 * index + 1 : ℤ) := by
    refine ⟨(8 * n + p : ℤ), ?_⟩
    exact_mod_cast h8idx
  have hmod8 : Nat.ModEq 8 (tripleRegularPartitionCount 2 index) 0 := by
    rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff]
    have hcast : (tripleRegularPartitionCount 2 index : ZMod 8) =
        coeff index (map (Int.castRingHom (ZMod 8)) (lRegularPartitionSeries ℤ 2 ^ 3)) := by
      rw [coeff_map, coeff_lRegularPartitionSeries_pow, tripleRegularPartitionCount]
      simp only [Int.coe_castRingHom, Int.cast_natCast]
    rw [hcast]
    rcases hres with hp3 | hp5 | hp7
    · rw [tripleTwo_series_mod8_sq, coeff_map]
      suffices hzero : coeff index
          (rescale (-1) jacobiCubeSeries *
            (1 + 2 * positiveUnilateralSeries (fun k => 2 * k ^ 2) (fun k => (-1 : ℤ) ^ k))) = 0 by
        rw [hzero, map_zero]
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun r hr => ?_
      by_cases hj : coeff r (rescale (-1) jacobiCubeSeries) = 0
      · simp [hj]
      · suffices hθ : coeff (index - r)
            (1 + 2 * positiveUnilateralSeries (fun k => 2 * k ^ 2) (fun k => (-1 : ℤ) ^ k)) = 0 by
          simp [hθ]
        have hr_tri : ∃ t : ℕ, (t + 1).choose 2 = r := by
          by_contra hnone
          push Not at hnone
          apply hj
          rw [coeff_rescale, coeff_jacobiCubeSeries_eq_zero hnone, mul_zero]
        obtain ⟨t, rfl⟩ := hr_tri
        have htri2 : 2 * (t + 1).choose 2 = (t + 1) * t := by
          rw [Nat.choose_two_right, Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (t + 1)))
        have hrle : (t + 1).choose 2 ≤ index := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hno_sq : ∀ k : ℕ, 2 * k ^ 2 ≠ index - (t + 1).choose 2 := by
          intro k hk
          have heq : (8 * index + 1 : ℤ) = (2 * (t : ℤ) + 1) ^ 2 + (4 * (k : ℤ)) ^ 2 := by
            have hsum : (t + 1).choose 2 + 2 * k ^ 2 = index := by omega
            have h1 : 8 * index + 1 = 4 * (2 * (t + 1).choose 2) + 16 * k ^ 2 + 1 := by omega
            rw [htri2] at h1
            have h2 : (8 * index + 1 : ℤ) =
                4 * ((t + 1 : ℤ) * (t : ℤ)) + 16 * (k : ℤ) ^ 2 + 1 := by exact_mod_cast h1
            linarith
          have hdvd2 := not_odd_val_sq_add_sq hp (by omega) (2 * (t : ℤ) + 1) (4 * (k : ℤ))
            (heq ▸ hdvd_pow)
          exact hndvd_pow (heq ▸ hdvd2)
        have hpos_ne0 : index - (t + 1).choose 2 ≠ 0 := fun h0 => hno_sq 0 (by omega)
        simp only [map_add, coeff_one, coeff_ofNat_mul, coeff_positiveUnilateralSeries,
          ite_eq_right hpos_ne0, zero_add]
        have hsum0 : (∑ k ∈ Finset.Icc 1 (index - (t + 1).choose 2),
            if 2 * k ^ 2 = index - (t + 1).choose 2 then (-1 : ℤ) ^ k else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => ite_eq_right (hno_sq k)
        rw [hsum0, mul_zero]
    · rw [tripleTwo_series_mod8_fifth, coeff_map]
      suffices hzero : coeff index
          (qEulerProduct 2 * boundedBilateralSeries
            (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1)) = 0 by
        rw [hzero, map_zero]
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun r hr => ?_
      by_cases hf2 : coeff r (qEulerProduct 2) = 0
      · simp [hf2]
      · suffices hS : coeff (index - r)
            (boundedBilateralSeries (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1)) = 0 by
          simp [hS]
        rw [qEulerProduct_eq_expand 2 two_ne_zero] at hf2
        have h2r : 2 ∣ r := by
          by_contra hnd
          exact hf2 (coeff_expand_of_not_dvd _ _ _ hnd)
        obtain ⟨r', rfl⟩ := h2r
        rw [coeff_expand_mul] at hf2
        have hp_mem : r' ∈ Set.range pentagonal := by
          by_contra hnot
          exact hf2 (coeff_pentagonalSeries_eq_zero _ hnot)
        obtain ⟨k, hk⟩ := hp_mem
        have hrle : 2 * r' ≤ index := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [coeff_boundedBilateralSeries]
        refine Finset.sum_eq_zero fun m _ => ite_eq_right fun hm => ?_
        have heven : 2 ∣ m * (3 * m + 1) := by
          rcases Int.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t * (3 * m + 1), by rw [ht]; ring⟩
          · exact ⟨m * (3 * t + 2), by rw [ht]; ring⟩
        have hm2 : m * (3 * m + 1) = 2 * ((index - 2 * r' : ℕ) : ℤ) := by
          obtain ⟨t, ht⟩ := heven; omega
        have hk2 : 2 * (r' : ℤ) = k * (3 * k - 1) := by
          rw [← hk]; exact two_mul_natCast_pentagonal k
        have heq : 3 * (8 * index + 1 : ℤ) = (6 * m + 1) ^ 2 + 2 * (6 * k - 1) ^ 2 := by
          have hsub : ((index - 2 * r' : ℕ) : ℤ) = (index : ℤ) - 2 * (r' : ℤ) := by omega
          rw [hsub] at hm2
          linarith
        have hdvd3 : (p : ℤ) ^ (2 * α + 1) ∣ (6 * m + 1) ^ 2 + 2 * (6 * k - 1) ^ 2 :=
          heq ▸ dvd_mul_of_dvd_right hdvd_pow 3
        have hdvd2 := not_odd_val_sq_add_two_sq hp hp5 (6 * m + 1) (6 * k - 1) hdvd3
        rw [← heq] at hdvd2
        have hcop : IsCoprime ((p : ℤ) ^ (2 * α + 2)) (3 : ℤ) := by
          have hc : Nat.Coprime p 3 := (hp.coprime_iff_not_dvd).mpr (by
            intro h3
            have : p ≤ 3 := Nat.le_of_dvd (by decide) h3
            omega)
          exact_mod_cast hc.pow_left (2 * α + 2)
        exact hndvd_pow (hcop.dvd_of_dvd_mul_left hdvd2)
    · rw [tripleTwo_series_mod8_sq, coeff_map]
      suffices hzero : coeff index
          (rescale (-1) jacobiCubeSeries *
            (1 + 2 * positiveUnilateralSeries (fun k => 2 * k ^ 2) (fun k => (-1 : ℤ) ^ k))) = 0 by
        rw [hzero, map_zero]
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun r hr => ?_
      by_cases hj : coeff r (rescale (-1) jacobiCubeSeries) = 0
      · simp [hj]
      · suffices hθ : coeff (index - r)
            (1 + 2 * positiveUnilateralSeries (fun k => 2 * k ^ 2) (fun k => (-1 : ℤ) ^ k)) = 0 by
          simp [hθ]
        have hr_tri : ∃ t : ℕ, (t + 1).choose 2 = r := by
          by_contra hnone
          push Not at hnone
          apply hj
          rw [coeff_rescale, coeff_jacobiCubeSeries_eq_zero hnone, mul_zero]
        obtain ⟨t, rfl⟩ := hr_tri
        have htri2 : 2 * (t + 1).choose 2 = (t + 1) * t := by
          rw [Nat.choose_two_right, Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (t + 1)))
        have hrle : (t + 1).choose 2 ≤ index := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hno_sq : ∀ k : ℕ, 2 * k ^ 2 ≠ index - (t + 1).choose 2 := by
          intro k hk
          have heq : (8 * index + 1 : ℤ) = (2 * (t : ℤ) + 1) ^ 2 + (4 * (k : ℤ)) ^ 2 := by
            have hsum : (t + 1).choose 2 + 2 * k ^ 2 = index := by omega
            have h1 : 8 * index + 1 = 4 * (2 * (t + 1).choose 2) + 16 * k ^ 2 + 1 := by omega
            rw [htri2] at h1
            have h2 : (8 * index + 1 : ℤ) =
                4 * ((t + 1 : ℤ) * (t : ℤ)) + 16 * (k : ℤ) ^ 2 + 1 := by exact_mod_cast h1
            linarith
          have hdvd2 := not_odd_val_sq_add_sq hp (by omega) (2 * (t : ℤ) + 1) (4 * (k : ℤ))
            (heq ▸ hdvd_pow)
          exact hndvd_pow (heq ▸ hdvd2)
        have hpos_ne0 : index - (t + 1).choose 2 ≠ 0 := fun h0 => hno_sq 0 (by omega)
        simp only [map_add, coeff_one, coeff_ofNat_mul, coeff_positiveUnilateralSeries,
          ite_eq_right hpos_ne0, zero_add]
        have hsum0 : (∑ k ∈ Finset.Icc 1 (index - (t + 1).choose 2),
            if 2 * k ^ 2 = index - (t + 1).choose 2 then (-1 : ℤ) ^ k else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => ite_eq_right (hno_sq k)
        rw [hsum0, mul_zero]
  refine ⟨hmod8, fun h3n => ?_⟩
  have h3idx : ¬ 3 ∣ index := by
    intro h3
    by_cases hp3 : p = 3
    · subst hp3
      have hdiv : 3 ∣ 3 ^ (2 * α + 1) * (8 * n + 3) :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      rw [← h8idx] at hdiv
      have : 3 ∣ 8 * index := dvd_mul_of_dvd_right h3 8
      omega
    · have hp3_ndvd : ¬ 3 ∣ p :=
        fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
      have hp2_mod3 : p ^ 2 % 3 = 1 := by
        have hr : p % 3 = 1 ∨ p % 3 = 2 := by omega
        rw [Nat.pow_mod]
        rcases hr with h | h <;> simp [h]
      have hpow_mod3 : p ^ (2 * α + 2) % 3 = 1 := by
        rw [show 2 * α + 2 = 2 * (α + 1) by omega, pow_mul, Nat.pow_mod, hp2_mod3]
        simp
      have h8 := odd_prime_pow_sub_one_dvd8 hodd α
      have hmul := Nat.mul_div_cancel' h8
      have hfrac3 : 3 ∣ (p ^ (2 * α + 2) - 1) / 8 := by omega
      have hprod3 : 3 ∣ p ^ (2 * α + 1) * n := (Nat.dvd_add_left hfrac3).mp h3
      rcases Nat.prime_three.dvd_mul.mp hprod3 with h1 | h2
      · exact hp3_ndvd (Nat.prime_three.dvd_of_dvd_pow h1)
      · exact h3n h2
  have hmod3 : Nat.ModEq 3 (tripleRegularPartitionCount 2 index) 0 :=
    tripleTwo_mod_three_of_not_dvd h3idx
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 3)).mp ⟨hmod8, hmod3⟩

set_option linter.unusedVariables false in
/--
**Congruences modulo 24 for triples of 2-regular partitions.** Let $T_2(n)$ be the number of
triples of 2-regular partitions (partitions with no even part) whose sizes add up to $n$. If
$t$ is a positive integer with $\gcd(t, 6) = 1$ and $N \in \{33, 57\}$, then for every natural
number $n$,
$$T_2\left(9n + \frac{N t^2 - 1}{8}\right) \equiv 0 \pmod{24}.$$
Here $N t^2 - 1$ is divisible by $8$, so the fraction is an integer.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Theorem 1, equation
T29n24.
-/
public theorem tripleTwo_mod_twentyFour (t n N : ℕ) (ht : 0 < t)
    (hcoprime : Nat.gcd t 6 = 1) (hN : N = 33 ∨ N = 57) :
    Nat.ModEq 24 (tripleRegularPartitionCount 2 (9 * n + (N * t ^ 2 - 1) / 8)) 0 := by
  have ht2 : t % 2 = 1 := by
    by_contra h
    have hg : 2 ∣ Nat.gcd t 6 := Nat.dvd_gcd (by omega) (by decide)
    omega
  have ht3 : t % 3 ≠ 0 := by
    intro h
    have hg : 3 ∣ Nat.gcd t 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)
    omega
  have htSq8 : t ^ 2 % 8 = 1 := by
    have hr : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases hr with h | h | h | h <;> simp [h]
  have htSq3 : t ^ 2 % 3 = 1 := by
    have hr : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rw [Nat.pow_mod]
    rcases hr with h | h <;> simp [h]
  let I := 9 * n + (N * t ^ 2 - 1) / 8
  have h8 : 8 ∣ N * t ^ 2 - 1 := by
    rcases hN with rfl | rfl <;> omega
  have hmul8 := Nat.mul_div_cancel' h8
  have hNt2 : 1 ≤ N * t ^ 2 := by
    rcases hN with rfl | rfl <;> nlinarith
  have h8I : 8 * I + 1 = 72 * n + N * t ^ 2 := by omega
  have hImod9 : I % 9 = 4 ∨ I % 9 = 7 := by
    have hNt9 : N * t ^ 2 % 9 = 3 ∨ N * t ^ 2 % 9 = 6 := by
      rcases hN with rfl | rfl
      · have : (33 * t ^ 2) % 9 = (33 % 9 * (t ^ 2 % 9)) % 9 := Nat.mul_mod 33 (t ^ 2) 9
        have h9 : t ^ 2 % 9 = 1 ∨ t ^ 2 % 9 = 4 ∨ t ^ 2 % 9 = 7 := by omega
        rcases h9 with h | h | h <;> omega
      · have : (57 * t ^ 2) % 9 = (57 % 9 * (t ^ 2 % 9)) % 9 := Nat.mul_mod 57 (t ^ 2) 9
        have h9 : t ^ 2 % 9 = 1 ∨ t ^ 2 % 9 = 4 ∨ t ^ 2 % 9 = 7 := by omega
        rcases h9 with h | h | h <;> omega
    omega
  let n' := (I - 1) / 3
  have hn'3 : ¬ 3 ∣ n' := by omega
  have hIeq : 3 ^ (2 * 0 + 1) * n' + (3 ^ (2 * 0 + 2) - 1) / 8 = I := by omega
  have h := (tripleTwo_primePower_mod_eight_and_twentyFour 3 n' 0 Nat.prime_three
    (Or.inl rfl) hn'3).2 hn'3
  change Nat.ModEq 24 (tripleRegularPartitionCount 2 I) 0
  rw [← hIeq]
  exact h

/--
**Prime-power congruences modulo 24 for triples of 2-regular partitions.** Let $T_2(n)$ be
the number of triples of 2-regular partitions (partitions with no even part) whose sizes add up
to $n$. Let $p \ne 3$ be a prime with $p \equiv 3$, $5$ or $7 \pmod 8$. Then for all natural
numbers $n$ and $\alpha$ with $p \nmid n$,
$$T_2\left(9 p^{2\alpha+1} n + \frac{9 p^{2\alpha+2} - 1}{8}\right) \equiv 0 \pmod{24}.$$
Since $p$ is odd, the fraction is an integer.

Source: Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Corollary 2, equation
cor.9pmod24.
-/
public theorem tripleTwo_nine_primePower_mod_twentyFour (p n α : ℕ)
    (hp : Nat.Prime p) (hres : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7)
    (hp3 : p ≠ 3) (hpn : ¬ p ∣ n) :
    Nat.ModEq 24
      (tripleRegularPartitionCount 2
        (9 * p ^ (2 * α + 1) * n + (9 * p ^ (2 * α + 2) - 1) / 8)) 0 := by
  have hodd : p % 2 = 1 := by omega
  have h8 := odd_prime_pow_sub_one_dvd8 hodd α
  have hpos : 1 ≤ p ^ (2 * α + 2) := Nat.one_le_pow _ _ (by omega)
  have hidx : 9 * p ^ (2 * α + 1) * n + (9 * p ^ (2 * α + 2) - 1) / 8 =
      p ^ (2 * α + 1) * (9 * n + p) + (p ^ (2 * α + 2) - 1) / 8 := by
    have h9 : 9 * p ^ (2 * α + 2) - 1 = 8 * p ^ (2 * α + 2) + (p ^ (2 * α + 2) - 1) := by omega
    rw [h9, Nat.add_div_of_dvd_right (dvd_mul_right 8 _),
      Nat.mul_div_right _ (by decide : 0 < 8)]
    rw [pow_succ]
    ring
  have hpn' : ¬ p ∣ 9 * n + p := by
    intro h
    have h1 : p ∣ 9 * n := (Nat.dvd_add_left (dvd_refl p)).mp h
    rcases hp.dvd_mul.mp h1 with hp9 | hpn1
    · have : p ∣ 3 ^ 2 := hp9
      have h3 := hp.dvd_of_dvd_pow this
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
    · exact hpn hpn1
  have h3n' : ¬ 3 ∣ 9 * n + p := by
    intro h
    have h1 : 3 ∣ p := (Nat.dvd_add_right ⟨3 * n, by ring⟩).mp h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h1).symm
  rw [hidx]
  exact (tripleTwo_primePower_mod_eight_and_twentyFour p (9 * n + p) α hp hres hpn').2 h3n'

end

end MetaMathlibExt
