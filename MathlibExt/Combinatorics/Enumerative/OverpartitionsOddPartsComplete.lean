/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.OverpartitionsOddPartsDistinctPartsBipartitionEqSumPartitionTriangular
public import MathlibExt.Combinatorics.Enumerative.Partition.DistinctOddPartsTriangularParity
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence
public import MathlibExt.Combinatorics.Enumerative.Partition.PartsNotTwoModFourTriangularSumEven
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import MathlibExt.Combinatorics.Enumerative.Partition.DistinctPartsPentagonalRecurrence
import MathlibExt.Combinatorics.Enumerative.Partition.MercaSignedTriangularSum
import MathlibExt.Combinatorics.Enumerative.Partition.OddDistinctsPentagonalRecurrence
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct

/-!
# Linear relations for overpartitions into odd parts

Formal power series proofs of the remaining linear relations from Deepthi G. and
S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*, INTEGERS 26 (2026),
Article A60:

* `distinctEvenParts_triangular_recurrence` (Theorem 1, Merca's triangular recurrence for `ped`),
* `overpartitionOdd_eq_sum_distinctOddParts_triangular` (Theorem 6),
* `overpartitionOdd_eq_sum_overpartition_square` (Theorem 8),
* `overpartitionOdd_odd_eq_two_mul_sum_overpartition` (Theorem 9),
* `overpartitionOdd_even_eq_sum_overpartition` (Theorem 10),
* `overpartitionOdd_eq_sum_partsNotTwoModFour_triangular` (Theorem 11),
* `overpartitionOdd_triangular_sum_eq_distincts` (Theorem 14).

All identities are proved algebraically in `ℤ⟦X⟧` from Euler products and the previously
established theta and overpartition series identities.
-/

namespace MetaMathlibExt

namespace overpartitionsOddPartsComplete

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

private def triangle (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma twice_triangle (k : ℕ) : 2 * triangle k = k * (k + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)

private lemma triangle_injective : Function.Injective triangle := by
  refine (show StrictMono triangle from ?_).injective
  intro a b hab
  nlinarith [twice_triangle a, twice_triangle b]

private lemma le_triangle (k : ℕ) : k ≤ triangle k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · nlinarith [twice_triangle k]

private noncomputable def indexedSeries (d : ℕ → ℕ) (w : ℕ → ℤ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ k ∈ range (n + 1), if d k = n then w k else 0

private lemma coeff_indexedSeries_at {d : ℕ → ℕ} (hinj : Function.Injective d)
    (hle : ∀ k, k ≤ d k) (w : ℕ → ℤ) (k : ℕ) :
    coeff (d k) (indexedSeries d w) = w k := by
  rw [indexedSeries, coeff_mk, sum_eq_single_of_mem k (mem_range_succ_iff.mpr (hle k))]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun h => hj (hinj h))

private lemma coeff_indexedSeries_off {d : ℕ → ℕ} (w : ℕ → ℤ) {n : ℕ}
    (hn : n ∉ Set.range d) : coeff n (indexedSeries d w) = 0 := by
  rw [indexedSeries, coeff_mk]
  exact sum_eq_zero fun k _ => ite_eq_right (fun h => hn ⟨k, h⟩)

private lemma coeff_indexedSeries_mul {d : ℕ → ℕ} (hinj : Function.Injective d)
    (hle : ∀ k, k ≤ d k) (w : ℕ → ℤ) (G : ℤ⟦X⟧) (n : ℕ) :
    coeff n (indexedSeries d w * G) =
      ∑ k ∈ (range (n + 1)).filter (fun k => d k ≤ n), w k * coeff (n - d k) G := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  refine sum_of_injOn d hinj.injOn (fun k hk => mem_range_succ_iff.mpr (mem_filter.mp hk).2)
    (fun i hi hm => ?_) (fun k _ => ?_)
  · have h : i ∉ Set.range d := by
      rintro ⟨k, rfl⟩
      have hkn := mem_range_succ_iff.mp hi
      exact hm ⟨k, mem_filter.mpr ⟨mem_range_succ_iff.mpr ((hle k).trans hkn), hkn⟩, rfl⟩
    rw [coeff_indexedSeries_off w h, zero_mul]
  · rw [coeff_indexedSeries_at hinj hle]

private lemma qEulerProduct_ne_zero {k : ℕ} (hk : 1 ≤ k) : qEulerProduct k ≠ 0 := by
  intro h
  simpa [constantCoeff_qEulerProduct hk] using congrArg constantCoeff h

private lemma continuous_expand (k : ℕ) (hk : k ≠ 0) :
    Continuous (expand k hk : ℤ⟦X⟧ → ℤ⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  by_cases hd : k ∣ n
  · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / k)).tendsto F
  · simp [coeff_expand, hd]

private lemma hasProd_qEulerProduct (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun m : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (m + 1))) (qEulerProduct k) := by
  rw [qEulerProduct_eq_expand k hk]
  refine ((WithPiTopology.hasProd_one_sub_X_pow ℤ).map (expand k hk)
    (continuous_expand k hk)).congr_fun fun m => ?_
  simp [pow_mul]

private noncomputable abbrev allSeries : ℤ⟦X⟧ :=
  Nat.Partition.genFun (fun _ _ => (2 : ℤ))

private lemma coeff_allSeries (m : ℕ) :
    allSeries.coeff m = (Nat.card (Nat.Overpartition m) : ℤ) :=
  (overpartition_card_eq_coeff_genFun m).symm

private lemma allSeries_mul_f1_sq :
    allSeries * qEulerProduct 1 ^ 2 = qEulerProduct 2 := by
  rw [qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero]
  exact overpartition_genFun_mul_pentagonalSeries_sq

private noncomputable abbrev shiftedTheta : ℤ⟦X⟧ :=
  expand 2 two_ne_zero (rescale (-1 : ℤ) squareThetaSeries)

private lemma rescale_theta_mul_allSeries :
    rescale (-1 : ℤ) squareThetaSeries * allSeries = 1 := by
  have h := congrArg (rescale (-1 : ℤ)) overpartitionOdd_square_recurrence.theta_mul_rescale_genFun
  simpa only [map_mul, rescale_rescale, neg_mul_neg, one_mul, rescale_one, RingHom.id_apply,
    map_one] using h

private lemma shiftedTheta_mul_expand_allSeries :
    shiftedTheta * expand 2 two_ne_zero allSeries = 1 := by
  have h := congrArg (expand 2 two_ne_zero (R := ℤ)) rescale_theta_mul_allSeries
  simpa only [map_mul, map_one] using h

private lemma shiftedTheta_ne_zero : shiftedTheta ≠ 0 := by
  intro h
  have h0 := congrArg constantCoeff (h ▸ shiftedTheta_mul_expand_allSeries)
  simp at h0

private lemma shiftedTheta_mul_f4 :
    shiftedTheta * qEulerProduct 4 = qEulerProduct 2 ^ 2 := by
  have h1 : rescale (-1 : ℤ) squareThetaSeries * qEulerProduct 2 = qEulerProduct 1 ^ 2 := by
    calc
      rescale (-1 : ℤ) squareThetaSeries * qEulerProduct 2
          = (rescale (-1 : ℤ) squareThetaSeries * allSeries) * qEulerProduct 1 ^ 2 := by
            rw [← allSeries_mul_f1_sq]; ring
      _ = qEulerProduct 1 ^ 2 := by rw [rescale_theta_mul_allSeries, one_mul]
  have h2 := congrArg (expand 2 two_ne_zero (R := ℤ)) h1
  simpa only [map_mul, map_pow, expand_qEulerProduct 2 2 two_ne_zero two_ne_zero,
    expand_qEulerProduct 2 1 two_ne_zero one_ne_zero] using h2

private lemma f1_mul_po {D : ℤ⟦X⟧}
    (hD : HasProd (fun j : ℕ => (1 : ℤ⟦X⟧) + X ^ (2 * j + 1)) D) :
    qEulerProduct 1 * overpartitionOddPartsSeries = qEulerProduct 2 * D := by
  rw [qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero]
  exact pentagonal_mul_overpartitionOddPartsSeries hD

private lemma po_mul_f1_sq_f4 :
    overpartitionOddPartsSeries * (qEulerProduct 1 ^ 2 * qEulerProduct 4) =
      qEulerProduct 2 ^ 3 := by
  obtain ⟨D, hD, _⟩ := Nat.Partition.exists_hasProd_oddDistincts
  calc
    overpartitionOddPartsSeries * (qEulerProduct 1 ^ 2 * qEulerProduct 4)
        = (qEulerProduct 1 * overpartitionOddPartsSeries) *
            (qEulerProduct 1 * qEulerProduct 4) := by ring
    _ = qEulerProduct 2 * (D * (qEulerProduct 1 * qEulerProduct 4)) := by
          rw [f1_mul_po hD]; ring
    _ = qEulerProduct 2 ^ 3 := by rw [oddDistinctParts_mul_euler hD]; ring

private lemma tri_mul_f1 :
    triangularThetaSeries * qEulerProduct 1 = qEulerProduct 2 ^ 2 := by
  rw [qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero]
  exact triangularThetaSeries_mul_pentagonal

private lemma po_eq_shiftedTheta_mul_allSeries :
    overpartitionOddPartsSeries = shiftedTheta * allSeries := by
  have hne : qEulerProduct 1 ^ 2 * qEulerProduct 4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (qEulerProduct_ne_zero le_rfl))
      (qEulerProduct_ne_zero (by decide))
  apply mul_right_cancel₀ hne
  calc
    overpartitionOddPartsSeries * (qEulerProduct 1 ^ 2 * qEulerProduct 4)
        = qEulerProduct 2 ^ 3 := po_mul_f1_sq_f4
    _ = (shiftedTheta * qEulerProduct 4) * (allSeries * qEulerProduct 1 ^ 2) := by
          rw [shiftedTheta_mul_f4, allSeries_mul_f1_sq]; ring
    _ = (shiftedTheta * allSeries) * (qEulerProduct 1 ^ 2 * qEulerProduct 4) := by ring

private def sqDeg (k : ℤ) : ℕ := 2 * k.natAbs ^ 2

private lemma sqDeg_cast (k : ℤ) : (sqDeg k : ℤ) = 2 * k ^ 2 := by
  simp only [sqDeg, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.natAbs_sq]

private lemma coeff_shiftedTheta_fiber {n i : ℕ} (hi : i ≤ n) :
    shiftedTheta.coeff i = ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      if sqDeg k = i then (-1 : ℤ) ^ k.natAbs else 0 := by
  by_cases hd : 2 ∣ i
  · obtain ⟨m, rfl⟩ := hd
    rw [coeff_expand_mul, coeff_rescale, squareThetaSeries, coeff_mk, ← Finset.sum_filter]
    let F := (Finset.Icc (-(n : ℤ)) n).filter (fun k => sqDeg k = 2 * m)
    let G := (Finset.Icc (-(m : ℤ)) m).filter (fun k : ℤ => k ^ 2 = (m : ℤ))
    have hFG : G = F := by
      ext k
      change k ∈ (Finset.Icc (-(m : ℤ)) m).filter (fun k : ℤ => k ^ 2 = (m : ℤ)) ↔
        k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k => sqDeg k = 2 * m)
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only [sqDeg]
      constructor
      · rintro ⟨⟨_, _⟩, hk⟩
        have hsq : k.natAbs ^ 2 = m := by
          have : ((k.natAbs ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
            simpa only [Nat.cast_pow, Int.natAbs_sq] using hk
          exact_mod_cast this
        have hle : k.natAbs ≤ n :=
          (Nat.le_self_pow (by decide : 2 ≠ 0) k.natAbs).trans (by omega)
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨_, hk⟩
        have hsq : k.natAbs ^ 2 = m := by omega
        have hle : k.natAbs ≤ m :=
          (Nat.le_self_pow (by decide : 2 ≠ 0) k.natAbs).trans_eq hsq
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [← Int.natAbs_sq]
        exact_mod_cast hsq
    change (-1 : ℤ) ^ m * (G.card : ℤ) = ∑ k ∈ F, (-1 : ℤ) ^ k.natAbs
    rw [hFG]
    calc
      (-1 : ℤ) ^ m * (F.card : ℤ) = ∑ _k ∈ F, (-1 : ℤ) ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = _ := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have h := (Finset.mem_filter.mp hk).2
        unfold sqDeg at h
        have hm : k.natAbs ^ 2 = m := by omega
        rw [← hm]
        apply neg_one_pow_congr
        simp [sq, parity_simps]
  · rw [coeff_expand_of_not_dvd _ _ _ hd]
    symm
    refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
    intro hk
    exact hd ⟨k.natAbs ^ 2, hk.symm⟩

private lemma coeff_shiftedTheta_mul (F : ℤ⟦X⟧) (n : ℕ) :
    (shiftedTheta * F).coeff n =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k => sqDeg k ≤ n),
        (-1 : ℤ) ^ k.natAbs * F.coeff (n - sqDeg k) := by
  let s := Finset.Icc (-(n : ℤ)) n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), ∑ k ∈ s,
          if sqDeg k = i then (-1 : ℤ) ^ k.natAbs * F.coeff (n - i) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [coeff_shiftedTheta_fiber (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : sqDeg k ≤ n
      · rw [ite_eq_left hk, Finset.sum_eq_single_of_mem (sqDeg k)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
        · simp
        · intro i _ hi
          exact ite_eq_right (Ne.symm hi)
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun i hi => ite_eq_right (show sqDeg k ≠ i from ?_)
        intro h
        exact hk (by simpa only [h] using Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private lemma shiftedTheta_mul_po :
    shiftedTheta * overpartitionOddPartsSeries = squareThetaSeries := by
  ext n
  rw [coeff_shiftedTheta_mul, coeff_squareThetaSeries]
  simp only [coeff_overpartitionOddPartsSeries]
  rw [← overpartitionOdd_square_recurrence n]
  let S := (Finset.Icc (-(n : ℤ)) n).filter (fun k => sqDeg k ≤ n)
  let P := (Finset.Icc (1 : ℕ) n).filter (fun k => 2 * k ^ 2 ≤ n)
  have hzero : (0 : ℤ) ∈ S := by
    rw [show S = (Finset.Icc (-(n : ℤ)) n).filter (fun k => sqDeg k ≤ n) from rfl,
      Finset.mem_filter, Finset.mem_Icc]
    simp [sqDeg]
  have hsplit : S.erase 0 = P.image (fun k : ℕ => (k : ℤ)) ∪
      P.image (fun k : ℕ => -(k : ℤ)) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image]
    rw [show S = (Finset.Icc (-(n : ℤ)) n).filter (fun k => sqDeg k ≤ n) from rfl,
      show P = (Finset.Icc (1 : ℕ) n).filter (fun k => 2 * k ^ 2 ≤ n) from rfl,
      Finset.mem_filter, Finset.mem_Icc]
    simp only [Finset.mem_filter, Finset.mem_Icc]
    dsimp only [sqDeg]
    constructor
    · rintro ⟨hk0, ⟨_, _⟩, hle⟩
      have hpos : 1 ≤ k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
      have hkn : k.natAbs ≤ n :=
        (Nat.le_self_pow (by decide : 2 ≠ 0) k.natAbs).trans (by omega)
      rcases Int.natAbs_eq k with h | h
      · exact Or.inl ⟨k.natAbs, ⟨⟨hpos, hkn⟩, hle⟩, h.symm⟩
      · exact Or.inr ⟨k.natAbs, ⟨⟨hpos, hkn⟩, hle⟩, by omega⟩
    · rintro (⟨m, ⟨⟨hm1, hmn⟩, hle⟩, rfl⟩ | ⟨m, ⟨⟨hm1, hmn⟩, hle⟩, rfl⟩)
      · exact ⟨by omega, ⟨by omega, by omega⟩, by simpa using hle⟩
      · exact ⟨by omega, ⟨by omega, by omega⟩, by simpa using hle⟩
  have hdisj : Disjoint (P.image (fun k : ℕ => (k : ℤ)))
      (P.image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hx2
    have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    omega
  rw [← Finset.add_sum_erase _ _ hzero, hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h),
    Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective (neg_inj.mp h))]
  simp only [sqDeg, Int.natAbs_zero, Int.natAbs_natCast, Int.natAbs_neg, pow_zero, one_mul,
    zero_pow two_ne_zero, mul_zero, Nat.sub_zero]
  change _ + (_ + _) = _ + 2 * _
  ring

private lemma po_eq_squareTheta_mul_expand_allSeries :
    overpartitionOddPartsSeries = squareThetaSeries * expand 2 two_ne_zero allSeries := by
  calc
    overpartitionOddPartsSeries
        = (shiftedTheta * expand 2 two_ne_zero allSeries) * overpartitionOddPartsSeries := by
          rw [shiftedTheta_mul_expand_allSeries, one_mul]
    _ = (shiftedTheta * overpartitionOddPartsSeries) * expand 2 two_ne_zero allSeries := by ring
    _ = squareThetaSeries * expand 2 two_ne_zero allSeries := by rw [shiftedTheta_mul_po]

/-! ### Partitions with distinct odd parts and with no part congruent to 2 mod 4 -/

private def podWeight (i c : ℕ) : ℤ := if Even i ∨ c < 2 then 1 else 0

private noncomputable abbrev podSeries : ℤ⟦X⟧ := Nat.Partition.genFun podWeight

private lemma coeff_podSeries (n : ℕ) :
    coeff n podSeries = (distinctOddPartsCount n : ℤ) := by
  simp only [Nat.Partition.coeff_genFun, Finsupp.prod, podWeight]
  simp_rw [prod_boole]
  rw [sum_boole, distinctOddPartsCount]
  congr 2
  ext p
  simp only [mem_filter, mem_univ, true_and, Multiset.toFinsupp_support,
    Multiset.toFinsupp_apply, Multiset.mem_toFinset]
  constructor
  · intro h i hi ho
    have hc := (h i hi).resolve_left (Nat.not_even_iff_odd.mpr ho)
    have := Multiset.one_le_count_iff_mem.mpr hi
    omega
  · intro h i hi
    by_cases he : Even i
    · exact Or.inl he
    · exact Or.inr (by rw [h i hi (Nat.not_even_iff_odd.mp he)]; decide)

private noncomputable def podFactor (i : ℕ) : ℤ⟦X⟧ :=
  1 + ∑' j : ℕ, podWeight i (j + 1) • X ^ (i * (j + 1))

private lemma podFactor_even {i : ℕ} (hi : i ≠ 0) (he : Even i) :
    podFactor i * (1 - X ^ i) = 1 := by
  let y := (X : ℤ⟦X⟧) ^ i
  have hy : constantCoeff y = 0 := by simp [y, hi]
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hy
  have h : podFactor i = ∑' j : ℕ, y ^ j := by
    simpa [podFactor, podWeight, he, pow_mul, y] using hs.sum_add_tsum_nat_add 1
  rw [h]
  exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hy

private lemma podFactor_odd {i : ℕ} (ho : ¬ Even i) :
    podFactor i = 1 + X ^ i := by
  unfold podFactor
  rw [tsum_eq_single 0]
  · simp [podWeight]
  · intro j hj
    have hk : ¬ j + 1 < 2 := by omega
    simp [podWeight, ho, hk]

private lemma podSeries_mul_f2 {D : ℤ⟦X⟧}
    (hD : HasProd (fun j : ℕ => (1 : ℤ⟦X⟧) + X ^ (2 * j + 1)) D) :
    podSeries * qEulerProduct 2 = D := by
  have hp : HasProd (fun i : ℕ => podFactor (i + 1)) podSeries :=
    Nat.Partition.hasProd_genFun podWeight
  let eFactor (i : ℕ) : ℤ⟦X⟧ := if Even i then 1 - X ^ i else 1
  have heProd : HasProd (fun i : ℕ => eFactor (i + 1)) (qEulerProduct 2) := by
    have hev : HasProd (fun j : ℕ => eFactor (2 * j + 1)) 1 := by
      apply hasProd_one.congr_fun
      intro j
      have h : ¬ Even (2 * j + 1) := by simp [parity_simps]
      simp [eFactor, h]
    have hodd : HasProd (fun j : ℕ => eFactor (2 * j + 1 + 1)) (qEulerProduct 2) := by
      refine (hasProd_qEulerProduct 2 two_ne_zero).congr_fun fun j => ?_
      have h : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
      simp only [eFactor, ite_eq_left h]
      congr 2
    simpa only [one_mul] using HasProd.even_mul_odd (f := fun i => eFactor (i + 1)) hev hodd
  have hmul : HasProd (fun i : ℕ => podFactor (i + 1) * eFactor (i + 1))
      (podSeries * qEulerProduct 2) := hp.mul heProd
  have hD' : HasProd (fun i : ℕ => podFactor (i + 1) * eFactor (i + 1)) D := by
    have hev : HasProd (fun j : ℕ => podFactor (2 * j + 1) * eFactor (2 * j + 1)) D := by
      refine hD.congr_fun fun j => ?_
      have h : ¬ Even (2 * j + 1) := by simp [parity_simps]
      simp [eFactor, h, podFactor_odd h]
    have hodd : HasProd (fun j : ℕ => podFactor (2 * j + 1 + 1) * eFactor (2 * j + 1 + 1)) 1 := by
      apply hasProd_one.congr_fun
      intro j
      have h : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
      simp only [eFactor, ite_eq_left h]
      exact podFactor_even (by omega) h
    simpa only [mul_one] using
      HasProd.even_mul_odd (f := fun i => podFactor (i + 1) * eFactor (i + 1)) hev hodd
  exact hmul.unique hD'

private lemma po_eq_tri_mul_pod :
    overpartitionOddPartsSeries = triangularThetaSeries * podSeries := by
  obtain ⟨D, hD, _⟩ := Nat.Partition.exists_hasProd_oddDistincts
  have hne : qEulerProduct 1 * qEulerProduct 2 ≠ 0 :=
    mul_ne_zero (qEulerProduct_ne_zero le_rfl) (qEulerProduct_ne_zero (by decide))
  apply mul_right_cancel₀ hne
  calc
    overpartitionOddPartsSeries * (qEulerProduct 1 * qEulerProduct 2)
        = (qEulerProduct 1 * overpartitionOddPartsSeries) * qEulerProduct 2 := by ring
    _ = qEulerProduct 2 ^ 2 * D := by rw [f1_mul_po hD]; ring
    _ = (triangularThetaSeries * qEulerProduct 1) * (podSeries * qEulerProduct 2) := by
          rw [tri_mul_f1, podSeries_mul_f2 hD]
    _ = (triangularThetaSeries * podSeries) * (qEulerProduct 1 * qEulerProduct 2) := by ring

private noncomputable def p2Series : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (partsNotTwoModFourCount n : ℤ)

private lemma geom_mul_one_sub {k : ℕ} (hk : k ≠ 0) :
    (∑' j : ℕ, (X : ℤ⟦X⟧) ^ (k * j)) * (1 - X ^ k) = 1 := by
  have hconst : constantCoeff ((X : ℤ⟦X⟧) ^ k) = 0 := by simp [hk]
  have hsum : (∑' j : ℕ, (X : ℤ⟦X⟧) ^ (k * j)) = ∑' j : ℕ, ((X : ℤ⟦X⟧) ^ k) ^ j :=
    tsum_congr fun j => by rw [← pow_mul]
  rw [hsum]
  exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hconst

private lemma p2Series_mul_f1_f4 :
    p2Series * qEulerProduct 1 * qEulerProduct 4 = qEulerProduct 2 := by
  have hP2 : HasProd (fun i : ℕ =>
      if (i + 1) % 4 ≠ 2 then ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) p2Series :=
    Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun i => i % 4 ≠ 2)
  have hF1 : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (i + 1)) (qEulerProduct 1) := by
    simpa only [one_mul] using hasProd_qEulerProduct 1 one_ne_zero
  have hProd : HasProd (fun i : ℕ => if (i + 1) % 4 = 2 then (1 : ℤ⟦X⟧) - X ^ (i + 1) else 1)
      (p2Series * qEulerProduct 1) := by
    refine (hP2.mul hF1).congr_fun fun i => ?_
    by_cases h : (i + 1) % 4 = 2
    · have hn : ¬ (i + 1) % 4 ≠ 2 := not_not.mpr h
      rw [ite_eq_right hn, ite_eq_left h, one_mul]
    · rw [ite_eq_left h, ite_eq_right h]
      exact (geom_mul_one_sub (Nat.succ_ne_zero i)).symm
  have hMod2 : HasProd (fun k : ℕ => (1 : ℤ⟦X⟧) - X ^ (4 * k + 2))
      (p2Series * qEulerProduct 1) := by
    have hinj : Function.Injective (fun k : ℕ => 4 * k + 1) := fun a b h => by
      dsimp only at h; omega
    have hside : ∀ x : ℕ, x ∉ Set.range (fun k : ℕ => 4 * k + 1) →
        (if (x + 1) % 4 = 2 then (1 : ℤ⟦X⟧) - X ^ (x + 1) else 1) = 1 := by
      intro x hx
      rw [ite_eq_right]
      intro h
      exact hx ⟨x / 4, by dsimp only; omega⟩
    refine ((hinj.hasProd_iff hside).mpr hProd).congr_fun fun k => ?_
    simp only [Function.comp_def]
    have h : (4 * k + 1 + 1) % 4 = 2 := by omega
    rw [ite_eq_left h]
  have hF4 : HasProd (fun k : ℕ => (1 : ℤ⟦X⟧) - X ^ (4 * (k + 1))) (qEulerProduct 4) :=
    hasProd_qEulerProduct 4 (by decide)
  have hJoin := HasProd.even_mul_odd (f := fun m : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * (m + 1)))
    (hMod2.congr_fun fun k => by congr 2; ring)
    (hF4.congr_fun fun k => by congr 2; ring)
  exact hJoin.unique (hasProd_qEulerProduct 2 two_ne_zero)

private lemma p2Series_eq_podSeries : p2Series = podSeries := by
  obtain ⟨D, hD, _⟩ := Nat.Partition.exists_hasProd_oddDistincts
  have hne : qEulerProduct 1 * qEulerProduct 2 * qEulerProduct 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (qEulerProduct_ne_zero le_rfl) (qEulerProduct_ne_zero (by decide)))
      (qEulerProduct_ne_zero (by decide))
  apply mul_right_cancel₀ hne
  calc
    p2Series * (qEulerProduct 1 * qEulerProduct 2 * qEulerProduct 4)
        = (p2Series * qEulerProduct 1 * qEulerProduct 4) * qEulerProduct 2 := by ring
    _ = qEulerProduct 2 ^ 2 := by rw [p2Series_mul_f1_f4]; ring
    _ = (podSeries * qEulerProduct 2) * (qEulerProduct 1 * qEulerProduct 4) := by
          rw [podSeries_mul_f2 hD, oddDistinctParts_mul_euler hD]
    _ = podSeries * (qEulerProduct 1 * qEulerProduct 2 * qEulerProduct 4) := by ring

private lemma partsNotTwoModFourCount_eq_distinctOddPartsCount (m : ℕ) :
    partsNotTwoModFourCount m = distinctOddPartsCount m := by
  have h := congrArg (coeff m) p2Series_eq_podSeries
  rw [p2Series, coeff_mk, coeff_podSeries] at h
  exact_mod_cast h

/-! ### Signed triangular recurrence for partitions with distinct even parts -/

private noncomputable def signedTriangular : ℤ⟦X⟧ :=
  indexedSeries triangle fun k => (-1 : ℤ) ^ ((k + 1) / 2)

private lemma signedTriangular_mul_po :
    signedTriangular * overpartitionOddPartsSeries = triangularThetaSeries := by
  ext n
  rw [signedTriangular, coeff_indexedSeries_mul triangle_injective le_triangle,
    coeff_triangularThetaSeries]
  simp only [coeff_overpartitionOddPartsSeries, triangle]
  exact overpartitionOdd_triangular_recurrence n

private lemma signedTriangular_mul_f2 :
    signedTriangular * qEulerProduct 2 = qEulerProduct 1 * qEulerProduct 4 := by
  have hne : qEulerProduct 2 ^ 2 ≠ 0 := pow_ne_zero 2 (qEulerProduct_ne_zero (by decide))
  apply mul_right_cancel₀ hne
  calc
    (signedTriangular * qEulerProduct 2) * qEulerProduct 2 ^ 2
        = signedTriangular * qEulerProduct 2 ^ 3 := by ring
    _ = (signedTriangular * overpartitionOddPartsSeries) *
          (qEulerProduct 1 ^ 2 * qEulerProduct 4) := by rw [← po_mul_f1_sq_f4]; ring
    _ = (triangularThetaSeries * qEulerProduct 1) * (qEulerProduct 1 * qEulerProduct 4) := by
          rw [signedTriangular_mul_po]; ring
    _ = (qEulerProduct 1 * qEulerProduct 4) * qEulerProduct 2 ^ 2 := by rw [tri_mul_f1]; ring

private noncomputable def pedSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (distinctEvenPartsCount n : ℤ)

private lemma shiftedTheta_mul_pedSeries :
    shiftedTheta * pedSeries = triangularThetaSeries := by
  ext n
  rw [coeff_shiftedTheta_mul, coeff_triangularThetaSeries]
  simp only [pedSeries, coeff_mk]
  have hbound (j : ℤ) : sqDeg j ≤ n ↔ 2 * j ^ 2 ≤ (n : ℤ) := by
    rw [← sqDeg_cast]
    norm_cast
  have hdeg (j : ℤ) : (2 * j ^ 2).toNat = sqDeg j := by
    rw [← sqDeg_cast, Int.toNat_natCast]
  simpa only [hbound, hdeg] using distinctEvenParts_square_recurrence n

private lemma pedSeries_mul_f1 :
    pedSeries * qEulerProduct 1 = qEulerProduct 4 := by
  apply mul_right_cancel₀ shiftedTheta_ne_zero
  calc
    (pedSeries * qEulerProduct 1) * shiftedTheta
        = (shiftedTheta * pedSeries) * qEulerProduct 1 := by ring
    _ = qEulerProduct 2 ^ 2 := by rw [shiftedTheta_mul_pedSeries, tri_mul_f1]
    _ = qEulerProduct 4 * shiftedTheta := by rw [← shiftedTheta_mul_f4]; ring

private lemma signedTriangular_mul_pedSeries :
    signedTriangular * pedSeries = expand 2 two_ne_zero triangularThetaSeries := by
  apply mul_right_cancel₀ (qEulerProduct_ne_zero (by decide : 1 ≤ 2))
  have hExp := congrArg (expand 2 two_ne_zero (R := ℤ)) tri_mul_f1
  simp only [map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
    expand_qEulerProduct 2 2 two_ne_zero two_ne_zero] at hExp
  calc
    (signedTriangular * pedSeries) * qEulerProduct 2
        = (signedTriangular * qEulerProduct 2) * pedSeries := by ring
    _ = (pedSeries * qEulerProduct 1) * qEulerProduct 4 := by rw [signedTriangular_mul_f2]; ring
    _ = qEulerProduct 4 ^ 2 := by rw [pedSeries_mul_f1]; ring
    _ = expand 2 two_ne_zero triangularThetaSeries * qEulerProduct 2 := hExp.symm

end overpartitionsOddPartsComplete

@[expose] public section

/-- **Values at zero of the restricted partition counts.** The number $\operatorname{ped}(0)$ of
partitions of $0$ in which no even part is repeated, the number $\operatorname{pod}(0)$ of
partitions of $0$ in which no odd part is repeated, the number $P_2(0)$ of partitions of $0$ with
no part congruent to $2$ modulo $4$, and the number $q(0)$ of ordered pairs of partitions into
distinct parts with sizes adding up to $0$ are all equal to $1$, as only the empty partition (or
the pair of empty partitions) is counted.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Sections 1 and 3 (definitions of `ped`, `pod`,
`P_2`, `q`). -/
public theorem distinctEvenParts_distinctOddParts_partsNotTwoModFour_bipartition_zero :
    distinctEvenPartsCount 0 = 1 ∧ distinctOddPartsCount 0 = 1 ∧
      partsNotTwoModFourCount 0 = 1 ∧ distinctPartsBipartitionCount 0 = 1 := by
  decide

open PowerSeries overpartitionsOddPartsComplete in
/-- **Merca's triangular recurrence for partitions with distinct even parts.** Let
$\operatorname{ped}(m)$ be the number of partitions of $m$ in which no even part is repeated. For
every $n \ge 0$, the sum $\sum_{j \ge 0} (-1)^{\lceil j/2 \rceil} \operatorname{ped}(n - j(j+1)/2)$
over the $j$ with $j(j+1)/2 \le n$ equals $1$ if $n = k(k+1)$ for some integer $k \ge 0$, and $0$
otherwise.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 1, quoting M. Merca (via da Silva and Sakai)
(`integers-2026-A60-thm-1`). -/
public theorem distinctEvenParts_triangular_recurrence (n : ℕ) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j * (j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ ((j + 1) / 2) * (distinctEvenPartsCount (n - j * (j + 1) / 2) : ℤ)
      = if n ∈ (Finset.range (n + 1)).image (fun k => k * (k + 1)) then 1 else 0 := by
  have h := congrArg (coeff n) signedTriangular_mul_pedSeries
  rw [signedTriangular, coeff_indexedSeries_mul triangle_injective le_triangle] at h
  simp only [pedSeries, coeff_mk, triangle] at h
  refine h.trans ?_
  rw [coeff_expand]
  split_ifs with hd hmem hmem
  · rw [coeff_triangularThetaSeries]
    split_ifs with ht
    · rfl
    · exfalso
      obtain ⟨k, hk, hkn⟩ := Finset.mem_image.mp hmem
      apply ht
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : k ≤ n / 2 := by
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · omega
          · have : 2 * k ≤ k * (k + 1) := by nlinarith
            omega
        omega
      · have h2 := twice_triangle k
        unfold triangle at h2
        omega
  · rw [coeff_triangularThetaSeries]
    split_ifs with ht
    · exfalso
      obtain ⟨k, hk, hkn⟩ := Finset.mem_image.mp ht
      apply hmem
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, ?_⟩
      · have := Finset.mem_range.mp hk
        omega
      · have h2 := twice_triangle k
        unfold triangle at h2
        omega
    · rfl
  · exfalso
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hd (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  · rfl

open PowerSeries overpartitionsOddPartsComplete in
/-- **Overpartitions into odd parts from partitions with distinct odd parts.** Let
$\mathrm{po}(m)$ be the number of overpartitions of $m$ into odd parts and $\mathrm{pod}(m)$
the number of partitions of $m$ whose odd parts are distinct. For every natural number $n$,
$\mathrm{po}(n) = \sum_k \mathrm{pod}(n - k(k+1)/2)$, the sum running over the natural
numbers $k$ with $k(k+1)/2 \le n$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 6 (`integers-2026-A60-thm-6`). -/
public theorem overpartitionOdd_eq_sum_distinctOddParts_triangular (n : ℕ) :
    overpartitionOddPartsCount n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        distinctOddPartsCount (n - k * (k + 1) / 2) := by
  have h := congrArg (coeff n) po_eq_tri_mul_pod
  have htri : triangularThetaSeries = indexedSeries triangle (fun _ => 1) := by
    ext m
    rw [coeff_triangularThetaSeries]
    by_cases hm : m ∈ Set.range triangle
    · obtain ⟨k, rfl⟩ := hm
      rw [coeff_indexedSeries_at triangle_injective le_triangle, ite_eq_left]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_triangle k)), rfl⟩
    · rw [coeff_indexedSeries_off _ hm, ite_eq_right]
      intro hmem
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
      exact hm ⟨k, hk⟩
  rw [coeff_overpartitionOddPartsSeries, htri,
    coeff_indexedSeries_mul triangle_injective le_triangle] at h
  simp only [one_mul, coeff_podSeries, triangle] at h
  exact_mod_cast h

open PowerSeries overpartitionsOddPartsComplete in
/-- **Overpartitions into odd parts from overpartitions and squares.** Let $\mathrm{po}(m)$
be the number of overpartitions of $m$ into odd parts and $\overline{p}(m)$ the number of
overpartitions of $m$. For every natural number $n$,
$\mathrm{po}(n) = \sum_k (-1)^k \, \overline{p}(n - 2k^2)$, the sum running over the
integers $k$ with $2k^2 \le n$.

With the partition function $p$ in place of $\overline{p}$ the identity fails at $n = 1$:
$\mathrm{po}(1) = 2$ but $p(1) = 1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 8 (`integers-2026-A60-thm-8`). -/
public theorem overpartitionOdd_eq_sum_overpartition_square (n : ℕ) :
    (overpartitionOddPartsCount n : ℤ) =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => 2 * k ^ 2 ≤ (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs * (Nat.card (Nat.Overpartition (n - (2 * k ^ 2).toNat)) : ℤ) := by
  have h := congrArg (coeff n) po_eq_shiftedTheta_mul_allSeries
  rw [coeff_overpartitionOddPartsSeries, coeff_shiftedTheta_mul] at h
  simp_rw [coeff_allSeries] at h
  have hbound (k : ℤ) : sqDeg k ≤ n ↔ 2 * k ^ 2 ≤ (n : ℤ) := by
    rw [← sqDeg_cast]
    norm_cast
  have hdeg (k : ℤ) : (2 * k ^ 2).toNat = sqDeg k := by
    rw [← sqDeg_cast, Int.toNat_natCast]
  simpa only [hbound, hdeg] using h

open PowerSeries overpartitionsOddPartsComplete in
/-- **Overpartitions of odd numbers into odd parts.** Let $\mathrm{po}(m)$ be the number of
overpartitions of $m$ into odd parts and $\overline{p}(m)$ the number of overpartitions of $m$.
For every natural number $n$,
$\mathrm{po}(2n+1) = 2 \sum_k \overline{p}(n - 2k(k+1))$, the sum running over the natural
numbers $k$ with $2k(k+1) \le n$.

With the partition function $p$ in place of $\overline{p}$ the identity fails at $n = 1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 9 (`integers-2026-A60-thm-9`). -/
public theorem overpartitionOdd_odd_eq_two_mul_sum_overpartition (n : ℕ) :
    overpartitionOddPartsCount (2 * n + 1) =
      2 * ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 2 * k * (k + 1) ≤ n),
        Nat.card (Nat.Overpartition (n - 2 * k * (k + 1))) := by
  have h := congrArg (coeff (2 * n + 1)) po_eq_squareTheta_mul_expand_allSeries
  rw [coeff_overpartitionOddPartsSeries, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  let S := (Finset.range (n + 1)).filter (fun k => 2 * k * (k + 1) ≤ n)
  have hinj : Function.Injective (fun k : ℕ => (2 * k + 1) ^ 2) := fun a b hab => by
    have := Nat.pow_left_injective (by decide : 2 ≠ 0) hab
    omega
  have hsum : ∑ i ∈ Finset.range (2 * n + 1 + 1),
      squareThetaSeries.coeff i * (expand 2 two_ne_zero allSeries).coeff (2 * n + 1 - i) =
      ∑ k ∈ S, 2 * (Nat.card (Nat.Overpartition (n - 2 * k * (k + 1))) : ℤ) := by
    symm
    refine Finset.sum_of_injOn (fun k : ℕ => (2 * k + 1) ^ 2) hinj.injOn ?_ ?_ ?_
    · intro k hk
      have hle := (Finset.mem_filter.mp hk).2
      have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
      exact Finset.mem_range.mpr (by dsimp only; omega)
    · intro i hi hmiss
      by_cases hodd : Odd i
      · rw [coeff_squareThetaSeries]
        have hi0 : i ≠ 0 := by rintro rfl; simp at hodd
        rw [ite_eq_right hi0]
        split_ifs with hsq
        · exfalso
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hsq
          have hm_odd : Odd m := by
            rcases Nat.even_or_odd m with hm' | hm'
            · exact absurd (hm'.pow_of_ne_zero two_ne_zero) (Nat.not_even_iff_odd.mpr hodd)
            · exact hm'
          obtain ⟨k, rfl⟩ := hm_odd
          have hsq' : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
          have hi' := Finset.mem_range.mp hi
          have hle : 2 * k * (k + 1) ≤ n := by omega
          have hkn : k ≤ n := by nlinarith
          exact hmiss ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩, rfl⟩
        · simp
      · have hev : Even i := Nat.not_odd_iff_even.mp hodd
        have hnd : ¬ 2 ∣ (2 * n + 1 - i) := by
          obtain ⟨t, rfl⟩ := hev
          have := Finset.mem_range.mp hi
          omega
        rw [coeff_expand_of_not_dvd _ _ _ hnd, mul_zero]
    · intro k hk
      have hle := (Finset.mem_filter.mp hk).2
      have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
      have hsub : 2 * n + 1 - (2 * k + 1) ^ 2 = 2 * (n - 2 * k * (k + 1)) := by omega
      have hpos : (2 * k + 1) ^ 2 ≠ 0 := by positivity
      have hmem : (2 * k + 1) ^ 2 ∈ (Finset.Icc 1 ((2 * k + 1) ^ 2)).image (fun m => m ^ 2) :=
        Finset.mem_image.mpr ⟨2 * k + 1,
          Finset.mem_Icc.mpr ⟨by omega, Nat.le_self_pow (by decide : 2 ≠ 0) _⟩, rfl⟩
      rw [coeff_squareThetaSeries, ite_eq_right hpos, ite_eq_left hmem, hsub, coeff_expand_mul,
        coeff_allSeries]
  rw [hsum, ← Finset.mul_sum] at h
  exact_mod_cast h

open PowerSeries overpartitionsOddPartsComplete in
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
  have h := congrArg (coeff (2 * n)) po_eq_squareTheta_mul_expand_allSeries
  rw [coeff_overpartitionOddPartsSeries, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  let S := (Finset.Icc 1 n).filter (fun k => 2 * k ^ 2 ≤ n)
  let degs := S.image (fun k : ℕ => 4 * k ^ 2)
  have hsub : insert 0 degs ⊆ Finset.range (2 * n + 1) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      have hle := (Finset.mem_filter.mp hk).2
      exact Finset.mem_range.mpr (by omega)
  have hzero : 0 ∉ degs := by
    intro hz
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hz
    have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    nlinarith
  have hinj : Set.InjOn (fun k : ℕ => 4 * k ^ 2) S := fun a _ b _ hab =>
    Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.eq_of_mul_eq_mul_left (by decide) hab)
  have hsum : ∑ i ∈ Finset.range (2 * n + 1),
      squareThetaSeries.coeff i * (expand 2 two_ne_zero allSeries).coeff (2 * n - i) =
      (Nat.card (Nat.Overpartition n) : ℤ) +
        2 * ∑ k ∈ S, (Nat.card (Nat.Overpartition (n - 2 * k ^ 2)) : ℤ) := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert hzero, coeff_squareThetaSeries, ite_eq_left rfl, one_mul, Nat.sub_zero,
        coeff_expand_mul, coeff_allSeries, Finset.sum_image hinj, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hle := (Finset.mem_filter.mp hk).2
      have hpos : 4 * k ^ 2 ≠ 0 := by positivity
      have hmem : 4 * k ^ 2 ∈ (Finset.Icc 1 (4 * k ^ 2)).image (fun m => m ^ 2) :=
        Finset.mem_image.mpr ⟨2 * k,
          Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, by ring⟩
      have hsub2 : 2 * n - 4 * k ^ 2 = 2 * (n - 2 * k ^ 2) := by omega
      rw [coeff_squareThetaSeries, ite_eq_right hpos, ite_eq_left hmem, hsub2, coeff_expand_mul,
        coeff_allSeries]
    · intro i hi hmiss
      by_cases hd : 2 ∣ i
      · have hi0 : i ≠ 0 := fun h0 => hmiss (h0 ▸ Finset.mem_insert_self _ _)
        rw [coeff_squareThetaSeries, ite_eq_right hi0]
        split_ifs with hsq
        · exfalso
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hsq
          have hm_ev : Even m := Nat.even_pow.mp (even_iff_two_dvd.mpr hd) |>.1
          obtain ⟨k, rfl⟩ := hm_ev
          have hi' := Finset.mem_range.mp hi
          have hk0 : k ≠ 0 := by rintro rfl; simp at hi0
          have hsq4 : (k + k) ^ 2 = 4 * k ^ 2 := by ring
          have hle : 2 * k ^ 2 ≤ n := by omega
          have hkn : k ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans (by omega)
          exact hmiss (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkn⟩, hle⟩, hsq4.symm⟩))
        · simp
      · have hnd : ¬ 2 ∣ (2 * n - i) := by
          have := Finset.mem_range.mp hi
          omega
        rw [coeff_expand_of_not_dvd _ _ _ hnd, mul_zero]
  rw [hsum] at h
  exact_mod_cast h

open overpartitionsOddPartsComplete in
/-- **Overpartitions into odd parts from partitions with no part congruent to 2 modulo 4.**
Let $\mathrm{po}(m)$ be the number of overpartitions of $m$ into odd parts and $P_2(m)$ the
number of partitions of $m$ with no part congruent to $2$ modulo $4$. For every natural
number $n$, $\mathrm{po}(n) = \sum_k P_2(n - k(k+1)/2)$, the sum running over the natural
numbers $k$ with $k(k+1)/2 \le n$.

The case $n = 0$ is included: there both sides equal $1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 11 (`integers-2026-A60-thm-11`). -/
public theorem overpartitionOdd_eq_sum_partsNotTwoModFour_triangular (n : ℕ) :
    overpartitionOddPartsCount n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        partsNotTwoModFourCount (n - k * (k + 1) / 2) := by
  simp_rw [partsNotTwoModFourCount_eq_distinctOddPartsCount]
  exact overpartitionOdd_eq_sum_distinctOddParts_triangular n

/-- **Overpartitions into odd parts and partitions into distinct parts.** Write $\mathrm{po}(m)$
for the number of overpartitions of $m$ into odd parts and $\mathrm{pd}(m)$ for the number of
partitions of $m$ into distinct parts. For every natural number $n$,
$\sum_{k \ge 0,\ k(k+1)/2 \le n} (-1)^{\lceil k/2 \rceil} \, \mathrm{po}(n - k(k+1)/2) =
\sum_{k \in \mathbb{Z},\ k(3k+1) \le n} (-1)^k \, \mathrm{pd}(n - k(3k+1))$.

The sum on the left runs over $k \ge 0$ only. Taken over all integers $k$ it would double, since
$k$ and $-1 - k$ give the same term, and the identity would fail at $n = 0$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 14 (`integers-2026-A60-thm-14`). -/
public theorem overpartitionOdd_triangular_sum_eq_distincts (n : ℕ) :
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        (-1 : ℤ) ^ ((k + 1) / 2) * (overpartitionOddPartsCount (n - k * (k + 1) / 2) : ℤ)
      = ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) ≤ (n : ℤ)),
          (-1 : ℤ) ^ k.natAbs
            * ((Nat.Partition.distincts (n - (k * (3 * k + 1)).toNat)).card : ℤ) :=
  (overpartitionOdd_triangular_recurrence n).trans (distincts_pentagonal_recurrence n).symm

end

end MetaMathlibExt
