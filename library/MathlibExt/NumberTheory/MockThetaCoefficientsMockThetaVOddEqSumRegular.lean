/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import MathlibExt.NumberTheory.MockThetaCoefficients
public import MathlibExt.NumberTheory.MockThetaCoefficientsEulerProductPDissection
public import MathlibExt.NumberTheory.MockThetaCoefficientsEulerProductCubePDissection
public import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaVCoeffSixMulAddFiveModThree
public import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaVSixMulAddFiveEqSumRegular
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.GaussianBinomial

/-!
# A sum formula for the odd coefficients of the mock theta function `v`

The coefficient formula `MetaMathlibExt.mockThetaV_odd_eq_sum_regular` expresses each odd
coefficient as a finite sum of coefficients of the regular-partition series `f₄ / f₁`.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Theorem 3.
-/

open PowerSeries MathlibExt

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct

open scoped PowerSeries.WithPiTopology

private theorem monomial_summable {ι : Type*} (e : ι → ℕ) (g : ι → ℤ⟦X⟧)
    (he : ∀ n, {i | e i ≤ n}.Finite) : Summable (fun i => X ^ e i * g i) := by
  apply (WithPiTopology.summable_iff_summable_coeff ℤ).mpr
  intro n
  apply summable_of_hasFiniteSupport
  apply (he n).subset
  intro i hi
  by_contra h
  change ¬ e i ≤ n at h
  exact hi (by simp [coeff_X_pow_mul', h])

private theorem coeff_tsum_of_summable {ι : Type*} (f : ι → ℤ⟦X⟧)
    (hf : Summable f) (n : ℕ) : coeff n (∑' i, f i) = ∑' i, coeff n (f i) := by
  exact ((WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hf.hasSum n).tsum_eq.symm

private noncomputable def reciprocalPochhammer (d n : ℕ) : ℤ⟦X⟧ :=
  invOfUnit (qPochFin (X ^ d : ℤ⟦X⟧) n) 1

private theorem pochhammer_reciprocal (d n : ℕ) (hd : d ≠ 0) :
    qPochFin (X ^ d : ℤ⟦X⟧) n * reciprocalPochhammer d n = 1 := by
  apply mul_invOfUnit
  simp [qPochFin, hd]

private theorem reciprocalPochhammer_zero (d : ℕ) : reciprocalPochhammer d 0 = 1 := by
  have h := mul_invOfUnit (1 : ℤ⟦X⟧) 1 (by simp)
  simpa [reciprocalPochhammer, qPochFin] using h

private theorem reciprocalPochhammer_step (d n : ℕ) (hd : d ≠ 0) :
    (1 - X ^ (d * (n + 1))) * reciprocalPochhammer d (n + 1) =
      reciprocalPochhammer d n := by
  have hu := pochhammer_reciprocal d (n + 1) hd
  have hv := pochhammer_reciprocal d n hd
  have hne : qPochFin (X ^ d : ℤ⟦X⟧) n ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [qPochFin, hd] at this
  apply mul_left_cancel₀ hne
  rw [← mul_assoc, pow_mul, ← qPochFin_succ, hu, hv]

private theorem index_le_choose (n : ℕ) : n ≤ n.choose 2 + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases n <;> simp_all

private noncomputable def eulerSummand (ε : ℤ) (a d n : ℕ) : ℤ⟦X⟧ :=
  X ^ (d * n.choose 2 + a * n) * (C (ε ^ n) * reciprocalPochhammer d n)

private theorem summable_eulerSummand (ε : ℤ) (a d : ℕ) (hd : d ≠ 0) :
    Summable (eulerSummand ε a d) := by
  apply monomial_summable
  intro m
  apply (Finset.range (m + 2)).finite_toSet.subset
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_range]
  have hbound := index_le_choose n
  have hmul : n.choose 2 ≤ d * n.choose 2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd)
  change d * n.choose 2 + a * n ≤ m at hn
  omega

private noncomputable def eulerSum (ε : ℤ) (a d : ℕ) : ℤ⟦X⟧ :=
  ∑' n, eulerSummand ε a d n

private theorem eulerSummand_difference (ε : ℤ) (a d n : ℕ) (hd : d ≠ 0) :
    eulerSummand ε a d (n + 1) - eulerSummand ε (a + d) d (n + 1) =
      C ε * X ^ a * eulerSummand ε (a + d) d n := by
  have he : d * (n + 1).choose 2 + a * (n + 1) =
      a + (d * n.choose 2 + (a + d) * n) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    ring
  have he' : d * (n + 1).choose 2 + (a + d) * (n + 1) =
      d * (n + 1).choose 2 + a * (n + 1) + d * (n + 1) := by ring
  simp only [eulerSummand, he', pow_add]
  calc
    _ = X ^ (d * (n + 1).choose 2 + a * (n + 1)) * C (ε ^ (n + 1)) *
        ((1 - X ^ (d * (n + 1))) * reciprocalPochhammer d (n + 1)) := by
      simp only [pow_add]
      ring
    _ = _ := by
      rw [reciprocalPochhammer_step d n hd, he, pow_add, pow_succ, map_mul]
      ring

private theorem eulerSum_step (ε : ℤ) (a d : ℕ) (hd : d ≠ 0) :
    eulerSum ε a d = (1 + C ε * X ^ a) * eulerSum ε (a + d) d := by
  have hs := summable_eulerSummand ε a d hd
  have ht := summable_eulerSummand ε (a + d) d hd
  have hu := (hs.sub ht).tsum_eq_zero_add
  have hzero : eulerSummand ε a d 0 - eulerSummand ε (a + d) d 0 = 0 := by
    simp [eulerSummand, reciprocalPochhammer_zero]
  rw [hzero, zero_add] at hu
  have hdiff : eulerSum ε a d - eulerSum ε (a + d) d =
      C ε * X ^ a * eulerSum ε (a + d) d := by
    rw [eulerSum, eulerSum, ← hs.tsum_sub ht, hu]
    simp_rw [eulerSummand_difference ε a d _ hd]
    exact ht.tsum_mul_left _
  linear_combination hdiff

private theorem eulerSum_low (ε : ℤ) (a d m : ℕ) (hd : d ≠ 0) (hm : m < a) :
    coeff m (eulerSum ε a d) = coeff m 1 := by
  rw [eulerSum, coeff_tsum_of_summable _ (summable_eulerSummand ε a d hd)]
  rw [tsum_eq_single 0]
  · simp [eulerSummand, reciprocalPochhammer_zero]
  · intro n hn
    have he : m < d * n.choose 2 + a * n := by
      have hmul : a ≤ a * n := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)
      omega
    simp [eulerSummand, coeff_X_pow_mul', he.not_ge]

private theorem eulerSum_prefix (ε : ℤ) (a d n : ℕ) (hd : d ≠ 0) :
    (∏ k ∈ Finset.range n, (1 + C ε * X ^ (a + d * k))) *
        eulerSum ε (a + d * n) d = eulerSum ε a d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_assoc,
      show a + d * (n + 1) = (a + d * n) + d by ring,
      ← eulerSum_step ε (a + d * n) d hd]
    exact ih

private theorem eulerSum_prefix_tendsto (ε : ℤ) (a d : ℕ) (hd : d ≠ 0) :
    Filter.Tendsto (fun n => ∏ k ∈ Finset.range n, (1 + C ε * X ^ (a + d * k)))
      Filter.atTop (nhds (eulerSum ε a d)) := by
  apply (WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mpr
  intro m
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop (m + 1)] with n hn
  let P : ℤ⟦X⟧ := ∏ k ∈ Finset.range n, (1 + C ε * X ^ (a + d * k))
  have hlow : X ^ (a + d * n) ∣ eulerSum ε (a + d * n) d - 1 := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [map_sub, eulerSum_low ε (a + d * n) d j hd hj, sub_self]
  have hdiff : X ^ (a + d * n) ∣ eulerSum ε a d - P := by
    rw [← eulerSum_prefix ε a d n hd]
    change X ^ (a + d * n) ∣ P * eulerSum ε (a + d * n) d - P
    rw [← mul_sub_one]
    exact dvd_mul_of_dvd_right hlow P
  have hm : m < a + d * n := by
    have hmul : n ≤ d * n := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd)
    omega
  have hcoeff := X_pow_dvd_iff.mp hdiff m hm
  rw [map_sub, sub_eq_zero] at hcoeff
  exact hcoeff

private theorem eulerSum_eq_tprod (ε : ℤ) (a d : ℕ) (hd : d ≠ 0)
    (hp : Multipliable (fun k : ℕ => (1 : ℤ⟦X⟧) + C ε * X ^ (a + d * k))) :
    eulerSum ε a d = ∏' k : ℕ, (1 + C ε * X ^ (a + d * k)) := by
  exact tendsto_nhds_unique (eulerSum_prefix_tendsto ε a d hd) hp.hasProd.tendsto_prod_nat

private theorem twice_choose_add (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private theorem cast_natAbs_sq (z : ℤ) : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by
  simp [sq_abs]

private noncomputable def squareSummand (ε : ℤ) (z : ℤ) (n : ℕ) : ℤ⟦X⟧ :=
  X ^ (((n : ℤ) - z).natAbs ^ 2) * (C (ε ^ n) * reciprocalPochhammer 2 n)

private theorem summable_squareSummand (ε : ℤ) (z : ℤ) : Summable (squareSummand ε z) := by
  apply monomial_summable
  intro m
  apply (Finset.range (m + z.natAbs + 2)).finite_toSet.subset
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_range]
  change ((n : ℤ) - z).natAbs ^ 2 ≤ m at hn
  have hsq : ((n : ℤ) - z) ^ 2 ≤ m := by
    rw [← cast_natAbs_sq]
    exact_mod_cast hn
  have hz : z ≤ z.natAbs := Int.le_natAbs
  have hlinear : (n : ℤ) - z ≤ m + 1 := by
    nlinarith [sq_nonneg ((n : ℤ) - z - 1)]
  exact_mod_cast (show (n : ℤ) < m + z.natAbs + 2 by omega)

private noncomputable def squareSum (ε : ℤ) (z : ℤ) : ℤ⟦X⟧ :=
  ∑' n, squareSummand ε z n

private theorem squareSum_zero (ε : ℤ) : squareSum ε 0 = eulerSum ε 1 2 := by
  apply tsum_congr
  intro n
  simp only [squareSummand, sub_zero, Int.natAbs_natCast, eulerSummand, one_mul]
  rw [twice_choose_add]

private theorem squareSummand_negative (ε : ℤ) (n k : ℕ) :
    squareSummand ε (-((n : ℤ) + 1)) k =
      X ^ ((n + 1) ^ 2) * eulerSummand ε (2 * n + 3) 2 k := by
  have he : ((k : ℤ) - (-((n : ℤ) + 1))).natAbs ^ 2 =
      (n + 1) ^ 2 + (2 * k.choose 2 + (2 * n + 3) * k) := by
    apply Nat.cast_injective (R := ℤ)
    rw [cast_natAbs_sq]
    push_cast
    have hk := congrArg (fun t : ℕ => (t : ℤ)) (twice_choose_add k)
    push_cast at hk
    nlinarith [hk]
  simp only [squareSummand, eulerSummand, he, pow_add]
  ring

private theorem squareSum_negative (ε : ℤ) (n : ℕ) :
    squareSum ε (-((n : ℤ) + 1)) = X ^ ((n + 1) ^ 2) * eulerSum ε (2 * n + 3) 2 := by
  simp only [squareSum, squareSummand_negative]
  exact (summable_eulerSummand ε (2 * n + 3) 2 two_ne_zero).tsum_mul_left _

private theorem squareSummand_zero (ε : ℤ) (n : ℕ) :
    squareSummand ε n 0 = X ^ (n ^ 2) := by
  simp [squareSummand, reciprocalPochhammer_zero]

private theorem squareSummand_step (ε : ℤ) (n k : ℕ) :
    C ε * squareSummand ε n k = squareSummand ε (n + 1 : ℕ) (k + 1) -
      X ^ (2 * n + 1) * squareSummand ε n (k + 1) := by
  have he : (2 * n + 1) + (((k + 1 : ℕ) : ℤ) - n).natAbs ^ 2 =
      ((k : ℤ) - n).natAbs ^ 2 + 2 * (k + 1) := by
    apply Nat.cast_injective (R := ℤ)
    push_cast [sq_abs]
    ring
  have hsub : ((k + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = (k : ℤ) - n := by
    push_cast
    ring
  simp only [squareSummand, hsub]
  rw [← mul_assoc (X ^ (2 * n + 1)), ← pow_add, he, pow_add]
  have hr := reciprocalPochhammer_step 2 k two_ne_zero
  rw [pow_succ, map_mul, ← hr]
  ring

private theorem squareSum_step (ε : ℤ) (n : ℕ) :
    squareSum ε (n + 1 : ℕ) = (C ε + X ^ (2 * n + 1)) * squareSum ε n := by
  have hs := summable_squareSummand ε (n : ℤ)
  have ht := summable_squareSummand ε ((n + 1 : ℕ) : ℤ)
  have hs' : Summable (fun k => squareSummand ε n (k + 1)) :=
    hs.comp_injective (by intro a b h; exact Nat.add_right_cancel h)
  have ht' : Summable (fun k => squareSummand ε (n + 1 : ℕ) (k + 1)) :=
    ht.comp_injective (by intro a b h; exact Nat.add_right_cancel h)
  have hsum : C ε * squareSum ε n =
      (∑' k, squareSummand ε (n + 1 : ℕ) (k + 1)) -
        X ^ (2 * n + 1) * ∑' k, squareSummand ε n (k + 1) := by
    rw [squareSum, ← hs.tsum_mul_left]
    simp_rw [squareSummand_step]
    rw [ht'.tsum_sub (hs'.mul_left _), hs'.tsum_mul_left]
  have hfirst := hs.tsum_eq_zero_add
  have hsecond := ht.tsum_eq_zero_add
  rw [squareSummand_zero] at hfirst hsecond
  change squareSum ε n = _ at hfirst
  change squareSum ε (n + 1 : ℕ) = _ at hsecond
  rw [show (n + 1) ^ 2 = (2 * n + 1) + n ^ 2 by ring, pow_add] at hsecond
  linear_combination -hsum - X ^ (2 * n + 1) * hfirst + hsecond

private theorem squareSum_natural (ε : ℤ) (n : ℕ) :
    squareSum ε n =
      (∏ k ∈ Finset.range n, (C ε + X ^ (2 * k + 1))) * eulerSum ε 1 2 := by
  induction n with
  | zero => simp [squareSum_zero]
  | succ n ih =>
    rw [squareSum_step, ih, Finset.prod_range_succ]
    ring

private noncomputable def reciprocalSeries (d : ℕ) : PowerSeries ℤ⟦X⟧ :=
  PowerSeries.mk (reciprocalPochhammer d)

private theorem reciprocalSeries_step (d : ℕ) (hd : d ≠ 0) :
    (1 - X : PowerSeries ℤ⟦X⟧) * reciprocalSeries d =
      rescale (X ^ d : ℤ⟦X⟧) (reciprocalSeries d) := by
  ext1 n
  cases n with
  | zero => simp [reciprocalSeries, reciprocalPochhammer_zero]
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_rescale, reciprocalSeries,
      coeff_mk, ← pow_mul]
    linear_combination reciprocalPochhammer_step d n hd

private theorem quadratic_rec_unique (d : ℕ) (hd : d ≠ 0)
    (F G : PowerSeries ℤ⟦X⟧)
    (hF : (1 - X ^ 2) * F = rescale (X ^ d : ℤ⟦X⟧) F)
    (hG : (1 - X ^ 2) * G = rescale (X ^ d : ℤ⟦X⟧) G)
    (hzero : coeff 0 F = coeff 0 G) : F = G := by
  ext1 n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simpa [hn] using hzero
    have hcF := congrArg (coeff n) hF
    have hcG := congrArg (coeff n) hG
    simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_rescale, ← pow_mul] at hcF hcG
    have hshift : (if 2 ≤ n then coeff (n - 2) F else 0) =
        (if 2 ≤ n then coeff (n - 2) G else 0) := by
      split_ifs with h
      · exact ih (n - 2) (by omega)
      · rfl
    have hne : (1 - X ^ (d * n) : ℤ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      simp [hd, hn] at hc
    apply mul_left_cancel₀ hne
    linear_combination hcF - hcG + hshift

private theorem reciprocalSeries_signed_product :
    reciprocalSeries 2 * rescale (-1 : ℤ⟦X⟧) (reciprocalSeries 2) =
      expand 2 two_ne_zero (reciprocalSeries 4) := by
  let U := reciprocalSeries 2
  let V := U * rescale (-1 : ℤ⟦X⟧) U
  let E := expand 2 two_ne_zero (reciprocalSeries 4)
  have hU := reciprocalSeries_step 2 two_ne_zero
  change (1 - X) * U = rescale (X ^ 2 : ℤ⟦X⟧) U at hU
  have hminus : (1 + X) * rescale (-1 : ℤ⟦X⟧) U =
      rescale (X ^ 2 : ℤ⟦X⟧) (rescale (-1 : ℤ⟦X⟧) U) := by
    have h := congrArg (rescale (-1 : ℤ⟦X⟧)) hU
    simpa only [map_mul, map_sub, map_one, rescale_neg_one_X, sub_neg_eq_add,
      rescale_rescale, mul_comm] using h
  have hV : (1 - X ^ 2) * V = rescale (X ^ 2 : ℤ⟦X⟧) V := by
    calc
      _ = ((1 - X) * U) * ((1 + X) * rescale (-1 : ℤ⟦X⟧) U) := by dsimp [V]; ring
      _ = _ := by rw [hU, hminus, ← map_mul]
  have hcomm : expand 2 two_ne_zero
      (rescale (X ^ 4 : ℤ⟦X⟧) (reciprocalSeries 4)) =
      rescale (X ^ 2 : ℤ⟦X⟧) E := by
    ext1 n
    simp only [E, coeff_expand, coeff_rescale]
    split_ifs with h
    · have he : 4 * (n / 2) = 2 * n := by omega
      simp only [← pow_mul, he]
    · simp
  have hE := congrArg (expand 2 two_ne_zero) (reciprocalSeries_step 4 (by decide))
  simp only [map_mul, map_sub, map_one, expand_X] at hE
  rw [hcomm] at hE
  exact quadratic_rec_unique 2 two_ne_zero V E hV hE (by
    simp [V, U, E, reciprocalSeries, reciprocalPochhammer_zero, coeff_mul, coeff_rescale,
      coeff_expand])

private theorem reciprocalPochhammer_convolution (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n,
      reciprocalPochhammer 2 p.1 * ((-1) ^ p.2 * reciprocalPochhammer 2 p.2)) =
      if 2 ∣ n then reciprocalPochhammer 4 (n / 2) else 0 := by
  have h := congrArg (coeff n) reciprocalSeries_signed_product
  simpa only [coeff_mul, coeff_rescale, reciprocalSeries, coeff_mk, coeff_expand] using h

private theorem eulerSum_hasProd (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (a d : ℕ) (hd : d ≠ 0) :
    HasProd (fun k : ℕ => (1 : ℤ⟦X⟧) + C ε * X ^ (a + d * k)) (eulerSum ε a d) := by
  have hp : Multipliable (fun k : ℕ => (1 : ℤ⟦X⟧) + C ε * X ^ (a + d * k)) := by
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ
    have hg : Filter.Tendsto (fun k : ℕ => (a + d * k : ℕ)) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop_mono _ Filter.tendsto_id
      intro k
      change k ≤ a + d * k
      have hk := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hd)
      omega
    have he := ENat.tendsto_natCast_nhds_top.comp hg
    rcases hε with rfl | rfl <;>
      simpa only [Function.comp_def, map_one, map_neg, one_mul, neg_one_mul,
        order_neg, order_X_pow] using he
  rw [eulerSum_eq_tprod ε a d hd hp]
  exact hp.hasProd

private noncomputable def commonProduct : ℤ⟦X⟧ := eulerSum 1 1 2 * eulerSum (-1) 1 2

private theorem commonProduct_mul_four : commonProduct * 𝔣 4 = 𝔣 2 := by
  have hplus := eulerSum_hasProd 1 (Or.inl rfl) 1 2 two_ne_zero
  have hminus := eulerSum_hasProd (-1) (Or.inr rfl) 1 2 two_ne_zero
  have hR : HasProd (fun k : ℕ => (1 : ℤ⟦X⟧) - X ^ (4 * k + 2)) commonProduct := by
    apply (hplus.mul hminus).congr_fun
    intro k
    simp only [map_one, map_neg, one_mul, neg_one_mul, ← sub_eq_add_neg]
    rw [show 4 * k + 2 = (1 + 2 * k) * 2 by ring]
    simp only [pow_mul, pow_two]
    ring
  have hsplit := HasProd.even_mul_odd
    (f := fun k : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * (k + 1)))
    (hR.congr_fun fun k => by congr 2; ring)
    ((hasProd_qEulerProduct 4 (by decide)).congr_fun fun k => by congr 2; ring)
  exact hsplit.unique (hasProd_qEulerProduct 2 two_ne_zero)

private theorem eulerSum_four_mul_four : eulerSum 1 4 4 * 𝔣 4 = 𝔣 8 := by
  have h := (eulerSum_hasProd 1 (Or.inl rfl) 4 4 (by decide)).mul
    (hasProd_qEulerProduct 4 (by decide))
  apply h.unique
  apply (hasProd_qEulerProduct 8 (by decide)).congr_fun
  intro k
  simp only [map_one, one_mul]
  rw [show 4 + 4 * k = 4 * (k + 1) by ring,
    show 8 * (k + 1) = (4 * (k + 1)) * 2 by ring]
  simp only [pow_mul, pow_two]
  ring

private theorem commonProduct_ne_zero : commonProduct ≠ 0 := by
  intro h
  have hc := congrArg constantCoeff h
  simp only [commonProduct, map_mul, map_zero] at hc
  simp only [← coeff_zero_eq_constantCoeff] at hc
  rw [eulerSum_low 1 1 2 0 two_ne_zero (by decide),
    eulerSum_low (-1) 1 2 0 two_ne_zero (by decide)] at hc
  norm_num at hc

private theorem commonProduct_regular :
    commonProduct * expand 2 two_ne_zero (𝔣 4 * invOfUnit (𝔣 1) 1) = eulerSum 1 4 4 := by
  have hfour : 𝔣 4 ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp [constantCoeff_qEulerProduct (by decide : 1 ≤ 4)] at hc
  have hB : (𝔣 4 * invOfUnit (𝔣 1) 1) * 𝔣 1 = 𝔣 4 := by
    rw [mul_right_comm, mul_assoc, mul_invOfUnit (𝔣 1) 1
      (constantCoeff_qEulerProduct le_rfl), mul_one]
  have hE := congrArg (expand 2 two_ne_zero) hB
  rw [map_mul, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
    expand_qEulerProduct 2 4 two_ne_zero (by decide), mul_one] at hE
  apply mul_right_cancel₀ hfour
  rw [mul_right_comm, commonProduct_mul_four, mul_comm (𝔣 2), hE,
    eulerSum_four_mul_four]

private noncomputable def squarePair (z : ℤ) (p : ℕ × ℕ) : ℤ⟦X⟧ :=
  squareSummand 1 z p.1 * squareSummand (-1) (-z - 1) p.2

private theorem summable_squarePair : Summable (fun q : ℤ × ℕ × ℕ => squarePair q.1 q.2) := by
  have hs : Summable (fun q : ℤ × ℕ × ℕ =>
      X ^ (((q.2.1 : ℤ) - q.1).natAbs ^ 2 + ((q.2.2 : ℤ) + q.1 + 1).natAbs ^ 2) *
        (C ((-1 : ℤ) ^ q.2.2) * reciprocalPochhammer 2 q.2.1 *
          reciprocalPochhammer 2 q.2.2)) := by
    apply monomial_summable
    intro m
    apply ((Set.finite_Icc (-((m : ℤ) + 2)) (m + 2)).prod
      ((Set.finite_Iic (2 * m + 4)).prod (Set.finite_Iic (2 * m + 4)))).subset
    rintro ⟨z, k, i⟩ h
    change ((k : ℤ) - z).natAbs ^ 2 + ((i : ℤ) + z + 1).natAbs ^ 2 ≤ m at h
    have hx : ((k : ℤ) - z) ^ 2 ≤ m := by
      rw [← cast_natAbs_sq]
      exact_mod_cast (show ((k : ℤ) - z).natAbs ^ 2 ≤ m by omega)
    have hy : ((i : ℤ) + z + 1) ^ 2 ≤ m := by
      rw [← cast_natAbs_sq]
      exact_mod_cast (show ((i : ℤ) + z + 1).natAbs ^ 2 ≤ m by omega)
    have hxlo : -(m : ℤ) - 1 ≤ (k : ℤ) - z := by
      nlinarith [sq_nonneg ((k : ℤ) - z + 1)]
    have hxhi : (k : ℤ) - z ≤ m + 1 := by
      nlinarith [sq_nonneg ((k : ℤ) - z - 1)]
    have hylo : -(m : ℤ) - 1 ≤ (i : ℤ) + z + 1 := by
      nlinarith [sq_nonneg ((i : ℤ) + z + 2)]
    have hyhi : (i : ℤ) + z + 1 ≤ m + 1 := by
      nlinarith [sq_nonneg ((i : ℤ) + z)]
    simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
    constructor
    · constructor <;> omega
    · constructor <;> omega
  apply hs.congr
  rintro ⟨z, k, i⟩
  simp only [squarePair, squareSummand, one_pow, map_one, pow_add]
  rw [show (i : ℤ) - (-z - 1) = (i : ℤ) + z + 1 by ring]
  ac_rfl

private theorem summable_squarePair_fixed (z : ℤ) :
    Summable (fun p : ℕ × ℕ => squareSummand 1 z p.1 *
      squareSummand (-1) (-z - 1) p.2) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ => (z, p)) := by
    intro a b h
    exact (Prod.mk.inj h).2
  simpa only [squarePair, Function.comp_def] using summable_squarePair.comp_injective hinj

private theorem squareSum_mul (z : ℤ) :
    squareSum 1 z * squareSum (-1) (-z - 1) = ∑' p : ℕ × ℕ, squarePair z p := by
  unfold squareSum squarePair
  exact (summable_squareSummand 1 z).tsum_mul_tsum
    (summable_squareSummand (-1) (-z - 1)) (summable_squarePair_fixed z)

private def translateFirst {α : Type*} (f : α → ℤ) : ℤ × α ≃ ℤ × α where
  toFun p := (p.1 + f p.2, p.2)
  invFun p := (p.1 - f p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

set_option maxHeartbeats 800000 in
-- Expanding both square summands takes additional time to elaborate.
private theorem squarePair_translate (z : ℤ) (k i : ℕ) :
    squarePair (z + k) (k, i) =
      X ^ (z.natAbs ^ 2 + ((((k + i : ℕ) : ℤ) + z + 1).natAbs ^ 2)) *
        (C ((-1 : ℤ) ^ i) * reciprocalPochhammer 2 k * reciprocalPochhammer 2 i) := by
  simp only [squarePair, squareSummand, one_pow, map_one]
  rw [show (k : ℤ) - (z + k) = -z by ring, Int.natAbs_neg,
    show (i : ℤ) - (-(z + k) - 1) = ((k + i : ℕ) : ℤ) + z + 1 by push_cast; ring,
    pow_add]
  ac_rfl

private noncomputable def regroupedSquare (z : ℤ) (t : ℕ) : ℤ⟦X⟧ :=
  X ^ (z.natAbs ^ 2 + ((((2 * t : ℕ) : ℤ) + z + 1).natAbs ^ 2)) *
    reciprocalPochhammer 4 t

set_option maxHeartbeats 800000 in
-- Reindexing the double sum over finite antidiagonals takes additional elaboration time.
private theorem squarePair_regroup (z : ℤ)
    (hs : Summable (fun p : ℕ × ℕ => squarePair (z + p.1) p)) :
    (∑' p : ℕ × ℕ, squarePair (z + p.1) p) = ∑' t : ℕ, regroupedSquare z t := by
  let e := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd :
    (Σ n : ℕ, {p // p ∈ Finset.antidiagonal n}) ≃ ℕ × ℕ)
  have hsigma := hs.comp_injective e.injective
  have hgroup (N : ℕ) : (∑ p ∈ Finset.antidiagonal N, squarePair (z + p.1) p) =
      X ^ (z.natAbs ^ 2 + (((N : ℤ) + z + 1).natAbs ^ 2)) *
        (if 2 ∣ N then reciprocalPochhammer 4 (N / 2) else 0) := by
    rw [← reciprocalPochhammer_convolution, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hN := Finset.mem_antidiagonal.mp hp
    rw [squarePair_translate, hN]
    simp only [map_pow, map_neg, map_one]
    ac_rfl
  have htotal : (∑' p : ℕ × ℕ, squarePair (z + p.1) p) =
      ∑' N : ℕ, ∑ p ∈ Finset.antidiagonal N, squarePair (z + p.1) p := by
    rw [← e.tsum_eq (fun p : ℕ × ℕ => squarePair (z + p.1) p)]
    change (∑' q, ((fun p : ℕ × ℕ => squarePair (z + p.1) p) ∘ e) q) = _
    rw [hsigma.tsum_sigma' (fun N => (hasSum_fintype _).summable)]
    apply tsum_congr
    intro N
    rw [← Finset.tsum_subtype (Finset.antidiagonal N)]
    rfl
  have hNs : Summable (fun N : ℕ => ∑ p ∈ Finset.antidiagonal N, squarePair (z + p.1) p) := by
    convert hsigma.sigma using 1
    ext1 N
    rw [← Finset.tsum_subtype (Finset.antidiagonal N)]
    rfl
  let f (N : ℕ) : ℤ⟦X⟧ := X ^ (z.natAbs ^ 2 + (((N : ℤ) + z + 1).natAbs ^ 2)) *
    (if 2 ∣ N then reciprocalPochhammer 4 (N / 2) else 0)
  have hf : Summable f := hNs.congr hgroup
  have he : Function.Injective (fun t : ℕ => 2 * t) := by intro a b h; dsimp only at h; omega
  have ho : Function.Injective (fun t : ℕ => 2 * t + 1) := by intro a b h; dsimp only at h; omega
  rw [htotal]
  simp_rw [hgroup]
  change ∑' N, f N = _
  rw [← tsum_even_add_odd (hf.comp_injective he) (hf.comp_injective ho)]
  have hodd : ∀ t, f (2 * t + 1) = 0 := by
    intro t
    simp only [f, ite_eq_right (show ¬ 2 ∣ 2 * t + 1 by omega), mul_zero]
  simp_rw [hodd, tsum_zero, add_zero]
  apply tsum_congr
  intro t
  simp [f, regroupedSquare, Nat.mul_comm]

private noncomputable def oddProduct (ε : ℤ) (n : ℕ) : ℤ⟦X⟧ :=
  ∏ k ∈ Finset.range n, (1 + C ε * X ^ (2 * k + 1))

private theorem oddProduct_constant (ε : ℤ) (n : ℕ) : constantCoeff (oddProduct ε n) = 1 := by
  simp [oddProduct]

private theorem oddProduct_inv (ε : ℤ) (n : ℕ) :
    oddProduct ε n * invOfUnit (oddProduct ε n) 1 = 1 :=
  mul_invOfUnit _ _ (oddProduct_constant ε n)

private theorem oddProduct_prefix (ε : ℤ) (n : ℕ) :
    oddProduct ε n * eulerSum ε (2 * n + 1) 2 = eulerSum ε 1 2 := by
  simpa only [oddProduct, add_comm 1] using eulerSum_prefix ε 1 2 n two_ne_zero

private theorem oddProduct_tail (ε : ℤ) (n : ℕ) :
    eulerSum ε 1 2 * invOfUnit (oddProduct ε n) 1 = eulerSum ε (2 * n + 1) 2 := by
  rw [← oddProduct_prefix ε n, mul_right_comm, oddProduct_inv, one_mul]

private theorem squareSum_pos_nat (n : ℕ) :
    squareSum 1 n = oddProduct 1 n * eulerSum 1 1 2 := by
  simpa [oddProduct] using squareSum_natural 1 n

private theorem squareSum_neg_nat (n : ℕ) :
    squareSum (-1) n = C ((-1 : ℤ) ^ n) * oddProduct (-1) n * eulerSum (-1) 1 2 := by
  rw [squareSum_natural]
  have hp : (∏ k ∈ Finset.range n, (C (-1 : ℤ) + X ^ (2 * k + 1))) =
      C ((-1 : ℤ) ^ n) * oddProduct (-1) n := by
    simp only [oddProduct, map_pow, map_neg, map_one]
    have hc : (-1 : ℤ⟦X⟧) ^ n = ∏ k ∈ Finset.range n, (-1 : ℤ⟦X⟧) := by simp
    rw [hc, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    ring
  rw [hp]

private noncomputable def vTerm (n : ℕ) : ℤ⟦X⟧ :=
  X ^ ((n + 1) ^ 2) *
    (oddProduct 1 n * invOfUnit (oddProduct (-1) (n + 1)) 1)

private theorem summable_vTerm : Summable vTerm := by
  apply monomial_summable
  intro m
  apply (Finset.range (m + 1)).finite_toSet.subset
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_range]
  change (n + 1) ^ 2 ≤ m at hn
  nlinarith

private theorem v_eq_tsum : mockThetaV = ∑' n, vTerm n := by
  ext1 m
  rw [coeff_tsum_of_summable _ summable_vTerm]
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · simp only [mockThetaV, coeff_mk, map_sum, vTerm, oddProduct, map_one, map_neg,
      one_mul, neg_one_mul, ← sub_eq_add_neg, mul_assoc]
  · intro n hn
    have he : m < (n + 1) ^ 2 := by
      simp only [Finset.mem_range, not_lt] at hn
      nlinarith
    simp [vTerm, coeff_X_pow_mul', he.not_ge]

private theorem rescale_oddProduct (ε : ℤ) (n : ℕ) :
    rescale (-1 : ℤ) (oddProduct ε n) = oddProduct (-ε) n := by
  have hc : rescale (-1 : ℤ) (C ε) = C ε := by
    ext1 m
    simp
  simp only [oddProduct, map_prod]
  apply Finset.prod_congr rfl
  intro k _
  rw [map_add, map_one, map_mul, hc, map_pow, rescale_neg_one_X,
    Odd.neg_pow ⟨k, rfl⟩, map_neg]
  ring

private theorem rescale_oddProduct_inv (n : ℕ) :
    rescale (-1 : ℤ) (invOfUnit (oddProduct (-1) n) 1) =
      invOfUnit (oddProduct 1 n) 1 := by
  apply mul_left_cancel₀ (show oddProduct 1 n ≠ 0 from by
    intro h
    have hc := congrArg constantCoeff h
    rw [oddProduct_constant, map_zero] at hc
    exact one_ne_zero hc)
  rw [oddProduct_inv]
  have h := congrArg (rescale (-1 : ℤ)) (oddProduct_inv (-1) n)
  simpa only [map_mul, map_one, rescale_oddProduct, neg_neg] using h

private theorem rescale_vTerm (n : ℕ) :
    rescale (-1 : ℤ) (vTerm n) =
      -C ((-1 : ℤ) ^ n) * X ^ ((n + 1) ^ 2) *
        (oddProduct (-1) n * invOfUnit (oddProduct 1 (n + 1)) 1) := by
  have hs : (-1 : ℤ) ^ ((n + 1) ^ 2) = (-1) ^ (n + 1) := by
    rw [pow_two, pow_mul]
    rcases neg_one_pow_eq_or ℤ (n + 1) with hp | hp <;> simp [hp]
  have hpar : (-1 : ℤ) ^ ((n + 1) ^ 2) = -((-1 : ℤ) ^ n) := by
    rw [hs, pow_succ, mul_neg_one]
  have hx : rescale (-1 : ℤ) (X ^ ((n + 1) ^ 2)) =
      -C ((-1 : ℤ) ^ n) * (X : ℤ⟦X⟧) ^ ((n + 1) ^ 2) := by
    rw [map_pow, rescale_X, mul_pow, ← map_pow, hpar, map_neg]
  rw [vTerm, map_mul, map_mul, hx, rescale_oddProduct, rescale_oddProduct_inv]

private theorem squarePair_nonneg (n : ℕ) :
    squareSum 1 n * squareSum (-1) (-((n : ℤ) + 1)) = commonProduct * vTerm n := by
  rw [squareSum_pos_nat, squareSum_negative]
  unfold commonProduct vTerm
  have ht := oddProduct_tail (-1) (n + 1)
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at ht
  calc
    _ = X ^ ((n + 1) ^ 2) * oddProduct 1 n * eulerSum 1 1 2 *
        (eulerSum (-1) 1 2 * invOfUnit (oddProduct (-1) (n + 1)) 1) := by
      rw [ht]
      ring
    _ = _ := by ring

private theorem squarePair_neg (n : ℕ) :
    squareSum 1 (-((n : ℤ) + 1)) * squareSum (-1) n =
      -(commonProduct * rescale (-1 : ℤ) (vTerm n)) := by
  rw [squareSum_negative, squareSum_neg_nat, rescale_vTerm]
  unfold commonProduct
  have ht := oddProduct_tail 1 (n + 1)
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at ht
  calc
    _ = C ((-1 : ℤ) ^ n) * X ^ ((n + 1) ^ 2) * oddProduct (-1) n *
        eulerSum (-1) 1 2 * (eulerSum 1 1 2 * invOfUnit (oddProduct 1 (n + 1)) 1) := by
      rw [ht]
      ring
    _ = _ := by ring

private def signedIndex : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun n => (n : ℤ)) (fun n => -((n : ℤ) + 1))
  invFun z := match z with
    | .ofNat n => .inl n
    | .negSucc n => .inr n
  left_inv n := by cases n <;> rfl
  right_inv z := by cases z <;> rfl

private theorem tsum_signed {f : ℤ → ℤ⟦X⟧} (hf : Summable f) :
    ∑' z, f z = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-((n : ℤ) + 1)) := by
  rw [← signedIndex.tsum_eq f]
  have hs := hf.comp_injective signedIndex.injective
  exact (hs.comp_injective Sum.inl_injective).tsum_sum
    (hs.comp_injective Sum.inr_injective)

private theorem squarePair_total :
    (∑' q : ℤ × ℕ × ℕ, squarePair q.1 q.2) =
      commonProduct * (mockThetaV - rescale (-1 : ℤ) mockThetaV) := by
  have hs := summable_squarePair
  have hf : Summable (fun z : ℤ => squareSum 1 z * squareSum (-1) (-z - 1)) := by
    simpa only [squareSum_mul] using hs.prod
  rw [hs.tsum_prod, ← tsum_congr squareSum_mul, tsum_signed hf]
  have hp (n : ℕ) : squareSum 1 n * squareSum (-1) (-n - 1) = commonProduct * vTerm n := by
    rw [show -(n : ℤ) - 1 = -((n : ℤ) + 1) by omega]
    exact squarePair_nonneg n
  have hn (n : ℕ) : squareSum 1 (-((n : ℤ) + 1)) *
      squareSum (-1) (-(-((n : ℤ) + 1)) - 1) =
        -(commonProduct * rescale (-1 : ℤ) (vTerm n)) := by
    rw [show -(-((n : ℤ) + 1)) - 1 = n by omega]
    exact squarePair_neg n
  simp_rw [hp, hn]
  rw [summable_vTerm.tsum_mul_left, tsum_neg]
  have hr : Summable (fun n => rescale (-1 : ℤ) (vTerm n)) := by
    apply (WithPiTopology.summable_iff_summable_coeff ℤ).mpr
    intro m
    simp only [coeff_rescale]
    exact ((WithPiTopology.summable_iff_summable_coeff ℤ).mp summable_vTerm m).mul_left _
  rw [hr.tsum_mul_left, ← v_eq_tsum]
  have he : (∑' n, rescale (-1 : ℤ) (vTerm n)) = rescale (-1 : ℤ) mockThetaV := by
    ext1 m
    rw [coeff_tsum_of_summable _ hr, coeff_rescale, v_eq_tsum,
      coeff_tsum_of_summable _ summable_vTerm]
    simp only [coeff_rescale]
    exact ((WithPiTopology.summable_iff_summable_coeff ℤ).mp summable_vTerm m).tsum_mul_left _
  rw [he]
  ring

private theorem triangular_nonneg (z : ℤ) : 0 ≤ 2 * z * (z + 1) := by
  by_cases hz : 0 ≤ z
  · positivity
  · have hz' : z ≤ -1 := by omega
    nlinarith

private noncomputable def triangularTerm (z : ℤ) : ℤ⟦X⟧ :=
  X ^ (2 * z * (z + 1)).toNat

private theorem summable_triangularTerm : Summable triangularTerm := by
  change Summable (fun z : ℤ => X ^ (2 * z * (z + 1)).toNat)
  have hs : Summable (fun z : ℤ => X ^ (2 * z * (z + 1)).toNat * (1 : ℤ⟦X⟧)) := by
    apply monomial_summable
    intro m
    apply (Set.finite_Icc (-((m : ℤ) + 2)) (m + 2)).subset
    intro z hz
    have h : 2 * z * (z + 1) ≤ m := by
      rw [← Int.toNat_of_nonneg (triangular_nonneg z)]
      exact_mod_cast hz
    constructor <;> nlinarith [sq_nonneg (z + 1), sq_nonneg (z - 1)]
  simpa only [mul_one] using hs

private theorem regroupedSquare_translate (z : ℤ) (t : ℕ) :
    regroupedSquare (z - t) t = X * triangularTerm z * eulerSummand 1 4 4 t := by
  have he : (z - t).natAbs ^ 2 + (((2 * t : ℕ) : ℤ) + (z - t) + 1).natAbs ^ 2 =
      1 + (2 * z * (z + 1)).toNat + (4 * t.choose 2 + 4 * t) := by
    apply Nat.cast_injective (R := ℤ)
    push_cast [sq_abs, Int.toNat_of_nonneg (triangular_nonneg z)]
    have ht := congrArg (fun u : ℕ => (u : ℤ)) (twice_choose_add t)
    push_cast at ht ⊢
    nlinarith [ht]
  simp only [regroupedSquare, triangularTerm, eulerSummand, he, pow_add, pow_one,
    one_pow, map_one, one_mul]
  ring

private theorem squarePair_total_regroup :
    (∑' q : ℤ × ℕ × ℕ, squarePair q.1 q.2) =
      X * (∑' z, triangularTerm z) * eulerSum 1 4 4 := by
  let e := translateFirst (fun p : ℕ × ℕ => (p.1 : ℤ))
  have hs := summable_squarePair.comp_injective e.injective
  have hgroup : (∑' q : ℤ × ℕ × ℕ, squarePair q.1 q.2) =
      ∑' q : ℤ × ℕ, regroupedSquare q.1 q.2 := by
    have hr : Summable (fun q : ℤ × ℕ => regroupedSquare q.1 q.2) := by
      apply monomial_summable
      intro m
      apply ((Set.finite_Icc (-((m : ℤ) + 2)) (m + 2)).prod
        (Set.finite_Iic (2 * m + 4))).subset
      rintro ⟨z, t⟩ h
      change z.natAbs ^ 2 + (((2 * t : ℕ) : ℤ) + z + 1).natAbs ^ 2 ≤ m at h
      have hz : z ^ 2 ≤ m := by
        rw [← cast_natAbs_sq]
        exact_mod_cast (show z.natAbs ^ 2 ≤ m by omega)
      have ht : ((2 * t : ℕ) : ℤ) + z + 1 ≤ m + 1 := by
        have hsq : (((2 * t : ℕ) : ℤ) + z + 1) ^ 2 ≤ m := by
          rw [← cast_natAbs_sq]
          exact_mod_cast (show (((2 * t : ℕ) : ℤ) + z + 1).natAbs ^ 2 ≤ m by omega)
        nlinarith [sq_nonneg (((2 * t : ℕ) : ℤ) + z)]
      have hzlo : -((m : ℤ) + 2) ≤ z := by nlinarith [sq_nonneg (z + 1)]
      have hzhi : z ≤ m + 2 := by nlinarith [sq_nonneg (z - 1)]
      simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
      refine ⟨⟨hzlo, hzhi⟩, ?_⟩
      have ht' : (t : ℤ) ≤ 2 * m + 4 := by push_cast at ht; omega
      exact_mod_cast ht'
    calc
      _ = ∑' z : ℤ, ∑' p : ℕ × ℕ, squarePair (z + p.1) p :=
        (e.tsum_eq (fun q : ℤ × ℕ × ℕ => squarePair q.1 q.2)).symm.trans hs.tsum_prod
      _ = ∑' z : ℤ, ∑' t : ℕ, regroupedSquare z t :=
        tsum_congr fun z => squarePair_regroup z (hs.prod_factor z)
      _ = _ := hr.tsum_prod.symm
  rw [hgroup]
  let e' := translateFirst (fun t : ℕ => -(t : ℤ))
  rw [← e'.tsum_eq (fun q : ℤ × ℕ => regroupedSquare q.1 q.2)]
  simp only [e', translateFirst, Equiv.coe_fn_mk, ← sub_eq_add_neg]
  simp_rw [regroupedSquare_translate]
  have hs' := summable_triangularTerm.mul_left X
  have he := summable_eulerSummand 1 4 4 (by decide)
  have hp0 : Summable (fun q : ℤ × ℕ =>
      X ^ (1 + (2 * q.1 * (q.1 + 1)).toNat + (4 * q.2.choose 2 + 4 * q.2)) *
        reciprocalPochhammer 4 q.2) := by
    apply monomial_summable
    intro m
    apply ((Set.finite_Icc (-((m : ℤ) + 2)) (m + 2)).prod
      (Set.finite_Iic (m + 2))).subset
    rintro ⟨z, t⟩ h
    change 1 + (2 * z * (z + 1)).toNat + (4 * t.choose 2 + 4 * t) ≤ m at h
    have hz : 2 * z * (z + 1) ≤ m := by
      rw [← Int.toNat_of_nonneg (triangular_nonneg z)]
      exact_mod_cast (show (2 * z * (z + 1)).toNat ≤ m by omega)
    simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
    exact ⟨⟨by nlinarith [sq_nonneg (z + 1)], by nlinarith [sq_nonneg (z - 1)]⟩,
      by omega⟩
  have hp : Summable (fun q : ℤ × ℕ =>
      X * triangularTerm q.1 * eulerSummand 1 4 4 q.2) := by
    apply hp0.congr
    rintro ⟨z, t⟩
    simp only [triangularTerm, eulerSummand, pow_add, pow_one, one_pow, map_one, one_mul]
    ring
  have hmul := hs'.tsum_mul_tsum he hp
  rw [summable_triangularTerm.tsum_mul_left] at hmul
  exact hmul.symm

private theorem v_odd_series :
    mockThetaV - rescale (-1 : ℤ) mockThetaV =
      X * (∑' z, triangularTerm z) * expand 2 two_ne_zero (𝔣 4 * invOfUnit (𝔣 1) 1) := by
  apply mul_left_cancel₀ commonProduct_ne_zero
  rw [← squarePair_total, squarePair_total_regroup, ← commonProduct_regular]
  ring

private theorem triangular_split :
    (∑' z, triangularTerm z) = 2 * ∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1))) := by
  rw [tsum_signed summable_triangularTerm]
  have hpos (m : ℕ) : triangularTerm m = (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1))) := by
    have he : 2 * (m : ℤ) * ((m : ℤ) + 1) = ((2 * (m * (m + 1)) : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [triangularTerm, he, Int.toNat_natCast]
  have hneg (m : ℕ) : triangularTerm (-((m : ℤ) + 1)) = triangularTerm m := by
    unfold triangularTerm
    congr 2
    ring
  simp_rw [hneg, hpos]
  ring

private theorem summable_triangular_nat :
    Summable (fun m : ℕ => (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1)))) := by
  have hs : Summable (fun m : ℕ => (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1))) * 1) := by
    apply monomial_summable
    intro n
    apply (Finset.range (n + 1)).finite_toSet.subset
    intro m hm
    simp only [Finset.mem_coe, Finset.mem_range]
    change 2 * (m * (m + 1)) ≤ n at hm
    nlinarith
  simpa only [mul_one] using hs

/-- **Sum formula for the odd-indexed coefficients of $v(q)$.** Let $P_v(n)$ be the coefficient
of $q^n$ in the eighth-order mock theta function $v(q)$, for $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$, and let $b_4^1(k)$ be the coefficient of $q^k$ in the
integer power series $f_4 / f_1$. Then for every $n \ge 0$,
$P_v(2n+1) = \sum_{m \ge 0,\ m(m+1) \le n} b_4^1\bigl(n - m(m+1)\bigr)$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Theorem 3 (`integers-2025-A72-thm-3`). -/
public theorem mockThetaV_odd_eq_sum_regular (n : ℕ) :
    coeff (2 * n + 1) mockThetaV =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m * (m + 1) ≤ n),
        coeff (n - m * (m + 1)) (𝔣 4 * invOfUnit (𝔣 1) 1)
    := by
  let B := 𝔣 4 * invOfUnit (𝔣 1) 1
  have h := congrArg (coeff (2 * n + 1)) v_odd_series
  rw [map_sub, coeff_rescale, neg_one_pow_eq_pow_mod_two,
    show (2 * n + 1) % 2 = 1 by omega, pow_one, neg_one_mul, sub_neg_eq_add,
    triangular_split] at h
  have hshift : X * (2 * ∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1)))) *
      expand 2 two_ne_zero B =
        2 * (X * ((∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1)))) *
          expand 2 two_ne_zero B)) := by ring
  change coeff (2 * n + 1) mockThetaV + coeff (2 * n + 1) mockThetaV =
    coeff (2 * n + 1) (X * (2 * ∑' m : ℕ, (X : ℤ⟦X⟧) ^ (2 * (m * (m + 1)))) *
      expand 2 two_ne_zero B) at h
  rw [hshift, coeff_ofNat_mul, coeff_succ_X_mul,
    ← summable_triangular_nat.tsum_mul_right, coeff_tsum_of_summable _
      (summable_triangular_nat.mul_right (expand 2 two_ne_zero B))] at h
  have hc : (∑' m : ℕ, coeff (2 * n)
      (X ^ (2 * (m * (m + 1))) * expand 2 two_ne_zero B)) =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m * (m + 1) ≤ n),
        coeff (n - m * (m + 1)) B := by
    rw [tsum_eq_sum (s := (Finset.range (n + 1)).filter (fun m => m * (m + 1) ≤ n))]
    · apply Finset.sum_congr rfl
      intro m hm
      have hm' := (Finset.mem_filter.mp hm).2
      rw [coeff_X_pow_mul', ite_eq_left (by omega),
        show 2 * n - 2 * (m * (m + 1)) = 2 * (n - m * (m + 1)) by omega,
        coeff_expand_mul]
    · intro m hm
      have hn : n < m * (m + 1) := by
        simp only [Finset.mem_filter, Finset.mem_range, not_and] at hm
        by_contra hc
        have hbound : m < n + 1 := by nlinarith
        exact hm hbound (by omega)
      simp [coeff_X_pow_mul', show ¬ 2 * (m * (m + 1)) ≤ 2 * n by omega]
  rw [hc] at h
  change coeff (2 * n + 1) mockThetaV = _
  dsimp only [B] at h
  omega


end MetaMathlibExt
