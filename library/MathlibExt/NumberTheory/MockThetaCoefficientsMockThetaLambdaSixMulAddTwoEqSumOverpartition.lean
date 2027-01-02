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

import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions
import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesTwo
import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountTwoThreeDissection
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Coefficients of the sixth-order mock theta function `λ` at indices `6n + 2`

The coefficient formula for `MetaMathlibExt.mockThetaLambda_six_mul_add_two_eq_sum_overpartition`
combines a product evaluation for the even coefficients of `λ` with the three-dissection of
the regular tripartition series. Jacobi's cube identity and Gauss's square theta identity
give the two finite sums.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct
local notation "PS" => PowerSeries ℤ
local notation "E" => expand 3 (by decide : 3 ≠ 0)
private abbrev signedSquares : PS :=
  boundedBilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m.natAbs)

private abbrev positiveSquares : PS :=
  positiveUnilateralSeries (fun k => k ^ 2) (fun k => (-1 : ℤ) ^ k)

/-! ### Finite and infinite q-products -/

private noncomputable def poch (a b : PS) (n : ℕ) : PS :=
  ∏ i ∈ Finset.range n, (1 - a * b ^ i)

private noncomputable def pochInf (a b : PS) : PS := ∏' i : ℕ, (1 - a * b ^ i)

private noncomputable abbrev recip (F : PS) : PS := invOfUnit F 1

private theorem inv_mul_cancel {F : PS} (h : constantCoeff F = 1) : recip F * F = 1 :=
  invOfUnit_mul F 1 h

private theorem recip_one : recip (1 : PS) = 1 := by
  simpa using inv_mul_cancel (F := (1 : PS)) (by simp)

private theorem eq_inv_mul {F G H : PS} (hF : constantCoeff F = 1) (h : F * G = H) :
    G = recip F * H := by
  rw [← h, ← mul_assoc, inv_mul_cancel hF, one_mul]

private theorem inv_mul_of_normalized {F G : PS}
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    recip (F * G) = recip F * recip G := by
  have h := eq_inv_mul (F := F * G) (G := recip F * recip G) (H := 1)
    (by simp [hF, hG]) (by
      rw [mul_mul_mul_comm, mul_comm F, mul_comm G, inv_mul_cancel hF, inv_mul_cancel hG,
        mul_one])
  simpa using h.symm

private theorem cc_poch {a b : PS} (ha : constantCoeff a = 0) (n : ℕ) :
    constantCoeff (poch a b n) = 1 := by
  simp [poch, ha]

private theorem poch_succ (a b : PS) (n : ℕ) :
    poch a b (n + 1) = poch a b n * (1 - a * b ^ n) :=
  Finset.prod_range_succ _ _

private theorem order_weighted_pow {b : PS} (hb : constantCoeff b = 0) (c : PS) (n : ℕ) :
    (n : ℕ∞) ≤ (b ^ n * c).order :=
  (le_order_pow_of_constantCoeff_eq_zero n hb).trans <|
    (le_self_add : (b ^ n).order ≤ (b ^ n).order + c.order).trans (le_order_mul _ _)

private theorem summable_weighted_pow {b : PS} (hb : constantCoeff b = 0) (c : ℕ → PS) :
    Summable (fun n => b ^ n * c n) := by
  apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun d => Filter.eventually_atTop.mpr
    ⟨d + 1, fun n hn => lt_of_lt_of_le ?_ (order_weighted_pow hb _ _)⟩
  exact_mod_cast (show d < n by omega)

private theorem poch_hasProd (a : PS) {b : PS} (hb : constantCoeff b = 0) :
    HasProd (fun n : ℕ => 1 - a * b ^ n) (pochInf a b) := by
  apply Multipliable.hasProd
  simp only [sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun d => Filter.eventually_atTop.mpr
    ⟨d + 1, fun n hn => ?_⟩
  rw [order_neg, mul_comm a]
  exact lt_of_lt_of_le (by exact_mod_cast (show d < n by omega)) (order_weighted_pow hb _ _)

private theorem cc_pochInf {a b : PS} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    constantCoeff (pochInf a b) = 1 := by
  have h := (poch_hasProd a hb).map constantCoeff (WithPiTopology.continuous_constantCoeff ℤ)
  change HasProd (fun n : ℕ => constantCoeff (1 - a * b ^ n)) _ at h
  exact (h.congr_fun fun n => by simp [ha]).unique
      (hasProd_one : HasProd (fun _ : ℕ => (1 : ℤ)) 1)

private theorem pochInf_shift (a : PS) {b : PS} (hb : constantCoeff b = 0) (n : ℕ) :
    poch a b n * pochInf (a * b ^ n) b = pochInf a b := by
  have he (i : ℕ) : 1 - a * b ^ (i + n) = 1 - (a * b ^ n) * b ^ i := by
    rw [pow_add]
    ring
  have h : Multipliable (fun i : ℕ => 1 - a * b ^ (i + n)) := by
    simpa only [he] using (poch_hasProd (a * b ^ n) hb).multipliable
  simpa only [poch, pochInf, he] using
    h.prod_mul_tprod_nat_mul' (f := fun i => 1 - a * b ^ i) (k := n)

private theorem pochInf_one_step (a : PS) {b : PS} (hb : constantCoeff b = 0) :
    (1 - a) * pochInf (a * b) b = pochInf a b := by
  simpa [poch, Finset.prod_range_succ] using pochInf_shift a hb 1

private theorem cc_ne_zero {F : PS} (h : constantCoeff F = 1) : F ≠ 0 :=
  fun hF => by simp [hF] at h

private theorem pochInf_neg (a : PS) {b : PS} (hb : constantCoeff b = 0) :
    pochInf a b * pochInf (-a) b = pochInf (a ^ 2) (b ^ 2) := by
  have h := (poch_hasProd a hb).mul (poch_hasProd (-a) hb)
  refine (h.congr_fun fun n => ?_).unique
    (poch_hasProd (a ^ 2) (by simp [hb]))
  rw [← pow_mul, mul_comm 2 n, pow_mul]
  ring

private theorem pochInf_even (a : PS) {b : PS} (hb : constantCoeff b = 0) :
    pochInf a b = pochInf a (b ^ 2) * pochInf (a * b) (b ^ 2) := by
  have hb₂ : constantCoeff (b ^ 2) = 0 := by simp [hb]
  have he : Multipliable (fun n : ℕ => 1 - a * b ^ (2 * n)) := by
    simpa only [pow_mul] using (poch_hasProd a hb₂).multipliable
  have heq (n : ℕ) : 1 - a * b ^ (2 * n + 1) = 1 - (a * b) * (b ^ 2) ^ n := by
    rw [pow_succ', pow_mul]
    ring
  have ho : Multipliable (fun n : ℕ => 1 - a * b ^ (2 * n + 1)) := by
    simpa only [heq] using (poch_hasProd (a * b) hb₂).multipliable
  simpa only [pochInf, heq, pow_mul] using
    (tprod_even_mul_odd (f := fun n => 1 - a * b ^ n) he ho).symm

private noncomputable def binomialSeries (a b z : PS) : PS :=
  ∑' n : ℕ, z ^ n * (poch a b n * recip (poch b b n))

set_option maxHeartbeats 1000000 in
-- Normalizing the power-series recurrence with `linear_combination` needs more heartbeats.
private theorem binomial_step (a : PS) {b z : PS}
    (hb : constantCoeff b = 0) (hz : constantCoeff z = 0) :
    (1 - z) * binomialSeries a b z = (1 - a * z) * binomialSeries a b (z * b) := by
  let c (n : ℕ) := poch a b n * recip (poch b b n)
  have hc (n : ℕ) : (1 - b ^ (n + 1)) * c (n + 1) = (1 - a * b ^ n) * c n := by
    have hfb : constantCoeff (1 - b ^ (n + 1)) = 1 := by simp [hb]
    dsimp [c]
    rw [poch_succ a, poch_succ b, inv_mul_of_normalized (cc_poch hb n) (by
      simpa [pow_succ'] using hfb)]
    have hf : (1 - b ^ (n + 1)) * recip (1 - b * b ^ n) = 1 := by
      rw [pow_succ', mul_comm, inv_mul_cancel (by simpa [pow_succ'] using hfb)]
    calc
      _ = (poch a b n * recip (poch b b n) * (1 - a * b ^ n)) *
          ((1 - b ^ (n + 1)) * recip (1 - b * b ^ n)) := by ring
      _ = _ := by rw [hf, mul_one]; ring
  have hcz : constantCoeff (z * b) = 0 := by simp [hz]
  have hs := summable_weighted_pow hz c
  have ht := summable_weighted_pow hcz c
  change (1 - z) * (∑' n, z ^ n * c n) =
    (1 - a * z) * (∑' n, (z * b) ^ n * c n)
  have hs' := (summable_nat_add_iff 1).mpr hs
  have ht' := (summable_nat_add_iff 1).mpr ht
  have hdiff :
      (∑' n : ℕ, z ^ n * c n) - (∑' n : ℕ, (z * b) ^ n * c n) =
        z * (∑' n : ℕ, z ^ n * c n) - a * z * (∑' n : ℕ, (z * b) ^ n * c n) := by
    calc
      _ = ∑' n : ℕ, (z ^ (n + 1) * c (n + 1) - (z * b) ^ (n + 1) * c (n + 1)) := by
        rw [tsum_eq_zero_add' (f := fun n => z ^ n * c n) hs',
          tsum_eq_zero_add' (f := fun n => (z * b) ^ n * c n) ht']
        simp only [pow_zero, one_mul, add_sub_add_left_eq_sub, hs'.tsum_sub ht']
      _ = _ := by
        rw [← hs.tsum_mul_left z, ← ht.tsum_mul_left (a * z),
          ← (hs.mul_left z).tsum_sub (ht.mul_left (a * z))]
        apply tsum_congr
        intro n
        simp only [mul_pow, pow_succ z, pow_succ b]
        have hh := congrArg (fun x => z ^ n * z * x) (hc n)
        simp only [pow_succ b] at hh
        linear_combination hh
  linear_combination hdiff

private theorem binomial_eval (a : PS) {b z : PS}
    (hb : constantCoeff b = 0) (hz : constantCoeff z = 0) :
    binomialSeries a b z = pochInf (a * z) b * recip (pochInf z b) := by
  have hiter (n : ℕ) :
      poch z b n * binomialSeries a b z =
        poch (a * z) b n * binomialSeries a b (z * b ^ n) := by
    induction n with
    | zero => simp [poch]
    | succ n ih =>
      rw [poch_succ z, poch_succ (a * z)]
      calc
        _ = (1 - z * b ^ n) * (poch z b n * binomialSeries a b z) := by ring
        _ = poch (a * z) b n * ((1 - z * b ^ n) * binomialSeries a b (z * b ^ n)) := by
          rw [ih]
          ring
        _ = _ := by
          rw [binomial_step a hb (by simp [hz]), pow_succ, ← mul_assoc, ← mul_assoc]
          rw [mul_assoc z]
  have hS : Filter.Tendsto (fun n : ℕ => binomialSeries a b (z * b ^ n))
      Filter.atTop (nhds 1) := by
    rw [WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop (d + 1)] with n hn
    have hc : constantCoeff (z * b ^ n) = 0 := by simp [hz]
    have hsum := (WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp
      (summable_weighted_pow hc (fun j => poch a b j * recip (poch b b j))).hasSum d
    unfold binomialSeries
    rw [eq_comm, ← hsum.tsum_eq]
    rw [tsum_eq_single 0]
    · simp [poch, recip_one]
    · intro j hj
      apply coeff_of_lt_order
      have hnn : (n : ℕ∞) ≤ (z * b ^ n).order := by
        rw [mul_comm]
        exact order_weighted_pow hb _ _
      have hpow := le_order_pow (z * b ^ n) j
      have ht : (z * b ^ n).order ≤ j • (z * b ^ n).order := by
        exact le_self_nsmul zero_le hj
      exact lt_of_lt_of_le (by exact_mod_cast (show d < n by omega))
        (hnn.trans (ht.trans (hpow.trans (by
          exact (le_self_add : _ ≤ _ + _).trans (le_order_mul _ _)))))
  have h₁ := (poch_hasProd z hb).tendsto_prod_nat.mul
    (tendsto_const_nhds (x := binomialSeries a b z))
  have h₂ := (poch_hasProd (a * z) hb).tendsto_prod_nat.mul hS
  have h₂' : Filter.Tendsto (fun n => poch z b n * binomialSeries a b z)
      Filter.atTop (nhds (pochInf (a * z) b)) := by
    have hh : Filter.Tendsto
        (fun n => poch (a * z) b n * binomialSeries a b (z * b ^ n)) Filter.atTop
        (nhds (pochInf (a * z) b * 1)) := h₂
    simpa only [mul_one, ← hiter] using hh
  rw [mul_comm]
  exact eq_inv_mul (cc_pochInf hz hb) (tendsto_nhds_unique h₁ h₂')

private theorem summable_double_pow {x y : PS}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) (F : ℕ → ℕ → PS) :
    Summable (fun ij : ℕ × ℕ => x ^ ij.1 * (y ^ ij.2 * F ij.1 ij.2)) := by
  rw [WithPiTopology.summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  apply ((Set.finite_Iic d).prod (Set.finite_Iic d)).subset
  rintro ⟨i, j⟩ h
  have ho : ((i + j : ℕ) : ℕ∞) ≤ (x ^ i * (y ^ j * F i j)).order := by
    push_cast
    exact (add_le_add (le_order_pow_of_constantCoeff_eq_zero i hx)
      (order_weighted_pow hy _ _)).trans (le_order_mul _ _)
  have hj : i + j ≤ d := by
    have h' := ho.trans (order_le d h)
    exact_mod_cast h'
  exact ⟨le_trans (Nat.le_add_right _ _) hj, le_trans (Nat.le_add_left _ _) hj⟩

private theorem inv_mul_pochInf_shift {a b : PS} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (n : ℕ) :
    pochInf (a * b ^ n) b = recip (poch a b n) * pochInf a b :=
  eq_inv_mul (cc_poch ha n) (pochInf_shift a hb n)

private theorem inv_pochInf_shift {a b : PS} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (n : ℕ) :
    recip (pochInf (a * b ^ n) b) = poch a b n * recip (pochInf a b) := by
  have ha' : constantCoeff (pochInf (a * b ^ n) b) = 1 :=
    cc_pochInf (by simp [ha]) hb
  have hh : pochInf (a * b ^ n) b * (poch a b n * recip (pochInf a b)) = 1 := by
    rw [← mul_assoc, mul_comm _ (poch a b n), pochInf_shift a hb n, mul_comm,
      inv_mul_cancel (cc_pochInf ha hb)]
  simpa only [mul_one] using (eq_inv_mul ha' hh).symm

private theorem q_gauss (a : PS) {b c z : PS}
    (hb : constantCoeff b = 0) (hc : constantCoeff c = 0) (hz : constantCoeff z = 0) :
    (∑' n : ℕ, z ^ n * (poch a c n * poch b c n *
      recip (poch c c n) * recip (poch (a * b * z) c n))) =
      pochInf (a * z) c * pochInf (b * z) c *
        recip (pochInf z c) * recip (pochInf (a * b * z) c) := by
  let C₀ := pochInf b c * recip (pochInf (a * b * z) c)
  let A (n : ℕ) := poch a c n * recip (poch c c n)
  let B (m : ℕ) := poch (a * z) c m * recip (poch c c m)
  have habz : constantCoeff (a * b * z) = 0 := by simp [hz]
  have haz : constantCoeff (a * z) = 0 := by simp [hz]
  have hh (n : ℕ) :
      poch b c n * recip (poch (a * b * z) c n) =
        C₀ * binomialSeries (a * z) c (b * c ^ n) := by
    rw [binomial_eval (a * z) hc (by simp [hb])]
    rw [show a * z * (b * c ^ n) = a * b * z * c ^ n by ring,
      inv_mul_pochInf_shift habz hc, inv_pochInf_shift hb hc]
    unfold C₀
    have h₁ := inv_mul_cancel (cc_pochInf hb hc)
    have h₂ := inv_mul_cancel (cc_pochInf habz hc)
    linear_combination
      -(poch b c n * recip (poch (a * b * z) c n)) *
        (h₁ * (recip (pochInf (a * b * z) c) * pochInf (a * b * z) c) + h₂)
  have hs := summable_double_pow hz hb (fun n m => c ^ (n * m) * (A n * B m))
  let H (n m : ℕ) := z ^ n * (b ^ m * (c ^ (n * m) * (A n * B m)))
  have row (n : ℕ) :
      (∑' m, H n m) = z ^ n * A n * binomialSeries (a * z) c (b * c ^ n) := by
    unfold binomialSeries
    rw [← (summable_weighted_pow (by simp [hb] :
      constantCoeff (b * c ^ n) = 0) B).tsum_mul_left]
    apply tsum_congr
    intro m
    simp only [H, B, mul_pow, ← pow_mul]
    ring
  have col (m : ℕ) :
      (∑' n, H n m) = b ^ m * B m * binomialSeries a c (z * c ^ m) := by
    unfold binomialSeries
    rw [← (summable_weighted_pow (by simp [hz] :
      constantCoeff (z * c ^ m) = 0) A).tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [H, A, mul_pow, ← pow_mul, Nat.mul_comm n m]
    ring
  have hinner (m : ℕ) :
      B m * binomialSeries a c (z * c ^ m) =
        (pochInf (a * z) c * recip (pochInf z c)) *
          (poch z c m * recip (poch c c m)) := by
    rw [binomial_eval a hc (by simp [hz]), ← mul_assoc a z, inv_mul_pochInf_shift haz hc,
      inv_pochInf_shift hz hc]
    unfold B
    have h := inv_mul_cancel (cc_poch (b := c) haz m)
    linear_combination
      (pochInf (a * z) c * recip (pochInf z c) * poch z c m * recip (poch c c m)) * h
  calc
    _ = ∑' n : ℕ, C₀ * (∑' m, H n m) := by
      apply tsum_congr
      intro n
      rw [row]
      calc
        _ = z ^ n * A n * (poch b c n * recip (poch (a * b * z) c n)) := by
          dsimp [A]; ring
        _ = _ := by rw [hh]; ring
    _ = C₀ * ∑' m, ∑' n, H n m := by
      rw [hs.prod.tsum_mul_left, ← hs.tsum_comm]
    _ = C₀ * ((pochInf (a * z) c * recip (pochInf z c)) * binomialSeries z c b) := by
      congr 1
      unfold binomialSeries
      rw [← (summable_weighted_pow hb (fun j => poch z c j * recip (poch c c j))).tsum_mul_left]
      apply tsum_congr
      intro m
      rw [col, mul_assoc, hinner]
      ring
    _ = _ := by
      rw [binomial_eval z hc hb, mul_comm z b]
      dsimp [C₀]
      have h := inv_mul_cancel (cc_pochInf hb hc)
      linear_combination
        (pochInf (a * z) c * pochInf (b * z) c * recip (pochInf z c) *
          recip (pochInf (a * b * z) c)) * h

/-! ### A finite pentagonal identity -/

private theorem poch_inv_pred {b : PS} (hb : constantCoeff b = 0) (n : ℕ) :
    (1 - b ^ n) * recip (poch b b n) =
      if n = 0 then 0 else recip (poch b b (n - 1)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [poch_succ, pow_succ', inv_mul_of_normalized (cc_poch hb n) (by simp [hb])]
    have h := inv_mul_cancel (F := 1 - b * b ^ n) (by simp [hb])
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    linear_combination recip (poch b b n) * h

private noncomputable def pentTerm (b : PS) (n : ℕ) (j : ℤ) : PS :=
  C (j.negOnePow : ℤ) * b ^ pentagonal j *
    (recip (poch b b ((n : ℤ) - j).toNat) * recip (poch b b ((n : ℤ) + j).toNat))

private theorem pentagonal_finite {b : PS} (hb : constantCoeff b = 0) (n : ℕ) :
    (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), pentTerm b n j) = recip (poch b b n) := by
  induction n with
  | zero =>
    simp [pentTerm, poch, pentagonal_def, show recip (1 : PS) = 1 by
      simpa using inv_mul_cancel (F := (1 : PS)) (by simp)]
  | succ n ih =>
    let N : ℤ := (n : ℤ) + 1
    let s := Finset.Icc (-N) N
    let left (j : ℤ) := (N - j).toNat
    let right (j : ℤ) := (N + j).toNat
    let f (j : ℤ) := pentTerm b (n + 1) j
    have hmul : (1 - b ^ (n + 1)) *
        (∑ j ∈ s, f j) = ∑ j ∈ s, (1 - b ^ (n + 1)) * f j := Finset.mul_sum _ _ _
    have hrec : (∑ j ∈ s, ((1 - b ^ left j) * (1 - b ^ right j)) * f j) =
        recip (poch b b n) := by
      rw [← ih]
      symm
      refine (Finset.sum_congr rfl (fun j hj => ?_)).trans
        (Finset.sum_subset (fun j hj => ?_) (fun j hj hnj => ?_))
      · have h := Finset.mem_Icc.mp hj
        have hleft : left j ≠ 0 := by dsimp [left, N]; omega
        have hright : right j ≠ 0 := by dsimp [right, N]; omega
        have hl : left j - 1 = ((n : ℤ) - j).toNat := by dsimp [left, N]; omega
        have hr : right j - 1 = ((n : ℤ) + j).toNat := by dsimp [right, N]; omega
        simp only [f, pentTerm, Nat.cast_add, Nat.cast_one]
        change _ = _ * _ * (_ * (recip (poch b b (left j)) * recip (poch b b (right j))))
        rw [show ∀ a₁ a₂ c x y : PS, a₁ * a₂ * (c * (x * y)) =
            c * ((a₁ * x) * (a₂ * y)) by intros; ring, poch_inv_pred hb, poch_inv_pred hb,
          ite_eq_right hleft, ite_eq_right hright, hl, hr]
      · simp only [s, Finset.mem_Icc, N] at hj ⊢
        omega
      · have hh := Finset.mem_Icc.mp hj
        simp only [Finset.mem_Icc] at hnj
        have hends : left j = 0 ∨ right j = 0 := by dsimp [left, right, N] at *; omega
        rcases hends with h | h <;> simp [h]
    have hreflect :
        (∑ j ∈ s, b ^ right j * f j) = ∑ j ∈ s, b ^ (n + 1) * f j := by
      refine Finset.sum_nbij' (fun j => -j) (fun j => -j) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [s, Finset.mem_Icc] at hj ⊢
        omega
      · intro j hj
        simp only [s, Finset.mem_Icc] at hj ⊢
        omega
      · intro j _; simp
      · intro j _; simp
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hp : right j + pentagonal j = (n + 1) + pentagonal (-j) := by
          have he := two_mul_natCast_pentagonal j
          have hf := two_mul_natCast_pentagonal_neg j
          have hg : (right j : ℤ) = N + j := by dsimp [right]; omega
          exact_mod_cast (show (right j : ℤ) + pentagonal j =
            ((n : ℤ) + 1) + pentagonal (-j) by nlinarith [he, hf, hg])
        simp only [f, pentTerm, Int.negOnePow_neg]
        have he₁ : ((↑(n + 1) : ℤ) - -j).toNat = right j := by dsimp [right, N]; omega
        have he₂ : ((↑(n + 1) : ℤ) + -j).toNat = left j := by dsimp [left, N]; omega
        change _ = _ * (_ * _ * (recip (poch b b _) * recip (poch b b _)))
        change b ^ right j * (C (j.negOnePow : ℤ) * b ^ pentagonal j *
          (recip (poch b b (left j)) * recip (poch b b (right j)))) = _
        rw [he₁, he₂]
        have he : b ^ right j * b ^ pentagonal j = b ^ (n + 1) * b ^ pentagonal (-j) := by
          rw [← pow_add, ← pow_add, hp]
        linear_combination
          (C (j.negOnePow : ℤ) * recip (poch b b (left j)) * recip (poch b b (right j))) * he
    have hcancel : (∑ j ∈ s, b ^ left j * (1 - b ^ right j) * f j) = 0 := by
      let t := Finset.Icc (1 - N) N
      have hsum : (∑ j ∈ t, b ^ left j * (1 - b ^ right j) * f j) =
          ∑ j ∈ s, b ^ left j * (1 - b ^ right j) * f j := by
        apply Finset.sum_subset
        · intro j hj; simp only [t, s, Finset.mem_Icc] at hj ⊢; omega
        · intro j hj hjt
          have hh := Finset.mem_Icc.mp hj
          have h' : right j = 0 := by
            simp only [t, Finset.mem_Icc] at hjt
            dsimp [right]; omega
          simp [h']
      rw [← hsum]
      have hterm (j : ℤ) (hj : j ∈ t) :
          b ^ left j * (1 - b ^ right j) * f j =
            -(b ^ left (1 - j) * (1 - b ^ right (1 - j)) * f (1 - j)) := by
        have hj' := Finset.mem_Icc.mp hj
        have hr : right j ≠ 0 := by dsimp [t, right] at *; omega
        have hr' : right (1 - j) ≠ 0 := by dsimp [t, right] at *; omega
        have ha : left (1 - j) = right j - 1 := by dsimp [t, left, right] at *; omega
        have hd : right (1 - j) - 1 = left j := by dsimp [t, left, right] at *; omega
        have hp : left j + pentagonal j = left (1 - j) + pentagonal (1 - j) := by
          have h₁ := two_mul_natCast_pentagonal j
          have h₂ := two_mul_natCast_pentagonal (1 - j)
          have h₃ : (left j : ℤ) = N - j := by dsimp [left]; omega
          have h₄ : (left (1 - j) : ℤ) = N - (1 - j) := by dsimp [left]; omega
          exact_mod_cast (show (left j : ℤ) + pentagonal j =
            (left (1 - j) : ℤ) + pentagonal (1 - j) by nlinarith [h₁, h₂, h₃, h₄])
        have hs : (1 - j).negOnePow = -j.negOnePow := by
          rw [show 1 - j = -j + 1 by ring, Int.negOnePow_succ, Int.negOnePow_neg]
        have hfactor (i : ℤ) (hi : right i ≠ 0) :
            b ^ left i * (1 - b ^ right i) * f i =
              C (i.negOnePow : ℤ) * b ^ (left i + pentagonal i) *
                (recip (poch b b (left i)) * recip (poch b b (right i - 1))) := by
          change _ * _ * (C (i.negOnePow : ℤ) * b ^ pentagonal i *
            (recip (poch b b (left i)) * recip (poch b b (right i)))) = _
          have hf : (1 - b ^ right i) * recip (poch b b (right i)) =
              recip (poch b b (right i - 1)) := by
            rw [poch_inv_pred hb, ite_eq_right hi]
          rw [pow_add, ← hf]
          ring
        rw [hfactor j hr, hfactor _ hr', hs, Units.val_neg, map_neg, hp, ha, hd]
        ring
      have hneg : (∑ j ∈ t, b ^ left j * (1 - b ^ right j) * f j) =
          -(∑ j ∈ t, b ^ left j * (1 - b ^ right j) * f j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' (fun j => 1 - j) (fun j => 1 - j) ?_ ?_ ?_ ?_ hterm
        · intro j hj; simp only [t, Finset.mem_Icc] at hj ⊢; omega
        · intro j hj; simp only [t, Finset.mem_Icc] at hj ⊢; omega
        · intro j _; omega
        · intro j _; omega
      have he : (2 : PS) * (∑ j ∈ t, b ^ left j * (1 - b ^ right j) * f j) = 0 := by
        linear_combination hneg
      have htwo : (2 : PS) ≠ 0 := by
        intro h
        have h' := congrArg (constantCoeff (R := ℤ)) h
        change constantCoeff ((2 : ℕ) : PS) = constantCoeff 0 at h'
        exact (by decide : ((2 : ℕ) : ℤ) ≠ 0)
          (by simpa only [map_natCast, map_zero] using h')
      exact (mul_eq_zero.mp he).resolve_left htwo
    have hdiff :
        (∑ j ∈ s, (1 - b ^ (n + 1)) * f j) =
          (∑ j ∈ s, ((1 - b ^ left j) * (1 - b ^ right j)) * f j) +
          (∑ j ∈ s, b ^ left j * (1 - b ^ right j) * f j) := by
      have hz : (∑ j ∈ s, (b ^ right j * f j - b ^ (n + 1) * f j)) = 0 := by
        rw [Finset.sum_sub_distrib, hreflect, sub_self]
      calc
        _ = ∑ j ∈ s, (((1 - b ^ left j) * (1 - b ^ right j)) * f j +
            b ^ left j * (1 - b ^ right j) * f j +
            (b ^ right j * f j - b ^ (n + 1) * f j)) := by
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hz, add_zero]
    have hn : (1 - b ^ (n + 1)) ≠ 0 := cc_ne_zero (by simp [hb])
    apply mul_left_cancel₀ hn
    change (1 - b ^ (n + 1)) * (∑ j ∈ s, f j) = _
    rw [hmul, hdiff, hrec, hcancel, add_zero, poch_inv_pred hb]
    simp

private theorem poch_add (a b : PS) (m n : ℕ) :
    poch a b (m + n) = poch a b m * poch (a * b ^ m) b n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [← Nat.add_assoc, poch_succ, ih, poch_succ, mul_assoc, pow_add, mul_assoc a]

private theorem poch_neg (a b : PS) (n : ℕ) :
    poch a b n * poch (-a) b n = poch (a ^ 2) (b ^ 2) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    simp only [poch_succ a, poch_succ (-a), poch_succ (a ^ 2)]
    rw [mul_mul_mul_comm, ih]
    congr 1
    rw [← pow_mul, mul_comm 2 n, pow_mul]
    ring

private theorem poch_even (a b : PS) (n : ℕ) :
    poch a b (2 * n) = poch a (b ^ 2) n * poch (a * b) (b ^ 2) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, poch_succ a, poch_succ a, ih,
      poch_succ, poch_succ, pow_add, pow_mul, pow_one]
    ring

private theorem geometric_poch {b z : PS} (hb : constantCoeff b = 0) (hz : constantCoeff z = 0) :
    (∑' n : ℕ, z ^ n * recip (poch b b n)) = recip (pochInf z b) := by
  have h : pochInf 0 b = 1 := by simp [pochInf]
  simpa [binomialSeries, poch, h] using binomial_eval 0 hb hz

/-! ### The even coefficients of λ -/

private noncomputable def lambdaAt (u : PS) : PS :=
  ∑' n : ℕ, (-u) ^ n * (poch u (u ^ 2) n * recip (poch (-u) u n))

private theorem lambdaAt_transform {u : PS} (hu : constantCoeff u = 0) :
    lambdaAt u =
      ∑' r : ℕ, u ^ r * (pochInf (u ^ (2 * r + 4)) (u ^ 4) *
        (pochInf (u ^ (r + 1)) (u ^ 2) * recip (pochInf (-(u ^ (r + 1))) (u ^ 2)))) := by
  let A (n : ℕ) := poch u (u ^ 2) n * recip (poch (u ^ 2) (u ^ 2) n)
  let B (r : ℕ) := recip (poch u u r)
  let H (n r : ℕ) := (-u) ^ n * (u ^ r * (u ^ (n * r) * (A n * B r)))
  have hu₂ : constantCoeff (u ^ 2) = 0 := by simp [hu]
  have hu₄ : constantCoeff (u ^ 4) = 0 := by simp [hu]
  have hu' : constantCoeff (-u) = 0 := by simp [hu]
  have hp (r : ℕ) : constantCoeff (u ^ (r + 1)) = 0 := by simp [hu]
  have hs := summable_double_pow hu' hu (fun n r => u ^ (n * r) * (A n * B r))
  have hrow (n : ℕ) :
      (∑' r, H n r) = (-u) ^ n * A n * recip (pochInf (u ^ (n + 1)) u) := by
    rw [← geometric_poch hu (hp n),
      ← (summable_weighted_pow (hp n) B).tsum_mul_left]
    apply tsum_congr
    intro r
    simp only [H, B, pow_succ, mul_pow, ← pow_mul]
    ring
  have hcol (r : ℕ) :
      (∑' n, H n r) = u ^ r * B r *
        (pochInf (-(u ^ (r + 2))) (u ^ 2) * recip (pochInf (-(u ^ (r + 1))) (u ^ 2))) := by
    have hc : constantCoeff (-(u ^ (r + 1))) = 0 := by simp [hp]
    rw [show -(u ^ (r + 2)) = u * -(u ^ (r + 1)) by rw [pow_succ']; ring,
      ← binomial_eval u hu₂ hc]
    unfold binomialSeries
    rw [← (summable_weighted_pow hc A).tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [H, A]
    rw [pow_succ']
    ring
  have hterm (n : ℕ) :
      pochInf u u * ((-u) ^ n * A n * recip (pochInf (u ^ (n + 1)) u)) =
        (-u) ^ n * (poch u (u ^ 2) n * recip (poch (-u) u n)) := by
    rw [show u ^ (n + 1) = u * u ^ n by rw [pow_succ'], inv_pochInf_shift hu hu]
    have h := inv_mul_cancel (cc_pochInf hu hu)
    have h' := inv_mul_cancel (cc_poch hu n : constantCoeff (poch u u n) = 1)
    have hx := poch_neg u u n
    have he : recip (poch (u ^ 2) (u ^ 2) n) =
        recip (poch u u n) * recip (poch (-u) u n) := by
      rw [← hx, inv_mul_of_normalized (cc_poch hu n) (cc_poch hu' n)]
    dsimp [A]
    rw [he]
    linear_combination
      ((-u) ^ n * poch u (u ^ 2) n * recip (poch (-u) u n)) *
        (h * (poch u u n * recip (poch u u n)) + h')
  have ht (r : ℕ) :
      pochInf u u * (u ^ r * B r *
        (pochInf (-(u ^ (r + 2))) (u ^ 2) *
          recip (pochInf (-(u ^ (r + 1))) (u ^ 2)))) =
        u ^ r * (pochInf (u ^ (2 * r + 4)) (u ^ 4) *
          (pochInf (u ^ (r + 1)) (u ^ 2) *
            recip (pochInf (-(u ^ (r + 1))) (u ^ 2)))) := by
    have hshift : pochInf u u * B r = pochInf (u ^ (r + 1)) u := by
      dsimp [B]
      rw [mul_comm, ← inv_mul_pochInf_shift hu hu, pow_succ']
    have he := pochInf_even (u ^ (r + 1)) hu
    rw [← pow_succ] at he
    have hn := pochInf_neg (u ^ (r + 2)) hu₂
    rw [← pow_mul, ← pow_mul, show (r + 2) * 2 = 2 * r + 4 by omega] at hn
    calc
      _ = u ^ r * (pochInf u u * B r) *
        (pochInf (-(u ^ (r + 2))) (u ^ 2) *
          recip (pochInf (-(u ^ (r + 1))) (u ^ 2))) := by ring
      _ = _ := by rw [hshift, he, ← hn]; ring
  calc
    lambdaAt u = ∑' n, pochInf u u * (∑' r, H n r) := by
      unfold lambdaAt
      exact tsum_congr fun n => by rw [hrow, hterm]
    _ = pochInf u u * (∑' r, ∑' n, H n r) := by
      rw [hs.prod.tsum_mul_left, ← hs.tsum_comm]
    _ = _ := by
      have hsum : Summable (fun r : ℕ => ∑' n : ℕ, H n r) := hs.prod_symm.prod
      rw [← hsum.tsum_mul_left]
      exact tsum_congr fun r => by rw [hcol, ht]

private noncomputable def thetaSum (x : PS) : PS :=
  1 + 2 * ∑' j : ℕ, C ((-1 : ℤ) ^ (j + 1)) * x ^ ((j + 1) ^ 2)

private noncomputable def lambdaKernel (x : PS) : PS :=
  ∑' n : ℕ, x ^ n * (poch (-1) x (2 * n) * recip (poch (x ^ 2) (x ^ 2) n))

set_option maxHeartbeats 1000000 in
-- The two even-part extractions require normalizing sums in nested power series.
private theorem lambdaAt_bisection {u : PS} (hu : constantCoeff u = 0) :
    lambdaAt u + lambdaAt (-u) =
      2 * pochInf (u ^ 4) (u ^ 4) * recip (pochInf (u ^ 2) (u ^ 4)) *
        lambdaKernel (u ^ 2) := by
  let x := u ^ 2
  let b := u ^ 4
  have hx : constantCoeff x = 0 := by simp [x, hu]
  have hb : constantCoeff b = 0 := by simp [b, hu]
  have hn : constantCoeff (-u) = 0 := by simp [hu]
  have hpow : b = x ^ 2 := by dsimp [b, x]; rw [← pow_mul]
  let F (v : PS) (r : ℕ) :=
    v ^ r * (pochInf (v ^ (2 * r + 4)) (v ^ 4) *
      (pochInf (v ^ (r + 1)) (v ^ 2) * recip (pochInf (-(v ^ (r + 1))) (v ^ 2))))
  have hp (r : ℕ) : Even (2 * r + 4) := ⟨r + 2, by omega⟩
  have hOdd (r : ℕ) : F u (2 * r + 1) + F (-u) (2 * r + 1) = 0 := by
    have h₁ : Odd (2 * r + 1) := ⟨r, by omega⟩
    have h₂ : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
    simp only [F, h₁.neg_pow, (hp _).neg_pow, h₂.neg_pow,
      (by decide : Even 4).neg_pow, (by decide : Even 2).neg_pow, neg_mul, add_neg_cancel]
  have hEven (r : ℕ) :
      F u (2 * r) + F (-u) (2 * r) =
        2 * pochInf b b *
          (x ^ r * (recip (poch b b r) *
            (∑' k : ℕ, x ^ k * (b ^ (r * k) *
              (poch (-1) x (2 * k) * recip (poch x x (2 * k))))))) := by
    let z := u ^ (2 * r + 1)
    let v (k : ℕ) := poch (-1) x k * recip (poch x x k)
    have hz : constantCoeff z = 0 := by simp [z, hu]
    have hzn : constantCoeff (-z) = 0 := by simp [hz]
    have hsum :
        pochInf z x * recip (pochInf (-z) x) + pochInf (-z) x * recip (pochInf z x) =
          2 * (∑' k : ℕ, x ^ k * (b ^ (r * k) * v (2 * k))) := by
      have h₁ := binomial_eval (-1) hx hzn
      have h₂ := binomial_eval (-1) hx hz
      simp only [neg_one_mul, neg_neg] at h₁ h₂
      rw [← h₁, ← h₂]
      unfold binomialSeries
      rw [← (summable_weighted_pow hzn v).tsum_add (summable_weighted_pow hz v)]
      have hA := (summable_weighted_pow hzn v).add (summable_weighted_pow hz v)
      have hE := hA.comp_injective (i := (2 * ·)) (fun a c h => by dsimp at h; omega)
      have hO := hA.comp_injective (i := (2 * · + 1)) (fun a c h => by dsimp at h; omega)
      rw [← tsum_even_add_odd hE hO]
      have hzO : (∑' k : ℕ, ((-z) ^ (2 * k + 1) * v (2 * k + 1) +
          z ^ (2 * k + 1) * v (2 * k + 1))) = 0 := by
        refine (tsum_congr fun k => ?_).trans tsum_zero
        rw [(show Odd (2 * k + 1) from ⟨k, by omega⟩).neg_pow, neg_mul, neg_add_cancel]
      rw [hzO, add_zero, ← (summable_weighted_pow hx
        (fun k => b ^ (r * k) * v (2 * k))).tsum_mul_left]
      apply tsum_congr
      intro k
      have he : Even (2 * k) := ⟨k, by omega⟩
      rw [he.neg_pow]
      have hq : z ^ (2 * k) = x ^ k * b ^ (r * k) := by
        dsimp [z, x, b]
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
      rw [hq]
      ring
    have hf : u ^ (2 * (2 * r) + 4) = b * b ^ r := by
      dsimp [b]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have h₁ : Even (2 * r) := ⟨r, by omega⟩
    have h₂ : Odd (2 * r + 1) := ⟨r, by omega⟩
    simp only [F, (hp _).neg_pow, (by decide : Even 4).neg_pow, (by decide : Even 2).neg_pow,
      h₁.neg_pow, h₂.neg_pow, neg_neg]
    rw [hf, pow_mul u 2 r]
    change x ^ r * (pochInf (b * b ^ r) b * (pochInf z x * recip (pochInf (-z) x))) +
      x ^ r * (pochInf (b * b ^ r) b * (pochInf (-z) x * recip (pochInf z x))) = _
    rw [← mul_add, ← mul_add, hsum, inv_mul_pochInf_shift hb hb]
    dsimp only [v]
    ring
  rw [lambdaAt_transform hu, lambdaAt_transform hn]
  change (∑' r, F u r) + (∑' r, F (-u) r) = _
  have hs₁ : Summable (F u) := summable_weighted_pow hu _
  have hs₂ : Summable (F (-u)) := summable_weighted_pow hn _
  have hs := hs₁.add hs₂
  have he := hs.comp_injective (i := (2 * ·)) (fun a c h => by dsimp at h; omega)
  have ho := hs.comp_injective (i := (2 * · + 1)) (fun a c h => by dsimp at h; omega)
  rw [← hs₁.tsum_add hs₂, ← tsum_even_add_odd he ho,
    tsum_congr hOdd, tsum_zero, add_zero, tsum_congr hEven]
  let g (r k : ℕ) :=
    x ^ r * (x ^ k * (b ^ (r * k) *
      (recip (poch b b r) * (poch (-1) x (2 * k) * recip (poch x x (2 * k))))))
  have hg : Summable (Function.uncurry g) :=
    summable_double_pow hx hx fun r k => b ^ (r * k) *
      (recip (poch b b r) * (poch (-1) x (2 * k) * recip (poch x x (2 * k))))
  have hr (r : ℕ) :
      x ^ r * (recip (poch b b r) * (∑' k : ℕ,
        x ^ k * (b ^ (r * k) * (poch (-1) x (2 * k) * recip (poch x x (2 * k)))))) =
        ∑' k, g r k := by
    rw [← mul_assoc, ← (summable_weighted_pow hx _).tsum_mul_left]
    exact tsum_congr fun k => by dsimp [g]; ring
  simp_rw [hr]
  have hg' : Summable (fun r => ∑' k, g r k) := hg.prod
  rw [hg'.tsum_mul_left]
  have hsComm : (∑' r, ∑' k, g r k) = ∑' k, ∑' r, g r k := hg.tsum_comm.symm
  rw [hsComm, mul_assoc (2 * pochInf b b)]
  apply congrArg ((2 * pochInf b b) * ·)
  let A (k : ℕ) := poch (-1) x (2 * k) * recip (poch x x (2 * k))
  have hcol (k : ℕ) : (∑' r, g r k) =
      (x ^ k * A k) * recip (pochInf (x * b ^ k) b) := by
    have hxb : constantCoeff (x * b ^ k) = 0 := by simp [hx]
    rw [← geometric_poch hb hxb, ← (summable_weighted_pow hxb _).tsum_mul_left]
    refine tsum_congr fun r => ?_
    simp only [g, A, mul_pow, ← pow_mul, Nat.mul_comm k r]
    ring
  rw [tsum_congr hcol]
  unfold lambdaKernel
  rw [← (summable_weighted_pow hx _).tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp only [A]
  rw [inv_pochInf_shift hx hb, poch_even x x, hpow]
  have hxx : x * x = x ^ 2 := by ring
  rw [hxx, inv_mul_of_normalized (cc_poch hx k) (cc_poch (by simp [hx]) k)]
  rw [show pochInf (u ^ 2) (u ^ 4) = pochInf x (x ^ 2) from congrArg (pochInf x) hpow]
  have h := inv_mul_cancel (cc_poch hx k : constantCoeff (poch x (x ^ 2) k) = 1)
  linear_combination (x ^ k * poch (-1) x (2 * k) * recip (poch (x ^ 2) (x ^ 2) k) *
    recip (pochInf x (x ^ 2))) * h

private theorem pentagonal_finite_nat {b : PS} (hb : constantCoeff b = 0) (n : ℕ) :
    recip (poch b b n) =
      ∑ j ∈ Finset.range (n + 1),
        ((if j = 0 then 1 else 1 + b ^ j) * C ((-1 : ℤ) ^ j) * b ^ pentagonal (j : ℤ)) *
          (recip (poch b b (n - j)) * recip (poch b b (n + j))) := by
  rw [← pentagonal_finite hb]
  have hsplit : Finset.Icc (-(n : ℤ)) (n : ℤ) =
      Finset.Icc (-(n : ℤ)) (-1) ∪ Finset.Icc 0 (n : ℤ) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; simp; omega)]
  have hpos :
      (∑ j ∈ Finset.Icc 0 (n : ℤ), pentTerm b n j) =
        ∑ j ∈ Finset.range (n + 1), pentTerm b n (j : ℤ) := by
    refine Finset.sum_nbij' Int.toNat Int.ofNat ?_ ?_ ?_ ?_ (fun j hj => ?_)
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
      change 0 ≤ (j : ℤ) ∧ (j : ℤ) ≤ n
      omega
    · intro j hj
      have hj' := (Finset.mem_Icc.mp hj).1
      exact Int.toNat_of_nonneg hj' 
    · intro j _; simp
    · have := (Finset.mem_Icc.mp hj).1
      rw [Int.toNat_of_nonneg this]
  have hneg :
      (∑ j ∈ Finset.Icc (-(n : ℤ)) (-1), pentTerm b n j) =
        ∑ j ∈ Finset.range (n + 1), if j = 0 then 0 else pentTerm b n (-(j : ℤ)) := by
    have he (j : ℕ) : (if j = 0 then 0 else pentTerm b n (-(j : ℤ))) =
        if j ≠ 0 then pentTerm b n (-(j : ℤ)) else 0 := by
      by_cases hj : j = 0 <;> simp [hj]
    simp_rw [he]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun j => (-j).toNat) (fun j => -(j : ℤ)) ?_ ?_ ?_ ?_ (fun j hj => ?_)
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j hj; have := (Finset.mem_Icc.mp hj).2; omega
    · intro j _; simp
    · have := (Finset.mem_Icc.mp hj).2
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -j), neg_neg]
  rw [hneg, hpos, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hl : ((n : ℤ) - (j : ℤ)).toNat = n - j := by omega
  have hr : ((n : ℤ) + (j : ℤ)).toNat = n + j := by omega
  have hl' : ((n : ℤ) - -(j : ℤ)).toNat = n + j := by omega
  have hr' : ((n : ℤ) + -(j : ℤ)).toNat = n - j := by omega
  by_cases h : j = 0
  · simp [h, pentTerm, pentagonal_def]
  · have hp : pentagonal (-(j : ℤ)) = pentagonal (j : ℤ) + j := by
      exact_mod_cast (show (pentagonal (-(j : ℤ)) : ℤ) = pentagonal (j : ℤ) + j by
        nlinarith [two_mul_natCast_pentagonal_neg (j : ℤ),
          two_mul_natCast_pentagonal (j : ℤ)])
    rw [ite_eq_right h, ite_eq_right h]
    simp only [pentTerm, Int.negOnePow_neg, Int.coe_negOnePow_natCast, hl, hr, hl', hr',
      hp, pow_add]
    ring

set_option maxHeartbeats 1500000 in
-- The row evaluation normalizes the q-Gauss factors and their shifted products.
private theorem lambdaKernel_eval {x : PS} (hx : constantCoeff x = 0) :
    lambdaKernel x = pochInf (-x) x * recip (pochInf x x) * thetaSum (x ^ 3) := by
  let b := x ^ 2
  let p (n : ℕ) := poch (-1) b n * poch (-x) b n
  let D := pochInf (-x) x * recip (pochInf x x)
  let c (j : ℕ) := (if j = 0 then 1 else 1 + b ^ j) *
    C ((-1 : ℤ) ^ j) * b ^ pentagonal (j : ℤ)
  let H (j t : ℕ) :=
    x ^ j * (x ^ t * (c j * p (j + t) *
      recip (poch b b t) * recip (poch b b (2 * j + t))))
  have hb : constantCoeff b = 0 := by simp [b, hx]
  have hnx : constantCoeff (-x) = 0 := by simp [hx]
  have hnb : constantCoeff (-b) = 0 := by simp [hb]
  have hmix : (-1 : PS) * x = -x := by ring
  have hT (n : ℕ) :
      x ^ n * (poch (-1) x (2 * n) * recip (poch b b n)) =
        ∑ j ∈ Finset.range (n + 1), H j (n - j) := by
    rw [poch_even, hmix]
    change x ^ n * (p n * recip (poch b b n)) = _
    rw [pentagonal_finite_nat hb, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    simp only [H, show j + (n - j) = n by omega, show 2 * j + (n - j) = n + j by omega]
    have hpow : x ^ j * x ^ (n - j) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    change x ^ n * p n * (c j * _) = _
    linear_combination -(c j * p n * recip (poch b b (n - j)) * recip (poch b b (n + j))) * hpow
  have hs : Summable (Function.uncurry H) :=
    summable_double_pow hx hx fun j t => c j * p (j + t) *
      recip (poch b b t) * recip (poch b b (2 * j + t))
  have hreindex : (∑' n, ∑ j ∈ Finset.range (n + 1), H j (n - j)) =
      ∑' j, ∑' t, H j t := by
    simp_rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ H]
    let he := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
    calc
      _ = ∑' a : Σ n : ℕ, Finset.antidiagonal n, (Function.uncurry H ∘ he) a := by
        rw [(he.summable_iff.mpr hs).tsum_sigma' (fun n => (hasSum_fintype _).summable)]
        apply tsum_congr
        intro n
        rw [tsum_fintype]
        calc
          _ = ∑ ij : ↥(Finset.antidiagonal n), H (ij : ℕ × ℕ).1 (ij : ℕ × ℕ).2 :=
            (Finset.sum_finset_coe (fun ij => H ij.1 ij.2) (Finset.antidiagonal n)).symm
          _ = _ := by
            refine Finset.sum_congr rfl fun ij _ => ?_
            have hpair : he ⟨n, ij⟩ = (ij : ℕ × ℕ) := by
              simp [he, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd]
            simp only [Function.comp_apply, hpair, Function.uncurry]
      _ = _ := (he.tsum_eq (Function.uncurry H)).trans hs.tsum_prod
  have hrow (j : ℕ) :
      (∑' t, H j t) =
        D * ((if j = 0 then 1 else 2) * C ((-1 : ℤ) ^ j) * (x ^ 3) ^ (j ^ 2)) := by
    let a := -1 * b ^ j
    let v := -x * b ^ j
    have ha : a * x = v := by dsimp [a, v]; ring
    have hv : v * x = -b * b ^ j := by dsimp [v, b]; ring
    have hav : a * v * x = b * b ^ (2 * j) := by
      rw [show 2 * j = j + j by omega, pow_add]
      dsimp [a, v, b]
      ring
    have hv0 : constantCoeff v = 0 := by simp [v, hx]
    have ht :
        (∑' t, H j t) =
          (x ^ j * c j * p j * recip (poch b b (2 * j))) *
            (∑' t : ℕ, x ^ t * (poch a b t * poch v b t *
              recip (poch b b t) * recip (poch (a * v * x) b t))) := by
      rw [← (summable_weighted_pow hx _).tsum_mul_left]
      refine tsum_congr fun t => ?_
      simp only [H, p, poch_add (-1) b j, poch_add (-x) b j, poch_add b b (2 * j)]
      rw [hav, inv_mul_of_normalized (cc_poch hb _) (cc_poch (by simp [hb]) _)]
      unfold a v
      ring
    rw [ht, q_gauss a hv0 hb hx, ha, hv, hav,
      inv_mul_pochInf_shift hnx hb, inv_mul_pochInf_shift hnb hb,
      inv_pochInf_shift hb hb]
    have hD₁ := pochInf_even (-x) hx
    have hD₂ := pochInf_even x hx
    rw [neg_mul, ← pow_two] at hD₁
    rw [← pow_two] at hD₂
    have hD : D = pochInf (-x) b * pochInf (-b) b *
        recip (pochInf x b) * recip (pochInf b b) := by
      unfold D
      rw [hD₁, hD₂, inv_mul_of_normalized (cc_pochInf hx hb) (cc_pochInf hb hb)]
      ring
    have hweights : (if j = 0 then (1 : PS) else 1 + b ^ j) * poch (-1) b j =
        (if j = 0 then (1 : PS) else 2) * poch (-b) b j := by
      cases j with
      | zero => simp [poch]
      | succ j =>
        have h := poch_add (-1 : PS) b 1 j
        simp only [pow_one, show (-1 : PS) * b = -b by ring] at h
        have hzero : poch (-1) b 1 = 2 := by simp [poch]; ring
        have he : poch (-1) b (j + 1) = 2 * poch (-b) b j := by
          rw [Nat.add_comm j 1, h, hzero]
        simp only [Nat.succ_ne_zero, ite_false]
        rw [he, poch_succ (-b), pow_succ' b]
        ring
    have hpow : x ^ j * b ^ pentagonal (j : ℤ) = (x ^ 3) ^ (j ^ 2) := by
      have h : j + 2 * pentagonal (j : ℤ) = 3 * j ^ 2 := by
        exact_mod_cast (show (j : ℤ) + 2 * pentagonal (j : ℤ) = 3 * (j : ℤ) ^ 2 by
          nlinarith [two_mul_natCast_pentagonal (j : ℤ)])
      rw [show b = x ^ 2 from rfl, ← pow_mul, ← pow_mul, ← pow_add, h]
    have hu₁ := inv_mul_cancel (cc_poch hnx j : constantCoeff (poch (-x) b j) = 1)
    have hu₂ := inv_mul_cancel (cc_poch hb (2 * j) : constantCoeff (poch b b (2 * j)) = 1)
    have hu₃ := inv_mul_cancel (cc_poch hnb j : constantCoeff (poch (-b) b j) = 1)
    calc
      _ = (x ^ j * b ^ pentagonal (j : ℤ)) * C ((-1 : ℤ) ^ j) *
        ((if j = 0 then (1 : PS) else 1 + b ^ j) * poch (-1) b j) *
        recip (poch (-b) b j) * D := by
          dsimp [c, p, v]
          rw [hD]
          linear_combination
            (x ^ j * b ^ pentagonal (j : ℤ) * C ((-1 : ℤ) ^ j) *
              ((if j = 0 then (1 : PS) else 1 + b ^ j) * poch (-1) b j) *
              recip (poch (-b) b j) * pochInf (-x) b * pochInf (-b) b *
              recip (pochInf x b) * recip (pochInf b b)) *
              (hu₁ * (recip (poch b b (2 * j)) * poch b b (2 * j)) + hu₂)
      _ = _ := by
        rw [hpow, hweights]
        linear_combination
          ((x ^ 3) ^ (j ^ 2) * C ((-1 : ℤ) ^ j) * (if j = 0 then (1 : PS) else 2) * D) *
          hu₃
  change (∑' n, x ^ n * (poch (-1) x (2 * n) * recip (poch b b n))) = _
  refine (tsum_congr hT).trans (hreindex.trans ((tsum_congr hrow).trans ?_))
  have hZ := summable_weighted_pow (by simp [hx] : constantCoeff (x ^ 3) = 0)
    (fun j => C ((-1 : ℤ) ^ (j + 1)) * (x ^ 3) ^ ((j + 1) ^ 2 - j))
  have hS : Summable (fun j : ℕ => C ((-1 : ℤ) ^ (j + 1)) * (x ^ 3) ^ ((j + 1) ^ 2)) := by
    refine hZ.congr fun j => ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (by nlinarith : j ≤ (j + 1) ^ 2)]
  let f (j : ℕ) := (if j = 0 then (1 : PS) else 2) * C ((-1 : ℤ) ^ j) * (x ^ 3) ^ (j ^ 2)
  have hstep (j : ℕ) : f (j + 1) = 2 * (C ((-1 : ℤ) ^ (j + 1)) * (x ^ 3) ^ ((j + 1) ^ 2)) := by
    simp [f, mul_assoc]
  have hf : Summable f := (summable_nat_add_iff 1).mp
    ((hS.mul_left 2).congr fun j => (hstep j).symm)
  change (∑' j, D * f j) = D * thetaSum (x ^ 3)
  rw [hf.tsum_mul_left]
  apply congrArg (D * ·)
  have h0 : f 0 = 1 := by simp [f]
  unfold thetaSum
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hf), h0, tsum_congr hstep, hS.tsum_mul_left]

private noncomputable abbrev eulerRatio (j i : ℕ) : PS :=
  𝔣 j * invOfUnit (𝔣 i) 1

private noncomputable abbrev overpartitionCube : PS :=
  (𝔣 2 * invOfUnit (𝔣 1 ^ 2) 1) ^ 3

private theorem euler_mul_inv {k : ℕ} (hk : 1 ≤ k) :
    𝔣 k * invOfUnit (𝔣 k) 1 = 1 :=
  mul_invOfUnit _ _ (constantCoeff_qEulerProduct hk)

private theorem euler_ne_zero {k : ℕ} (hk : 1 ≤ k) : 𝔣 k ≠ 0 :=
  fun h => by simpa [h] using constantCoeff_qEulerProduct hk

private theorem lambdaAt_X : lambdaAt X = mockThetaLambda := by
  ext n
  have h := (WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp
    (summable_weighted_pow (by simp : constantCoeff (-(X : PS)) = 0)
      (fun j => poch X (X ^ 2) j * recip (poch (-X) X j))).hasSum n
  unfold lambdaAt
  rw [← h.tsum_eq, tsum_eq_sum (s := Finset.range (n + 1))]
  · simp only [mockThetaLambda, coeff_mk, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp₁ : poch (X : PS) (X ^ 2) j =
        ∏ k ∈ Finset.range j, (1 - X ^ (2 * k + 1)) := by
      unfold poch
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← pow_mul, ← pow_succ']
    have hp₂ : poch (-(X : PS)) X j =
        ∏ k ∈ Finset.range j, (1 + X ^ (k + 1)) := by
      unfold poch
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [neg_mul, sub_neg_eq_add, ← pow_succ']
    have hs : (-(X : PS)) ^ j = (-1 : PS) ^ j * X ^ j := by rw [← mul_pow, neg_one_mul]
    rw [hp₁, hp₂, hs]
    simp only [mul_assoc]
  · intro j hj
    have hj' : n < j := by
      simp only [Finset.mem_range, not_lt] at hj
      omega
    exact coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast hj')
      (order_weighted_pow (by simp : constantCoeff (-(X : PS)) = 0) _ _))

private theorem rescale_lambdaAt :
    rescale (-1 : ℤ) (lambdaAt X) = lambdaAt (-X) := by
  let r : PS →+* PS := rescale (-1 : ℤ)
  have hcont : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    simp only [r, coeff_rescale]
    exact tendsto_const_nhds.mul (WithPiTopology.continuous_coeff ℤ n).continuousAt
  have hr {F : PS} (h : constantCoeff F = 1) : r (recip F) = recip (r F) := by
    have hc : constantCoeff (r F) = 1 := by
      change constantCoeff (rescale (-1 : ℤ) F) = 1
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply, h]
    have hprod : r F * r (recip F) = 1 := by
      rw [← map_mul, mul_comm, inv_mul_cancel h, map_one]
    simpa only [mul_one] using eq_inv_mul hc hprod
  have hmap (a b : PS) (n : ℕ) : r (poch a b n) = poch (r a) (r b) n := by
    simp [poch]
  change r (lambdaAt X) = _
  unfold lambdaAt
  rw [(summable_weighted_pow (by simp : constantCoeff (-(X : PS)) = 0) _).map_tsum r hcont]
  apply tsum_congr
  intro n
  rw [map_mul, map_mul, map_pow, hr (cc_poch (by simp) _), hmap, hmap,
    map_pow, map_neg]
  rw [show r X = -X from rescale_neg_one_X]

private theorem pochInf_X (k : ℕ) :
    pochInf ((X : PS) ^ k) (X ^ k) = 𝔣 k := by
  unfold pochInf qEulerProduct
  refine tprod_congr fun n => ?_
  rw [← pow_succ', ← pow_mul]

private theorem thetaSum_X_pow (k : ℕ) (hk : k ≠ 0) :
    thetaSum ((X : PS) ^ k) = expand k hk signedSquares := by
  let U (j : ℕ) : PS := C ((-1 : ℤ) ^ (j + 1)) * (X : PS) ^ (j + 1) ^ 2
  have hU : Summable U := by
    refine (summable_weighted_pow (by simp : constantCoeff (X : PS) = 0)
      (fun j => C ((-1 : ℤ) ^ (j + 1)) * X ^ ((j + 1) ^ 2 - j))).congr ?_
    intro j
    change _ = C ((-1 : ℤ) ^ (j + 1)) * X ^ (j + 1) ^ 2
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (by nlinarith : j ≤ (j + 1) ^ 2)]
  have hpos : (∑' j, U j) = positiveSquares := by
    ext n
    rw [← ((WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hU.hasSum n).tsum_eq,
      tsum_eq_sum (s := Finset.range n), coeff_positiveUnilateralSeries]
    · refine Finset.sum_nbij' Nat.succ (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at *; omega
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at *; omega
      · intro j _; simp
      · intro j hj; have := (Finset.mem_Icc.mp hj).1; omega
      · intro j _
        dsimp [U]
        simp only [coeff_C_mul_X_pow, eq_comm (a := n)]
    · intro j hj
      dsimp [U]
      rw [coeff_C_mul_X_pow, ite_eq_right]
      have hj' : n ≤ j := by simpa using hj
      nlinarith
  have hcont : Continuous (expand k hk : PS → PS) := by
    rw [continuous_iff_continuousAt]
    intro F
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    by_cases hd : k ∣ n
    · simpa only [coeff_expand, hd, ite_true] using
        (WithPiTopology.continuous_coeff ℤ (n / k)).tendsto F
    · simp only [coeff_expand, hd, ite_false]
      exact tendsto_const_nhds
  have hθ : signedSquares = 1 + 2 * positiveSquares :=
    qEulerProduct_square_theta_identity.2
  rw [hθ, ← hpos, map_add, map_one, map_mul, map_ofNat,
    hU.map_tsum (expand k hk) hcont]
  unfold thetaSum
  apply congrArg (fun t : PS => 1 + 2 * t)
  exact tsum_congr fun j => by simp [U]

private theorem lambda_even_series :
    mockThetaLambda + rescale (-1 : ℤ) mockThetaLambda =
      2 * expand 2 (by decide) (eulerRatio 2 1 ^ 3 * E signedSquares) := by
  let x : PS := X ^ 2
  let b : PS := X ^ 4
  have hx : constantCoeff x = 0 := by simp [x]
  have hb : b = x ^ 2 := by dsimp [b, x]; rw [← pow_mul]
  have hsplit : 𝔣 2 = pochInf x b * 𝔣 4 := by
    rw [← pochInf_X 2, ← pochInf_X 4]
    simpa only [← pow_two, ← hb] using pochInf_even x hx
  have hsign : pochInf (-x) x = recip (𝔣 2) * 𝔣 4 := by
    apply eq_inv_mul (constantCoeff_qEulerProduct (by decide : 1 ≤ 2))
    simpa only [← pochInf_X 2, ← pochInf_X 4, ← hb] using pochInf_neg x hx
  have hInv : recip (pochInf x b) = 𝔣 4 * recip (𝔣 2) := by
    have hcc : constantCoeff (pochInf x b) = 1 := cc_pochInf hx (by simp [b])
    have hprod : pochInf x b * (𝔣 4 * recip (𝔣 2)) = 1 := by
      rw [← mul_assoc, ← hsplit, euler_mul_inv (by decide : 1 ≤ 2)]
    simpa only [mul_one] using (eq_inv_mul hcc hprod).symm
  have he : expand 2 (by decide : 2 ≠ 0) (eulerRatio 2 1) = eulerRatio 4 2 := by
    unfold eulerRatio
    let R := (expand 2 (by decide) : PS →ₐ[ℤ] PS)
    change R (𝔣 2 * recip (𝔣 1)) = _
    have hR₁ : R (𝔣 1) = 𝔣 2 := expand_qEulerProduct 2 1 (by decide) (by decide)
    have hR₂ : R (𝔣 2) = 𝔣 4 := expand_qEulerProduct 2 2 (by decide) (by decide)
    have hr : R (recip (𝔣 1)) = recip (𝔣 2) := by
      have hprod : 𝔣 2 * R (recip (𝔣 1)) = 1 := by
        rw [← hR₁, ← map_mul, euler_mul_inv (by decide : 1 ≤ 1), map_one]
      simpa only [mul_one] using
        eq_inv_mul (constantCoeff_qEulerProduct (by decide : 1 ≤ 2)) hprod
    rw [map_mul, hR₂, hr]
  have hX : x ^ 3 = (X : PS) ^ 6 := by dsimp [x]; rw [← pow_mul]
  have hExp : expand 2 (by decide : 2 ≠ 0) (E signedSquares) =
      expand 6 (by decide) signedSquares :=
    (expand_mul 2 (by decide) 3 (by decide) signedSquares).symm
  rw [← lambdaAt_X, rescale_lambdaAt, lambdaAt_bisection (u := X) (by simp),
    lambdaKernel_eval hx, hX, thetaSum_X_pow 6 (by decide), ← hExp,
    map_mul, map_pow, he, pochInf_X 2, pochInf_X 4]
  change 2 * 𝔣 4 * recip (pochInf x b) * (pochInf (-x) x * recip (𝔣 2) *
    expand 2 (by decide) (E signedSquares)) = _
  rw [hInv, hsign]
  unfold eulerRatio
  ring

private theorem coeff_lambda_even (n : ℕ) :
    coeff (2 * n) mockThetaLambda = coeff n (eulerRatio 2 1 ^ 3 * E signedSquares) := by
  have h := congrArg (coeff (2 * n)) lambda_even_series
  have hC : (2 : PS) = C 2 := by simp
  have hp : (-1 : ℤ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  rw [map_add, coeff_rescale, hp, one_mul, hC, coeff_C_mul, coeff_expand_mul] at h
  omega

/-! ### Extracting the residue class and expanding the theta factors -/

private theorem tripartition_coeff (n : ℕ) :
    coeff n (eulerRatio 2 1 ^ 3) = (regularTripartitionCount 2 n : ℤ) := by
  have hp := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ
    (m := 2) (by decide)
  have h :=
    (hasProd_qEulerProduct 1 (by decide)).mul hp
  have hh : HasProd (fun i : ℕ => (1 : PS) - X ^ (2 * (i + 1)))
      (𝔣 1 * PowerSeries.mk (fun k => ((Nat.Partition.countRestricted k 2).card : ℤ))) := by
    convert h using 1
    ext i
    simp only [one_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_one, pow_mul]
    ring_nf
  have hseries : lRegularPartitionSeries ℤ 2 = eulerRatio 2 1 := by
    apply mul_left_cancel₀ (euler_ne_zero (by decide : 1 ≤ 1))
    have heq : lRegularPartitionSeries ℤ 2 =
        PowerSeries.mk (fun k => ((Nat.Partition.countRestricted k 2).card : ℤ)) := by
      ext k
      rw [coeff_lRegularPartitionSeries, coeff_mk]
      change ((Nat.Partition.restricted k (¬ 2 ∣ ·)).card : ℤ) =
        ((Nat.Partition.countRestricted k 2).card : ℤ)
      rw [Nat.Partition.card_restricted_eq_card_countRestricted _ (by decide : 0 < 2)]
    rw [heq, hh.unique (hasProd_qEulerProduct 2 (by decide))]
    exact (by
      unfold eulerRatio
      rw [mul_left_comm, euler_mul_inv (by decide : 1 ≤ 1), mul_one])
  rw [← hseries, coeff_lRegularPartitionSeries_pow,
    regularTripartitionCount_eq_tripleRegularPartitionCount]
  rfl

private theorem coeff_mul_expand_three (F G : PS) (n : ℕ) :
    coeff (3 * n + 1) (F * E G) =
      coeff n (PowerSeries.mk (fun j => coeff (3 * j + 1) F) * G) := by
  rw [mul_comm F, mul_comm (PowerSeries.mk (fun j => coeff (3 * j + 1) F))]
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk]
  refine (Finset.sum_subset (s₁ := (Finset.range (n + 1)).image (3 * ·)) ?_ ?_).symm.trans ?_
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro j hj hnot
    have hd : ¬ 3 ∣ j := by
      rintro ⟨i, rfl⟩
      apply hnot
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hj
        omega), rfl⟩
    rw [coeff_expand_of_not_dvd _ _ _ hd, zero_mul]
  · rw [Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [show 3 * n + 1 - 3 * j = 3 * (n - j) + 1 by omega, coeff_expand_mul]

private theorem tripartition_theta_extract :
    PowerSeries.mk (fun j => coeff (3 * j + 1) (eulerRatio 2 1 ^ 3 * E signedSquares)) =
      3 * 𝔣 3 ^ 3 * E signedSquares * overpartitionCube := by
  let S : PS := PowerSeries.mk (fun j => (regularTripartitionCount 2 (3 * j + 1) : ℤ))
  have h := regularTripartitionCount_two_three_dissection.2.1
  change 𝔣 1 ^ 8 * 𝔣 6 * S = _ at h
  have hcoe : PowerSeries.mk (fun j => coeff (3 * j + 1)
        (eulerRatio 2 1 ^ 3 * E signedSquares)) = S * signedSquares := by
    ext n
    rw [coeff_mk, coeff_mul_expand_three]
    simp only [tripartition_coeff, S]
  have hθ : 𝔣 1 ^ 2 = 𝔣 2 * signedSquares := qEulerProduct_square_theta_identity.1
  have hθ₃ : 𝔣 3 ^ 2 = 𝔣 6 * E signedSquares := by
    have hh := congrArg E hθ
    simpa only [map_pow, map_mul, ← expand_qEulerProduct 3 1 (by decide) (by decide),
      ← expand_qEulerProduct 3 2 (by decide) (by decide)] using hh
  have hinv : 𝔣 1 ^ 2 * invOfUnit (𝔣 1 ^ 2) 1 = 1 := by
    apply mul_invOfUnit
    simp [constantCoeff_qEulerProduct (k := 1) (by decide)]
  have hi : 𝔣 1 ^ 6 * invOfUnit (𝔣 1 ^ 2) 1 ^ 3 = 1 := by
    rw [show 𝔣 1 ^ 6 = (𝔣 1 ^ 2) ^ 3 by rw [← pow_mul], ← mul_pow, hinv, one_pow]
  rw [hcoe]
  apply mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero 8 (euler_ne_zero (k := 1) (by decide)))
      (euler_ne_zero (k := 6) (by decide)))
  calc
    𝔣 1 ^ 8 * 𝔣 6 * (S * signedSquares) = 3 * 𝔣 2 ^ 4 * 𝔣 3 ^ 5 * signedSquares := by
      rw [← mul_assoc, h]
    _ = 3 * 𝔣 2 ^ 3 * 𝔣 3 ^ 3 * (𝔣 2 * signedSquares) * (𝔣 3 ^ 2) := by ring
    _ = (𝔣 1 ^ 8 * 𝔣 6) * (3 * 𝔣 3 ^ 3 * E signedSquares * overpartitionCube) := by
      rw [← hθ, hθ₃]
      calc
        _ = (3 * 𝔣 2 ^ 3 * 𝔣 3 ^ 3 * 𝔣 1 ^ 2 * (𝔣 6 * E signedSquares)) *
            (𝔣 1 ^ 6 * invOfUnit (𝔣 1 ^ 2) 1 ^ 3) := by rw [hi, mul_one]
        _ = _ := by unfold overpartitionCube; ring

private theorem coeff_mul_of_finite_terms {ι : Type*} (s : Finset ι)
    (d : ι → ℕ) (w : ι → ℤ) (n : ℕ) (F G : PS)
    (h : ∀ j ≤ n, coeff j F = ∑ i ∈ s, if j = d i then w i else 0) :
    coeff n (F * G) =
      ∑ i ∈ s.filter (fun i => d i ≤ n), w i * coeff (n - d i) G := by
  let P : PS := ∑ i ∈ s, C (w i) * X ^ d i
  have hP : ∀ j ≤ n, coeff j F = coeff j P := by
    intro j hj
    rw [h j hj]
    simp only [P, map_sum, coeff_C_mul_X_pow]
  calc
    coeff n (F * G) = coeff n (P * G) := by
      simp only [coeff_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hP _ (by have := Finset.mem_antidiagonal.mp ha; omega)]
    _ = _ := by
      simp only [P, Finset.sum_mul, map_sum, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp

private theorem coeff_expand_finite_terms (F : PS) (e : ℕ → ℕ) (w : ℕ → ℤ)
    (he : ∀ m, m ≤ e m) (hF : ∀ j,
      coeff j F = ∑ m ∈ Finset.range (j + 1), if j = e m then w m else 0)
    {n j : ℕ} (hj : j ≤ n) :
    coeff j (E F) = ∑ m ∈ Finset.range (n + 1), if j = 3 * e m then w m else 0 := by
  by_cases h : 3 ∣ j
  · obtain ⟨t, rfl⟩ := h
    rw [coeff_expand_mul, hF]
    simp only [Nat.mul_right_inj (by decide : 3 ≠ 0)]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    apply ite_eq_right
    have := he i
    simp only [Finset.mem_range, not_lt] at hi
    omega
  · rw [coeff_expand_of_not_dvd _ _ _ h]
    symm
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => h ?_
    exact ⟨e i, hi⟩

private theorem triangular_le (m : ℕ) : m ≤ (m + 1).choose 2 := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    have h := two_mul_choose_two_succ (m + 1)
    nlinarith

private theorem triangle_degree (m : ℕ) :
    3 * (m + 1).choose 2 = 3 * m * (m + 1) / 2 := by
  rw [mul_assoc, ← two_mul_choose_two_succ]
  rw [show 3 * (2 * (m + 1).choose 2) = (3 * (m + 1).choose 2) * 2 by ring]
  omega

private theorem coeff_cube_terms {j n : ℕ} (hj : j ≤ n) :
    coeff j (𝔣 3 ^ 3) =
      ∑ m ∈ Finset.range (n + 1), if j = 3 * m * (m + 1) / 2 then
        (-1 : ℤ) ^ m * (2 * m + 1) else 0 := by
  have hc : 𝔣 3 ^ 3 = E jacobiCubeSeries := by
    rw [← expand_qEulerProduct 3 1 (by decide) (by decide), ← map_pow,
      qEulerProduct_one, pentagonalSeries_pow_three]
  rw [hc]
  simp_rw [← triangle_degree]
  refine coeff_expand_finite_terms _ _ _ triangular_le ?_ hj
  intro i
  simp only [jacobiCubeSeries, coeff_mk]
  exact Finset.sum_congr rfl fun m _ => by simp only [eq_comm (a := i)]

private theorem square_le (m : ℕ) : m ≤ m ^ 2 := by
  cases m with
  | zero => simp
  | succ m => nlinarith

private theorem coeff_square_terms {j n : ℕ} (hj : j ≤ n) :
    coeff j (E positiveSquares) =
      ∑ k ∈ Finset.Icc 1 n, if j = 3 * k ^ 2 then (-1 : ℤ) ^ k else 0 := by
  by_cases h : 3 ∣ j
  · obtain ⟨t, rfl⟩ := h
    rw [coeff_expand_mul, coeff_positiveUnilateralSeries]
    refine (Finset.sum_congr rfl (fun k _ => ?_)).trans
      (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun k hkn hk => ?_)
    · simp only [Nat.mul_right_inj (by decide : 3 ≠ 0), eq_comm]
    · apply ite_eq_right
      have := square_le k
      simp only [Finset.mem_Icc, not_and, not_le] at hk
      have hk' := hk ((Finset.mem_Icc.mp hkn).1)
      omega
  · rw [coeff_expand_of_not_dvd _ _ _ h]
    symm
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => h ⟨k ^ 2, hk⟩

private theorem coeff_overpartition_convolution (n : ℕ) :
    coeff n (3 * 𝔣 3 ^ 3 * E signedSquares * overpartitionCube) =
      3 * ∑ m ∈ (Finset.range (n + 1)).filter (fun m => 3 * m * (m + 1) / 2 ≤ n),
          (-1) ^ m * (2 * m + 1 : ℤ) * coeff (n - 3 * m * (m + 1) / 2) overpartitionCube +
        6 * ∑ m ∈ Finset.range (n + 1), ∑ k ∈ (Finset.Icc 1 n).filter
            (fun k => 3 * k ^ 2 + 3 * m * (m + 1) / 2 ≤ n),
          (-1) ^ (m + k) * (2 * m + 1 : ℤ) *
            coeff (n - 3 * k ^ 2 - 3 * m * (m + 1) / 2) overpartitionCube := by
  have hθ : signedSquares = 1 + 2 * positiveSquares :=
    qEulerProduct_square_theta_identity.2
  have hsplit : 3 * 𝔣 3 ^ 3 * E signedSquares * overpartitionCube =
      C 3 * (𝔣 3 ^ 3 * overpartitionCube) +
      C 6 * (𝔣 3 ^ 3 * (E positiveSquares * overpartitionCube)) := by
    rw [hθ, map_add, map_one, map_mul, map_ofNat]
    simp only [map_ofNat]
    ring
  rw [hsplit, map_add, coeff_C_mul, coeff_C_mul, coeff_mul_of_finite_terms _ _ _ _ _ _
    (fun _ h => coeff_cube_terms h), coeff_mul_of_finite_terms _ _ _ _ _ _
    (fun _ h => coeff_cube_terms h)]
  congr 1
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  set d := 3 * m * (m + 1) / 2
  by_cases hd : d ≤ n
  · rw [ite_eq_left hd, coeff_mul_of_finite_terms (Finset.Icc 1 n) _ _ _ _ _
      (fun _ h => coeff_square_terms (le_trans h (Nat.sub_le _ _))), Finset.mul_sum]
    have hf : (Finset.Icc 1 n).filter (fun k => 3 * k ^ 2 ≤ n - d) =
        (Finset.Icc 1 n).filter (fun k => 3 * k ^ 2 + d ≤ n) := by
      ext k
      simp only [Finset.mem_filter]
      rw [Nat.le_sub_iff_add_le hd]
    rw [hf]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, Nat.sub_right_comm n d (3 * k ^ 2)]
    ring
  · rw [ite_eq_right hd, Finset.sum_eq_zero]
    intro k hk
    have := (Finset.mem_filter.mp hk).2
    omega

/-- **Coefficients of the mock theta function $\lambda$ at indices $6n+2$.** Write
$\lambda(q) = \sum_{n \ge 0} P_\lambda(n) q^n$ for the sixth-order mock theta function $\lambda$,
let $f_k = \prod_{m \ge 1} (1 - q^{km})$, and let $\overline{p}_3(j)$ be the coefficient of
$q^j$ in $(f_2/f_1^2)^3$. Then for every $n \ge 0$,
$$
P_\lambda(6n+2) = 3 \sum_{m \ge 0,\ 3m(m+1)/2 \le n} (-1)^m (2m+1)\,
\overline{p}_3\bigl(n - 3m(m+1)/2\bigr) +
6 \sum_{m \ge 0} \sum_{k \ge 1,\ 3k^2 + 3m(m+1)/2 \le n} (-1)^{m+k} (2m+1)\,
\overline{p}_3\bigl(n - 3k^2 - 3m(m+1)/2\bigr).
$$

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Theorem 9 (`integers-2025-A72-thm-9`). -/
public theorem mockThetaLambda_six_mul_add_two_eq_sum_overpartition (n : ℕ) :
    coeff (6 * n + 2) mockThetaLambda =
      3 * ∑ m ∈ (Finset.range (n + 1)).filter (fun m => 3 * m * (m + 1) / 2 ≤ n),
          (-1) ^ m * (2 * m + 1 : ℤ) *
            coeff (n - 3 * m * (m + 1) / 2) ((𝔣 2 * invOfUnit (𝔣 1 ^ 2) 1) ^ 3) +
        6 * ∑ m ∈ Finset.range (n + 1), ∑ k ∈ (Finset.Icc 1 n).filter
            (fun k => 3 * k ^ 2 + 3 * m * (m + 1) / 2 ≤ n),
          (-1) ^ (m + k) * (2 * m + 1 : ℤ) *
            coeff (n - 3 * k ^ 2 - 3 * m * (m + 1) / 2) ((𝔣 2 * invOfUnit (𝔣 1 ^ 2) 1) ^ 3)
    := by
  rw [show 6 * n + 2 = 2 * (3 * n + 1) by omega, coeff_lambda_even]
  have h := congrArg (coeff n) tripartition_theta_extract
  rw [coeff_mk] at h
  rw [h, coeff_overpartition_convolution]

end MetaMathlibExt
