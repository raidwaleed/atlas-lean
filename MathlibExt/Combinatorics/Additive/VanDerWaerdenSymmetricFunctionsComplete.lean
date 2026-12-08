/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.VanDerWaerdenNonvanishingAlternating
public import MathlibExt.Combinatorics.Additive.VanDerWaerdenSumProductFourEight
public import MathlibExt.Combinatorics.Additive.VanDerWaerdenSumProductNine
public import MathlibExt.Combinatorics.Additive.VanDerWaerdenSumProductPrimeOneModFour
public import MathlibExt.Combinatorics.Additive.VanDerWaerdenSumProductPrimeThreeModFour
public import MathlibExt.Combinatorics.Additive.VanDerWaerdenSumProductThree
public import MathlibExt.Combinatorics.Additive.VanDerWaerdenTransformationSums
public import MathlibExt.Combinatorics.Additive.VanDerWaerdenSumProductEightMul
public import MathlibExt.Combinatorics.Additive.VanDerWaerdenZModTwoEquations

import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.VanDerWaerdenAP

/-!
# Van der Waerden-type vanishing for the sum-minus-product family modulo prime powers

This module proves `MetaMathlibExt.isVanishingFamily_sumAddMulProd_neg_one_prime_pow` (Theorem 4
of Bialostocki and Oles, *On Generalizing the Van Der Waerden Theorem to Some Symmetric Functions*,
INTEGERS 26 (2026), Article A25).

Given a sequence `a : ℕ → ZMod (p ^ k)` and `m > 0`, let `N` be a van der Waerden bound for
`m + 1`-term monochromatic arithmetic progressions in colorings by
`ZMod (p ^ k) × ZMod (p ^ k) × (Fin m → ZMod (p ^ k))`, and set `W = N + m + 1`.
* If `a` contains a window of `W` consecutive units, a monochromatic progression of
  `(prefixSum, prefixProd, next m entries)` with step `d ≥ 1` yields `m` consecutive blocks of
  length `d + 1 > 1`, each consisting of a `(sum = 0, prod = 1)` block of length `d` followed by
  one element `x`, so `∑ - ∏ = x - x = 0`.
* Otherwise every window of length `W` contains a non-unit (hence a multiple of `p`), so every
  block of length `≥ k * W` contains `k` multiples of `p` and therefore has product `0`;
  zero-sum van der Waerden with step multiple `k * W + 2` then gives `m` consecutive blocks
  with both sum and product equal to `0`.
-/

namespace MetaMathlibExt

@[expose] public section

namespace isVanishingFamily_sumAddMulProd_neg_one_prime_pow

private def blockSum {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ) : ZMod n :=
  ∑ i ∈ Finset.range l, a (s + i)

private def blockProd {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ) : ZMod n :=
  ∏ i ∈ Finset.range l, a (s + i)

private lemma blockSum_add {n : ℕ} (a : ℕ → ZMod n) (s l k : ℕ) :
    blockSum a s (l + k) = blockSum a s l + blockSum a (s + l) k := by
  simp [blockSum, Finset.sum_range_add, Nat.add_assoc]

private lemma blockProd_add {n : ℕ} (a : ℕ → ZMod n) (s l k : ℕ) :
    blockProd a s (l + k) = blockProd a s l * blockProd a (s + l) k := by
  simp [blockProd, Finset.prod_range_add, Nat.add_assoc]

private lemma family_neg_one_eq {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ) :
    sumAddMulProdFamily (-1 : ZMod n) l (fun i => a (s + i)) =
      blockSum a s l - blockProd a s l := by
  unfold sumAddMulProdFamily blockSum blockProd
  rw [Fin.sum_univ_eq_sum_range (fun i => a (s + i)),
    Fin.prod_univ_eq_prod_range (fun i => a (s + i))]
  ring

private lemma exists_vdw_bound (κ : Type*) [Finite κ] [Nonempty κ] (m : ℕ) :
    ∃ N, ∀ c : ℕ → κ, ∃ s d, 0 < d ∧ s + m * d ≤ N ∧
      ∀ j ≤ m, c (s + j * d) = c s := by
  let _ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  obtain ⟨N, hN⟩ := vanDerWaerden (Fintype.card κ) (m + 1) Fintype.card_pos (by omega)
  refine ⟨N, fun c => ?_⟩
  obtain ⟨s, d, hs, hd, hbound, hmono⟩ := hN (fun k => e (c k.val))
  simp only [Nat.add_sub_cancel] at hbound
  refine ⟨s, d, hd, hbound, fun j hj => e.injective (hmono j (by omega) (by omega) ?_ ?_)⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right d hj) s).trans hbound
  · exact ⟨hs, (Nat.le_add_right s (m * d)).trans hbound⟩

/-- Appending any single element `x` to a block of sum `0` and product `1` yields a block
where `sum - prod = x - x = 0`. -/
private lemma block_append_one_vanish {n : ℕ} (a : ℕ → ZMod n) (s d : ℕ)
    (hsum : blockSum a s d = 0) (hprod : blockProd a s d = 1) :
    blockSum a s (d + 1) - blockProd a s (d + 1) = 0 := by
  rw [blockSum, Finset.sum_range_succ, blockProd, Finset.prod_range_succ]
  change blockSum a s d + a (s + d) - blockProd a s d * a (s + d) = 0
  rw [hsum, hprod, zero_add, one_mul, sub_self]

/-- Inside a window of `N + m + 1` consecutive units, a monochromatic AP of
`(prefixSum, prefixProd, next m entries)` with step `d ≥ 1` gives `m` consecutive blocks of
length `d + 1 > 1` on which `sum - prod = 0`. -/
private lemma vanishing_of_unit_window {n m N : ℕ} (a : ℕ → ZMod n) (u : ℕ)
    (hN : ∀ c : ℕ → ZMod n × ZMod n × (Fin m → ZMod n),
      ∃ s d, 0 < d ∧ s + m * d ≤ N ∧ ∀ j ≤ m, c (s + j * d) = c s)
    (hu : ∀ i < N + m + 1, IsUnit (a (u + i))) :
    ∃ l, 1 < l ∧ ∃ s, ∀ j < m,
      sumAddMulProdFamily (-1 : ZMod n) l (fun i => a (s + j * l + i)) = 0 := by
  let b (i : ℕ) := a (u + i)
  let c (k : ℕ) := (blockSum b 0 k, blockProd b 0 k, fun i : Fin m => b (k + i))
  obtain ⟨s, d, hd, hbound, hmono⟩ := hN c
  let t (j : ℕ) := s + j * d
  refine ⟨d + 1, by omega, u + s, fun j hj => ?_⟩
  rw [family_neg_one_eq]
  have hstart : u + s + j * (d + 1) = u + (t j + j) := by
    dsimp [t]; ring
  rw [hstart]
  have hend : t (j + 1) + j = (t j + j) + d := by
    dsimp [t]; ring
  have hcolor : c (t j) = c (t (j + 1)) :=
    (hmono j hj.le).trans (hmono (j + 1) hj).symm
  have hS : blockSum b 0 (t j) = blockSum b 0 (t (j + 1)) :=
    congrArg Prod.fst hcolor
  have hP : blockProd b 0 (t j) = blockProd b 0 (t (j + 1)) :=
    congrArg (fun x => x.2.1) hcolor
  have htail (i : ℕ) (hi : i < j) : b (t j + i) = b (t (j + 1) + i) := by
    let i' : Fin m := ⟨i, by omega⟩
    simpa only [c] using congrFun (congrArg (fun x => x.2.2) hcolor) i'
  have hsum : blockSum b (t j + j) d = 0 := by
    have heq : blockSum b 0 (t j + j) = blockSum b 0 (t j + j + d) := by
      rw [← hend, blockSum_add b 0 (t j) j, blockSum_add b 0 (t (j + 1)) j,
        hS, zero_add, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun i hi => htail i (Finset.mem_range.mp hi)
    rw [blockSum_add b 0 (t j + j) d, zero_add] at heq
    exact add_left_cancel (heq.symm.trans (add_zero _).symm)
  have hprod : blockProd b (t j + j) d = 1 := by
    have heq : blockProd b 0 (t j + j) = blockProd b 0 (t j + j + d) := by
      rw [← hend, blockProd_add b 0 (t j) j, blockProd_add b 0 (t (j + 1)) j,
        hP, zero_add, zero_add]
      congr 1
      exact Finset.prod_congr rfl fun i hi => htail i (Finset.mem_range.mp hi)
    rw [blockProd_add b 0 (t j + j) d, zero_add] at heq
    have hunit : IsUnit (blockProd b 0 (t j + j)) := by
      unfold blockProd
      refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun i hi => ?_)
      have hi' : i < t j + j := Finset.mem_range.mp hi
      have htj : t j + j ≤ N + m := by
        have h1 : s + j * d ≤ s + m * d := Nat.add_le_add_left (Nat.mul_le_mul_right d hj.le) s
        dsimp [t]; omega
      simpa only [b, zero_add] using hu i (by omega)
    exact hunit.mul_left_cancel (heq.symm.trans (mul_one _).symm)
  have hz := block_append_one_vanish b (t j + j) d hsum hprod
  simpa only [blockSum, blockProd, b, Nat.add_assoc] using hz

/-- A non-unit in `ZMod (p ^ k)` (`p` prime) is divisible by `(p : ZMod (p ^ k))`. -/
private lemma dvd_of_not_isUnit_prime_pow {p k : ℕ} (hp : p.Prime)
    {x : ZMod (p ^ k)} (hx : ¬ IsUnit x) : (p : ZMod (p ^ k)) ∣ x := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hnotcop : ¬ Nat.Coprime x.val (p ^ k) := by
    intro hcop
    exact hx ((ZMod.isUnit_iff_coprime x.val (p ^ k)).mpr hcop |> fun h => by
      simpa [ZMod.natCast_zmod_val] using h)
  have hnotcop_p : ¬ Nat.Coprime x.val p := fun h => hnotcop (h.pow_right k)
  have hdvd : p ∣ x.val := hp.coprime_iff_not_dvd.not_left.mp (by rwa [Nat.coprime_comm])
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨(q : ZMod (p ^ k)), ?_⟩
  have hcast : ((x.val : ℕ) : ZMod (p ^ k)) = (p : ZMod (p ^ k)) * (q : ZMod (p ^ k)) := by
    rw [hq, Nat.cast_mul]
  simpa [ZMod.natCast_zmod_val] using hcast

/-- If every window of length `W` contains a non-unit in `ZMod (p ^ k)`, then every block of
length `≥ k * W` has product `0`, and zero-sum van der Waerden gives `m` consecutive blocks
where `sum - prod = 0`. -/
private lemma vanishing_of_nonunit_windows {p k m W : ℕ} (hp : p.Prime)
    (a : ℕ → ZMod (p ^ k)) (hw : ∀ s, ∃ i < W, ¬ IsUnit (a (s + i))) :
    ∃ l, 1 < l ∧ ∃ s, ∀ j < m,
      sumAddMulProdFamily (-1 : ZMod (p ^ k)) l (fun i => a (s + j * l + i)) = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hwin (s : ℕ) : (p : ZMod (p ^ k)) ∣ blockProd a s W := by
    obtain ⟨i, hi, hnu⟩ := hw s
    unfold blockProd
    rw [← Finset.mul_prod_erase (Finset.range W) (fun t => a (s + t)) (Finset.mem_range.mpr hi)]
    exact dvd_mul_of_dvd_left (dvd_of_not_isUnit_prime_pow hp hnu) _
  have hpow (r : ℕ) : ∀ s, ((p : ZMod (p ^ k)) ^ r) ∣ blockProd a s (r * W) := by
    induction r with
    | zero => intro s; simp [blockProd]
    | succ r ih =>
      intro s
      rw [Nat.succ_mul, blockProd_add, pow_succ]
      exact mul_dvd_mul (ih s) (hwin (s + r * W))
  have hlong (s l : ℕ) (hl : k * W ≤ l) : blockProd a s l = 0 := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [blockProd_add]
    obtain ⟨q, hq⟩ := hpow k s
    have hpk : (p : ZMod (p ^ k)) ^ k = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hq, hpk, zero_mul, zero_mul]
  let L := k * W + 2
  obtain ⟨d, hd, s, c, hc⟩ := Combinatorics.exists_mono_homothetic_copy
    (Finset.range (m + 1)) (fun t => blockSum a 0 (t * L))
  have hmono (j : ℕ) (hj : j ≤ m) : blockSum a 0 (s * L + j * (d * L)) = c := by
    simpa [nsmul_eq_mul, Nat.add_mul, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.add_comm] using hc j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hL : L ≤ d * L := by
    simpa using Nat.mul_le_mul_right L (Nat.one_le_iff_ne_zero.mpr hd.ne')
  have hLtwo : 1 < L := by dsimp [L]; omega
  have hLW : k * W ≤ L := by dsimp [L]; omega
  refine ⟨d * L, hLtwo.trans_le hL, s * L, fun j hj => ?_⟩
  rw [family_neg_one_eq]
  have hsum := hmono (j + 1) hj
  rw [Nat.succ_mul, ← Nat.add_assoc, blockSum_add, zero_add, hmono j hj.le] at hsum
  have hz : blockSum a (s * L + j * (d * L)) (d * L) = 0 :=
    add_left_cancel (hsum.trans (add_zero _).symm)
  rw [hz, hlong _ _ (hLW.trans hL), sub_self]

end isVanishingFamily_sumAddMulProd_neg_one_prime_pow

open isVanishingFamily_sumAddMulProd_neg_one_prime_pow in
/-- **The sum-minus-product family is vanishing modulo prime powers.** Let $p$ be a prime,
$k > 0$ and $n = p^k$, and let $F_{-1}$ be the family over $\mathbb{Z}/n\mathbb{Z}$ sending a
block $(b_1, \dots, b_l)$ to $\sum_i b_i - \prod_i b_i$. Then $F_{-1}$ is vanishing.

Source: Arie Bialostocki and Vladyslav Oles, *On Generalizing the Van Der Waerden Theorem
to Some Symmetric Functions*, INTEGERS 26 (2026), Article A25, Theorem 4
(`integers-2026-A25-thm-4`). -/
public theorem isVanishingFamily_sumAddMulProd_neg_one_prime_pow {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) :
    IsVanishingFamily (sumAddMulProdFamily (-1 : ZMod (p ^ k))) := by
  have _ := hk
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  intro m _ a
  obtain ⟨N, hN⟩ := exists_vdw_bound
    (ZMod (p ^ k) × ZMod (p ^ k) × (Fin m → ZMod (p ^ k))) m
  by_cases hwin : ∃ u, ∀ i < N + m + 1, IsUnit (a (u + i))
  · obtain ⟨u, hu⟩ := hwin
    exact vanishing_of_unit_window a u hN hu
  · push Not at hwin
    exact vanishing_of_nonunit_windows hp a hwin

end

end MetaMathlibExt
