/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.SmallDescent
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Assembling the small-denominator expansion

A bound on the sum of the layer costs forces the integer remainder to vanish.
Disjointness preserves both the reciprocal sum and the sum of the cardinalities.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

/-- For `t ≥ 3` and `r < 1` with denominator dividing the lcm through `N`, if the
sum of all layer costs is less than `r + 1`, the small descent already represents `r`.
It uses at most two denominators per prime power. Each odd prime power `t < q ≤ N`
forces a denominator `d` satisfying `q² ≤ 5d`. -/
public theorem exists_small_seed {t N : ℕ} (ht : 3 ≤ t) (r : ℚ) (hr : r.den ∣ N.lcmUpto)
    (hr₁ : r < 1) (hcost : (∑ q ∈ Ioc 0 N, layerCost t q) < r + 1) : ∃ S : Finset ℕ,
    0 ∉ S ∧ (∑ n ∈ S, (1 : ℚ) / n) = r ∧ S.card ≤ 2 * ((Ioc 0 N).filter IsPrimePow).card ∧
    (∀ n ∈ S, n ≤ max t.lcmUpto (N ^ 2)) ∧
    ∀ q ∈ Ioc t N, Odd q → IsPrimePow q → ∃ n ∈ S, q ^ 2 ≤ 5 * n := by
  obtain ⟨F, hF, hi⟩ := exists_small_layers ht N r hr
  let S := (Ioc 0 N).biUnion F
  have hd := small_layers_pairwise_disjoint hF
  have hs : (∑ n ∈ S, (1 : ℚ) / n) = ∑ q ∈ Ioc 0 N, ∑ n ∈ F q, (1 : ℚ) / n := sum_biUnion hd
  let R := r - ∑ n ∈ S, (1 : ℚ) / n
  have hR : R.den = 1 := by simpa only [R, hs] using hi
  have hlow : -1 < R := by
    have hb := sum_le_sum (s := Ioc 0 N) fun q hq ↦ (hF q hq).mass
    dsimp only [R]; rw [hs]; linarith
  have hhigh : R < 1 := (sub_le_self r (by positivity)).trans_lt hr₁
  have hnum := (Rat.den_eq_one_iff R).mp hR
  rw [← hnum] at hlow hhigh
  have hlo : (-1 : ℤ) < R.num := by exact_mod_cast hlow
  have hhi : R.num < (1 : ℤ) := by exact_mod_cast hhigh
  have hzero : R = 0 := hnum.symm.trans (by simp [show R.num = 0 by omega])
  refine ⟨S, ?_, (sub_eq_zero.mp hzero).symm, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨q, hq, hmem⟩ := mem_biUnion.mp h
    exact lt_irrefl 0 ((hF q hq).levels 0 hmem).1
  · calc
      S.card = ∑ q ∈ Ioc 0 N, (F q).card := card_biUnion hd
      _ ≤ ∑ q ∈ Ioc 0 N, (if IsPrimePow q then 2 else 0) := sum_le_sum fun q hq ↦ (hF q hq).count
      _ = _ := by rw [← sum_filter]; simp [mul_comm]
  · intro n hn
    obtain ⟨q, hq, hmem⟩ := mem_biUnion.mp hn
    exact ((hF q hq).upper _ hmem).trans
      (max_le_max_left _ (Nat.pow_le_pow_left (mem_Ioc.mp hq).2 2))
  · intro q hq hodd hpow
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hq
    have hqN : q ∈ Ioc 0 N := mem_Ioc.mpr ⟨by omega, hu⟩
    have hcard := (hF q hqN).count_odd hl hpow hodd
    obtain ⟨n, hn⟩ := card_pos.mp (show 0 < (F q).card by omega)
    exact ⟨n, mem_biUnion.mpr ⟨q, hqN, hn⟩, (hF q hqN).lower hl n hn⟩

end MathlibExt.NumberTheory.DenseEgyptian
