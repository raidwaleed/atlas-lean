/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.RandomnessExtraction.LeftoverHashStrongExtractor

namespace Cslib.Crypto.LeftoverHash.Test

open Cslib.Algorithms.Lean.UniversalHashing
open Cslib.Security.QuantitativeInformationFlow
open scoped Cslib.Probability.PMF

/-- The inner-product hash on `3`-bit strings: the parity of the bitwise AND of seed and input. -/
private def ipHash (s x : Fin (2 ^ 3)) : Fin (2 ^ 1) :=
  if (List.range 3).countP (fun b => (s.val &&& x.val).testBit b) % 2 = 1 then 1 else 0

private lemma ipHash_universal : IsUniversalOn Finset.univ ipHash := by
  unfold IsUniversalOn ipHash
  decide

private lemma vulnerability_uniform (r : ℕ) :
    vulnerability (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ r))) ≤
      (2 : ℝ) ^ (-(r : ℝ)) := by
  rw [vulnerability_le_iff]
  intro x
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  simp

/-- Positive test for `leftoverHash_isStrongExtractor`: the inner-product family on `3`-bit
seeds and inputs is `2`-universal, so it is a strong `(3, 1/2)`-extractor to one bit; for the
uniform source on `3` bits the joint seed-output law is within `1/2` of uniform. -/
example : dist ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ 3))).bind fun s =>
        (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ 3))).map fun x => (s, ipHash s x))
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ 3) × Fin (2 ^ 1))) ≤ 1 / 2 := by
  have h := leftoverHash_isStrongExtractor 3 3 1 ipHash 3 (1 / 2) ipHash_universal
    (by norm_num) (by norm_num [Real.logb_self_eq_one])
  exact h _ (by simpa only [Nat.cast_ofNat] using vulnerability_uniform 3)

/-- Negative boundary test for `leftoverHash_isStrongExtractor`: the constant hash family from
`6` bits to one bit with a `0`-bit seed is not `2`-universal; with `k = 6` and `ε = 1/4` all
other hypotheses hold (`1 ≤ 6 - 2 log₂ 4`), yet for the uniform source the joint law is the
point mass at `(0, 0)`, at distance `1/2 > 1/4` from uniform, so it is not a strong
`(6, 1/4)`-extractor. -/
example : ¬ IsStrongExtractor (n := 6) (d := 0) (m := 1) (fun _ _ => 0) 6 (1 / 4) := by
  intro h
  have hd := h (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ 6)))
    (by simpa only [Nat.cast_ofNat] using vulnerability_uniform 6)
  have hk : (fun s : Fin (2 ^ 0) =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ 6))).map
        fun x => (s, (fun (_ : Fin (2 ^ 6)) (_ : Fin (2 ^ 0)) => (0 : Fin (2 ^ 1))) x s)) =
      fun _ => PMF.pure (0, 0) := by
    funext s
    rw [show s = 0 from Fin.ext (Nat.lt_one_iff.1 (by simp))]
    exact PMF.map_const _ _
  rw [hk, PMF.bind_const, Cslib.Probability.PMF.dist_eq, Fintype.sum_prod_type] at hd
  simp [PMF.pure_apply, Cslib.Probability.PMF.uniformOfFintype_apply, Fin.sum_univ_two] at hd
  norm_num at hd

end Cslib.Crypto.LeftoverHash.Test
