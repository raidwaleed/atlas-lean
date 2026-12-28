/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStar
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionMemLStarClosureIffZeckendorfRevBarEq
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear
import MathlibExt.NumberTheory.Digits.ZeckendorfRealExpansion
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Comparing Zeckendorf evaluations with the numerator of the ratio

For a periodic Zeckendorf pair with fundamental weights, an admissible word in the smaller
collection has smaller-system value at most the rescaled ratio at `y` whenever `0 < y < 1`
and its larger-system value is at most `y`. For finite words there is equality at that value.
-/

namespace MetaMathlibExt

open Finset Filter

variable {L L' : List ℕ} {Q Q' : ℕ → ℝ} {w : ℕ → ℕ}

private abbrev cut (w : ℕ → ℕ) (n i : ℕ) := if i < n then w i else 0

private theorem eval_cut (R : ℕ → ℝ) (w : ℕ → ℕ) (n : ℕ) :
    zeckendorfRealEval R (cut w n) = ∑ i ∈ range n, (w i : ℝ) * R i := by
  unfold zeckendorfRealEval
  rw [tsum_eq_sum (s := range n) (fun i hi => by simp [cut, mem_range.not.mp hi])]
  exact sum_congr rfl fun i hi => by simp [cut, mem_range.mp hi]

private theorem cut_eq {n : ℕ} (hz : ∀ i ≥ n, w i = 0) : cut w n = w := by
  funext i
  exact ite_eq_left_iff.mpr fun hi => (hz i (le_of_not_gt hi)).symm

/-- The digit series of a member of a fundamental collection is summable. -/
public theorem IsLStarFundamentalSequence.summable_eval (h : IsLStarFundamentalSequence L Q)
    (hw : w ∈ lStarCollection L) : Summable fun i => (w i : ℝ) * Q i :=
  lStarCollection.summable_of_mem h.bijOn hw

private theorem eval_le_of_lex (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) {u v : ℕ → ℕ} (hu : u ∈ lStarCollection L)
    (hv : v ∈ lStarCollection L) :
    toLex u ≤ toLex v ↔ zeckendorfRealEval Q u ≤ zeckendorfRealEval Q v := by
  have e := ((existsUnique_lStar_fundamentalSequence L hL he).2 Q hQ.strictAnti hQ.mem_Ioo
    hQ.bijOn).1 v hv u hu
  unfold zeckendorfRealEval
  rw [← not_lt, ← not_lt, ← e]
  exact not_congr ⟨fun ⟨i, h, h'⟩ => ⟨i, h', h⟩, fun ⟨i, h, h'⟩ => ⟨i, h', h⟩⟩

private theorem finite_mem_large (hp : IsPeriodicZeckendorfPair L L') (hw : w ∈ lStarCollection L)
    {n : ℕ} (hz : ∀ i ≥ n, w i = 0) : w ∈ lStarCollection L' := by
  have e := cut_eq hz
  have hn : cut w n ≠ 0 := e.symm ▸ hw.1
  exact e ▸ (hp.truncate_mem (Or.inl hw) n hn).2

private theorem eval_le_closure (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hw : w ∈ lStarCollection L)
    {v : ℕ → ℕ} (hv : v ∈ lStarClosure L) (hle : toLex w ≤ toLex v) :
    zeckendorfRealEval Q w ≤ zeckendorfRealEval Q v := by
  rcases hle.eq_or_lt with heq | ⟨k, hpre, hk⟩
  · rw [toLex_inj.mp heq]
  have nonneg (i : ℕ) : 0 ≤ (v i : ℝ) * Q i := mul_nonneg (Nat.cast_nonneg _) (hQ.pos i).le
  have hs : Summable fun i => (v i : ℝ) * Q i := by
    apply summable_of_sum_range_le nonneg (c := 1)
    intro n
    rw [← eval_cut]
    by_cases h : cut v n = 0
    · rw [h, zeckendorfRealEval_zero]; exact zero_le_one
    exact (hQ.bijOn.mapsTo (hp.truncate_mem hv n h).1).2.le
  have hc : cut v (k + 1) ≠ 0 := fun h => hk.not_ge (by
    have e := congrFun h k
    simp only [cut, Nat.lt_succ_self, ↓reduceIte, Pi.zero_apply] at e
    simp [e])
  have lt : toLex w < toLex (cut v (k + 1)) := ⟨k, fun j hj => by
    simpa [cut, show j < k + 1 by omega] using hpre j hj, by simpa [cut] using hk⟩
  have le := (eval_le_of_lex hp.two_le_length hp.head_ne_zero hQ hw
    (hp.truncate_mem hv (k + 1) hc).1).mp lt.le
  rw [eval_cut] at le
  exact le.trans (hs.sum_le_tsum _ fun i _ => nonneg i)

private theorem eval_le_bar (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hw : w ∈ lStarCollection L) {m : ℕ} (hz : ∀ i ≥ m, w i = 0) {v : ℕ → ℕ}
    (hv : v ∈ lStarCollection L') (hle : zeckendorfRealEval Q' w ≤ zeckendorfRealEval Q' v) :
    zeckendorfRealEval Q w ≤ zeckendorfRealEval Q (zeckendorfRevBar L v) := by
  rcases zeckendorfRevBar_eq_max_or_le hp hv with h | ⟨hvle, hmem⟩
  · have hmax : zeckendorfRealEval Q (maxLStarBlock L 0) = 1 :=
      (hQ.maxBlock hp.two_le_length hp.head_ne_zero 0).1.tsum_eq.trans (pow_zero _)
    rw [h, hmax]
    exact (hQ.bijOn.mapsTo hw).2.le
  · exact eval_le_closure hp hQ hw hmem (((eval_le_of_lex hp.two_le_length' hp.head_ne_zero'
      hQ' (finite_mem_large hp hw hz) hv).mpr hle).trans hvle)

private theorem eval_drop (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) (hw : w ∈ lStarCollection L) {m : ℕ}
    (hz : ∀ i < m, w i = 0) :
    zeckendorfRealEval Q w = Q 0 ^ m * zeckendorfRealEval Q (fun i => w (i + m)) := by
  obtain ⟨I, hI⟩ := hw.2
  have hs := (hI.tsum_split hL he hQ.strictAnti hQ.mem_Ioo hQ.bijOn (hI.free_of_zero_below he hz)).1
  rwa [sum_eq_zero (fun i hi => by simp [hz i (mem_range.mp hi)]), zero_add] at hs

private theorem exists_shell {b y : ℝ} (hb' : b < 1) (hy : y ∈ Set.Ioo 0 1) :
    ∃ m : ℕ, b ^ (m + 1) ≤ y ∧ y < b ^ m := by
  classical
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hy.1 hb'
  have hex : ∃ k : ℕ, b ^ k ≤ y := ⟨k, hk.le⟩
  have hpos : Nat.find hex ≠ 0 := fun e => hy.2.not_ge (by simpa [e] using Nat.find_spec hex)
  refine ⟨Nat.find hex - 1, ?_, lt_of_not_ge (Nat.find_min hex (by omega))⟩
  simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos)] using Nat.find_spec hex

private theorem finite_comparison (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hw : w ∈ lStarCollection L) {n : ℕ} (hz : ∀ i ≥ n, w i = 0) {y : ℝ}
    (hy : y ∈ Set.Ioo 0 1) (hle : zeckendorfRealEval Q' w ≤ y) :
    let N := zeckendorfDeltaStar L L' Q Q' y * y ^ Real.logb (Q' 0) (Q 0)
    zeckendorfRealEval Q w ≤ N ∧ (zeckendorfRealEval Q' w = y → zeckendorfRealEval Q w = N) := by
  classical
  obtain ⟨hb, hb'⟩ := hQ'.mem_Ioo 0
  have hex := exists_shell hb' hy
  let m := hex.choose
  have hm : Q' 0 ^ (m + 1) ≤ y ∧ y < Q' 0 ^ m := hex.choose_spec
  have hbpow := pow_pos hb m
  let z := y / Q' 0 ^ m
  have hwm := finite_mem_large hp hw hz
  have hzero (i : ℕ) (hi : i < m) : w i = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ w i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have hs := (hQ'.summable_eval hwm).le_tsum i
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hQ'.pos j).le)
    have hpow := pow_le_pow_of_le_one hb.le hb'.le (Nat.succ_le_of_lt hi)
    rw [← hQ'.eq_pow hp.two_le_length' hp.head_ne_zero' i] at hpow
    exact hm.2.not_ge (hpow.trans ((le_mul_of_one_le_left (hQ'.pos i).le h1).trans (hs.trans hle)))
  let u (i : ℕ) := w (i + m)
  have hu := mem_lStarCollection_drop_zero_prefix hp.head_ne_zero hw hzero
  have hu' := mem_lStarCollection_drop_zero_prefix hp.head_ne_zero' hwm hzero
  have ex : zeckendorfRealEval Q' w = Q' 0 ^ m * zeckendorfRealEval Q' u :=
    eval_drop hp.two_le_length' hp.head_ne_zero' hQ' hwm hzero
  have ey : zeckendorfRealEval Q w = Q 0 ^ m * zeckendorfRealEval Q u :=
    eval_drop hp.two_le_length hp.head_ne_zero hQ hw hzero
  have hz01 : z ∈ Set.Ioo 0 1 := ⟨div_pos hy.1 hbpow, (div_lt_one hbpow).mpr hm.2⟩
  have hvex : ∃ v ∈ lStarCollection L', zeckendorfRealEval Q' v = z := hQ'.bijOn.surjOn hz01
  let v := hvex.choose
  have hv : v ∈ lStarCollection L' := hvex.choose_spec.1
  have hvz : zeckendorfRealEval Q' v = z := hvex.choose_spec.2
  let g := Real.logb (Q' 0) (Q 0)
  have hscale : (Q' 0 ^ m) ^ g = Q 0 ^ m := by
    rw [← Real.rpow_natCast_mul hb.le, mul_comm, Real.rpow_mul hb.le,
      Real.rpow_logb hb hb'.ne (hQ.pos 0), Real.rpow_natCast]
  have hN : zeckendorfDeltaStar L L' Q Q' y * y ^ g =
      Q 0 ^ m * zeckendorfRealEval Q (zeckendorfRevBar L v) := by
    rw [zeckendorfDeltaStar, dite_eq_left hex, zeckendorfDeltaStarOne, dite_eq_left hvex]
    change zeckendorfRealEval Q (zeckendorfRevBar L v) / (y / Q' 0 ^ m) ^ g * y ^ g = _
    rw [Real.div_rpow hy.1.le hbpow.le, hscale, div_div_eq_mul_div,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy.1 _).ne', mul_comm]
  dsimp only
  rw [show Real.logb (Q' 0) (Q 0) = g from rfl, hN, ey]
  have hcmp : zeckendorfRealEval Q' u ≤ zeckendorfRealEval Q' v ↔ zeckendorfRealEval Q' w ≤ y := by
    rw [hvz, ex, mul_comm, ← le_div_iff₀ hbpow]
  refine ⟨mul_le_mul_of_nonneg_left (eval_le_bar hp hQ hQ' hu (m := n)
    (fun i hi => hz (i + m) (by omega)) hv (hcmp.mpr hle)) (pow_pos (hQ.pos 0) m).le, ?_⟩
  intro heq
  have huv : u = v := hQ'.bijOn.injOn hu' hv (by
    rw [hvz, eq_div_iff hbpow.ne', mul_comm, ← ex, heq])
  rw [← huv, (mem_lStarClosure_iff_zeckendorfRevBar_eq hp hu').mp (Or.inl hu)]

/-- Weights in the larger collection are obtained by multiplying the smaller weights
by a geometric factor. -/
public theorem IsPeriodicZeckendorfPair.weight_eq_ratio_pow_mul (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q') (i : ℕ) :
    Q' i = (Q' 0 / Q 0) ^ (i + 1) * Q i := by
  rw [hQ.eq_pow hp.two_le_length hp.head_ne_zero i,
    hQ'.eq_pow hp.two_le_length' hp.head_ne_zero' i, div_pow,
    div_mul_cancel₀ _ (pow_pos (hQ.pos 0) _).ne']

/-- A smaller-system digit expansion is summable also with the larger system's weights. -/
public theorem IsPeriodicZeckendorfPair.summable_eval_large (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hw : w ∈ lStarCollection L) : Summable fun i => (w i : ℝ) * Q' i := by
  apply (hQ.summable_eval hw).of_nonneg_of_le
    (fun i => mul_nonneg (Nat.cast_nonneg _) (hQ'.pos i).le)
  intro i
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [hQ.eq_pow hp.two_le_length hp.head_ne_zero i, hQ'.eq_pow hp.two_le_length' hp.head_ne_zero' i]
  exact pow_le_pow_left₀ (hQ'.pos 0).le (hp.first_weight_lt hQ hQ').le _

/-- For a periodic pair with fundamental weights and `0 < y < 1`, the smaller-system value of an
admissible word in the smaller collection is at most the rescaled ratio at `y` whenever the
word's larger-system value is at most `y`. -/
public theorem eval_le_zeckendorfDeltaStar_mul_rpow (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hw : w ∈ lStarCollection L) {y : ℝ} (hy : y ∈ Set.Ioo 0 1)
    (hle : zeckendorfRealEval Q' w ≤ y) :
    zeckendorfRealEval Q w ≤ zeckendorfDeltaStar L L' Q Q' y * y ^ Real.logb (Q' 0) (Q 0) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw.1
  apply le_of_tendsto (hQ.summable_eval hw).hasSum.tendsto_sum_nat
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [← eval_cut]
  have hne : cut w n ≠ 0 := fun h => hk (by simpa only [cut, ite_eq_left hn] using congrFun h k)
  apply (finite_comparison hp hQ hQ' (hp.truncate_mem (Or.inl hw) n hne).1 (n := n)
    (fun i hi => ite_eq_right hi.not_gt) hy ?_).1
  rw [eval_cut]
  exact ((hp.summable_eval_large hQ hQ' hw).sum_le_tsum _
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hQ'.pos i).le)).trans hle

/-- At a finite word in the smaller collection, the rescaled ratio is its smaller-system
value, including when the larger-system evaluation lies on the boundary of a scaling interval. -/
public theorem zeckendorfDeltaStar_mul_rpow_of_finite (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hw : w ∈ lStarCollection L) {n : ℕ} (hz : ∀ i ≥ n, w i = 0) :
    let x := zeckendorfRealEval Q' w
    x ∈ Set.Ioo 0 1 ∧ zeckendorfDeltaStar L L' Q Q' x * x ^ Real.logb (Q' 0) (Q 0) =
      zeckendorfRealEval Q w := by
  have hx := hQ'.bijOn.mapsTo (finite_mem_large hp hw hz)
  exact ⟨hx, ((finite_comparison hp hQ hQ' hw hz hx le_rfl).2 rfl).symm⟩

end MetaMathlibExt
