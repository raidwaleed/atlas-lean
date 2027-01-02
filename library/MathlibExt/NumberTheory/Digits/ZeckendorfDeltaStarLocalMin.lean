/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.LocalExtr
public import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStarComparison
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear

/-!
# Local minima of the Zeckendorf ratio

For a periodic Zeckendorf pair with fundamental weights, the ratio has a local minimum at the
larger-system evaluation of every finitely supported word admissible in the smaller collection.

## References

* [Sungkon Chang, *Distribution of Zeckendorf Expressions* (INTEGERS 25 (2025), Article A25,
  Proposition 6)][chang2025distribution] (not read; unverified).
-/

namespace MetaMathlibExt

open Finset Filter Topology

variable {L L' : List ℕ} {Q Q' : ℕ → ℝ} {w ε : ℕ → ℕ}

private noncomputable abbrev digitSum (R : ℕ → ℝ) (w : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (w i : ℝ) * R i

private theorem eval_of_finite (R : ℕ → ℝ) {n : ℕ} (hz : ∀ i ≥ n, ε i = 0) :
    zeckendorfRealEval R ε = digitSum R ε n := by
  cases n with
  | zero =>
    have he : ε = 0 := funext fun i => hz i (Nat.zero_le i)
    simp [he, zeckendorfRealEval_zero, digitSum]
  | succ m => exact tsum_digits_eq_sum_range hz

private theorem tail_bound (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hw : w ∈ lStarCollection L) (n : ℕ) :
    zeckendorfRealEval Q' w - digitSum Q' w n ≤
      (Q' 0 / Q 0) ^ (n + 1) * (zeckendorfRealEval Q w - digitSum Q w n) := by
  let r := Q' 0 / Q 0
  have hr : 0 < r := div_pos (hQ'.pos 0) (hQ.pos 0)
  have hr' : r < 1 := (div_lt_one (hQ.pos 0)).mpr (hp.first_weight_lt hQ hQ')
  have hs := hQ.summable_eval hw
  have hs' := hp.summable_eval_large hQ hQ' hw
  unfold zeckendorfRealEval
  rw [← hs'.sum_add_tsum_nat_add n, ← hs.sum_add_tsum_nat_add n]
  change digitSum Q' w n + _ - digitSum Q' w n ≤ r ^ (n + 1) * (digitSum Q w n + _ - digitSum Q w n)
  rw [add_sub_cancel_left, add_sub_cancel_left, ← tsum_mul_left]
  refine ((summable_nat_add_iff n).mpr hs').tsum_le_tsum (fun i => ?_)
    (((summable_nat_add_iff n).mpr hs).mul_left _)
  rw [hp.weight_eq_ratio_pow_mul hQ hQ' (i + n), mul_left_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr'.le (by omega))
    (mul_nonneg (Nat.cast_nonneg _) (hQ.pos _).le)

private theorem prefix_lower (R : ℕ → ℝ) {c : ℕ} (hc : ε c ≠ 0) (hz : ∀ i > c, ε i = 0)
    (h : ∀ i ≤ c, w i = lStarInf L ε i) :
    digitSum R w (c + 1) = zeckendorfRealEval R ε - R c := by
  obtain ⟨hpre, hat, -⟩ := lStarInf_of_last_nonzero L hc hz
  have eq : digitSum R w c = digitSum R ε c := sum_congr rfl fun i hi => by
    rw [h i (mem_range.mp hi).le, hpre i (mem_range.mp hi)]
  rw [eval_of_finite R (n := c + 1) (fun i hi => hz i hi)]
  simp only [digitSum, sum_range_succ] at eq ⊢
  rw [eq, h c le_rfl, hat, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc), Nat.cast_one]
  ring

-- A whole interval to the left of the finite word has numerator at least its value.
private theorem left_bound (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hε : ε ∈ lStarCollection L) {c : ℕ} (hc : ε c ≠ 0) (hz : ∀ i > c, ε i = 0) :
    ∃ b < zeckendorfRealEval Q' ε, ∀ y ∈ Set.Ioo (0 : ℝ) 1, b < y →
      zeckendorfRealEval Q ε ≤ zeckendorfDeltaStar L L' Q Q' y * y ^ Real.logb (Q' 0) (Q 0) := by
  let r := Q' 0 / Q 0
  let x := zeckendorfRealEval Q' ε
  let t := zeckendorfRealEval Q ε
  have ht := hQ.bijOn.mapsTo hε
  have hr : 0 < r := div_pos (hQ'.pos 0) (hQ.pos 0)
  have hr' : r < 1 := (div_lt_one (hQ.pos 0)).mpr (hp.first_weight_lt hQ hQ')
  obtain ⟨δ, hδ, -, hleft⟩ := exists_prefix_eq_of_lStar_near L hp.two_le_length hp.head_ne_zero
    hQ.strictAnti hQ.mem_Ioo hQ.bijOn hε c
  refine ⟨x - Q' c + r * Q' c, by dsimp [x]; nlinarith [hQ'.pos c], ?_⟩
  intro y hy hby
  by_contra! hbad
  obtain ⟨s, hs, hst⟩ := exists_between (max_lt (max_lt ht.1 (sub_lt_self t hδ)) hbad)
  obtain ⟨hs0, hsδ⟩ := max_lt_iff.mp (max_lt_iff.mp hs).1
  obtain ⟨w, hw, hws⟩ := hQ.bijOn.surjOn (Set.mem_Ioo.mpr ⟨hs0, hst.trans ht.2⟩)
  have agree := hleft w hw (show t - δ < zeckendorfRealEval Q w by rwa [hws])
    (show zeckendorfRealEval Q w < t by rwa [hws])
  have HB := tail_bound hp hQ hQ' hw (c + 1)
  rw [prefix_lower Q' hc hz agree, prefix_lower Q hc hz agree, hws] at HB
  have hpow : r ^ (c + 1 + 1) * Q c = r * Q' c := by
    rw [hp.weight_eq_ratio_pow_mul hQ hQ' c, pow_succ']; ring
  have hcmp : zeckendorfRealEval Q' w ≤ y := by
    have hstrict := mul_lt_mul_of_pos_left (show s - (t - Q c) < Q c by linarith)
      (pow_pos hr (c + 1 + 1))
    change zeckendorfRealEval Q' w - (x - Q' c) ≤ r ^ (c + 1 + 1) * (s - (t - Q c)) at HB
    linarith
  have hle := eval_le_zeckendorfDeltaStar_mul_rpow hp hQ hQ' hw hy hcmp
  rw [hws] at hle
  exact (max_lt_iff.mp hs).2.not_ge hle

-- To the right the numerator grows at least as fast as the line of slope `t / x`.
private theorem right_bound (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hε : ε ∈ lStarCollection L) {m : ℕ} (hz : ∀ i ≥ m, ε i = 0) :
    let x := zeckendorfRealEval Q' ε
    let t := zeckendorfRealEval Q ε
    ∃ b > x, ∀ y ∈ Set.Ioo (0 : ℝ) 1, x < y → y < b →
      t + (t / x) * (y - x) ≤ zeckendorfDeltaStar L L' Q Q' y * y ^ Real.logb (Q' 0) (Q 0) := by
  let x := zeckendorfRealEval Q' ε
  let t := zeckendorfRealEval Q ε
  let r := Q' 0 / Q 0
  let K := t / x
  have hx : 0 < x := (zeckendorfDeltaStar_mul_rpow_of_finite hp hQ hQ' hε hz).1.1
  have ht : t ∈ Set.Ioo 0 1 := hQ.bijOn.mapsTo hε
  have hK : 0 < K := div_pos ht.1 hx
  have hr : 0 < r := div_pos (hQ'.pos 0) (hQ.pos 0)
  have hr' : r < 1 := (div_lt_one (hQ.pos 0)).mpr (hp.first_weight_lt hQ hQ')
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hK) hr'
  let n := max k m
  have hn : m ≤ n := le_max_right _ _
  have hsmall : r ^ (n + 1) * K ≤ 1 := (le_div_iff₀ hK).mp <|
    (pow_le_pow_of_le_one hr.le hr'.le ((le_max_left k m).trans (Nat.le_succ n))).trans hk.le
  obtain ⟨δ, hδ, hright, -⟩ := exists_prefix_eq_of_lStar_near L hp.two_le_length hp.head_ne_zero
    hQ.strictAnti hQ.mem_Ioo hQ.bijOn hε n
  have hd := lt_min hδ (sub_pos.mpr ht.2)
  refine ⟨x + min δ (1 - t) / K, lt_add_of_pos_right _ (div_pos hd hK), ?_⟩
  intro y hy hxy hyb
  let s := t + K * (y - x)
  have hinc : 0 < K * (y - x) := mul_pos hK (sub_pos.mpr hxy)
  have hinc' : K * (y - x) < min δ (1 - t) := by
    rw [mul_comm, ← lt_div_iff₀ hK]
    linarith
  obtain ⟨hsδ, hs1⟩ := lt_min_iff.mp hinc'
  have hs : s ∈ Set.Ioo 0 1 := ⟨ht.1.trans (lt_add_of_pos_right _ hinc), by dsimp [s]; linarith⟩
  obtain ⟨w, hw, hws⟩ := hQ.bijOn.surjOn hs
  have hagree := hright w hw
    (show t < zeckendorfRealEval Q w by rw [hws]; exact lt_add_of_pos_right _ hinc)
    (show zeckendorfRealEval Q w < t + δ by rw [hws]; exact add_lt_add_right hsδ _)
  have hprefix (R : ℕ → ℝ) : digitSum R w n = zeckendorfRealEval R ε := by
    rw [eval_of_finite R (n := n) (fun i hi => hz i (hn.trans hi))]
    exact sum_congr rfl fun i hi => by rw [hagree i (mem_range.mp hi).le]
  have HB := tail_bound hp hQ hQ' hw n
  rw [hprefix, hprefix, hws] at HB
  change zeckendorfRealEval Q' w - x ≤ r ^ (n + 1) * (s - t) at HB
  rw [show s - t = K * (y - x) by dsimp [s]; ring, ← mul_assoc] at HB
  have hc := mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr hxy.le)
  have cmp := eval_le_zeckendorfDeltaStar_mul_rpow hp hQ hQ' hw hy (by linarith)
  rw [hws] at cmp
  exact cmp

private theorem last_digit (hne : ε ≠ 0) {m : ℕ} (hz : ∀ i > m, ε i = 0) :
    ∃ c, ε c ≠ 0 ∧ ∀ i > c, ε i = 0 := by
  have hb : BddAbove {i | ε i ≠ 0} := ⟨m, fun i hi => le_of_not_gt fun h => hi (hz i h)⟩
  obtain ⟨c, hc, hmax⟩ := hb.exists_isGreatest_of_nonempty (Function.ne_iff.mp hne)
  exact ⟨c, hc, fun i hi => Classical.byContradiction fun h => hi.not_ge (hmax h)⟩

/-- **Local minima of $\delta^\ast$ at finitely supported points.** Let $L$ and $\tilde L$ form a
periodic Zeckendorf pair, let $Q$ and $\tilde Q$ be fundamental sequences of the $L^*$-collection
$E^*$ and the $\tilde L^*$-collection $\tilde E^*$, and let $\delta^*$ be the function determined
by $L$, $\tilde L$, $Q$ and $\tilde Q$. If $\varepsilon \in E^*$ has finite support, then
$\delta^*$ has a local minimum at $\sum_k \varepsilon_k \tilde Q_k$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Proposition 6 (`integers-2025-A25-prop-6`). -/
public theorem isLocalMin_zeckendorfDeltaStar_of_finite {L L' : List ℕ}
    (hp : IsPeriodicZeckendorfPair L L') {Q Q' : ℕ → ℝ} (hQ : IsLStarFundamentalSequence L Q)
    (hQ' : IsLStarFundamentalSequence L' Q') {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L)
    (hfin : ∃ M, ∀ i, M < i → ε i = 0) :
    IsLocalMin (zeckendorfDeltaStar L L' Q Q') (zeckendorfRealEval Q' ε) := by
  let x := zeckendorfRealEval Q' ε
  let t := zeckendorfRealEval Q ε
  let g := Real.logb (Q' 0) (Q 0)
  let D := zeckendorfDeltaStar L L' Q Q'
  obtain ⟨m, hm⟩ := hfin
  obtain ⟨c, hc, hz⟩ := last_digit hε.1 hm
  obtain ⟨hx, hDx⟩ := zeckendorfDeltaStar_mul_rpow_of_finite hp hQ hQ' hε (n := m + 1) hm
  change x ∈ Set.Ioo (0 : ℝ) 1 at hx
  change D x * x ^ g = t at hDx
  obtain ⟨a, ha, hleft⟩ := left_bound hp hQ hQ' hε hc hz
  obtain ⟨b, hb, hright⟩ := right_bound hp hQ hQ' hε (m := m + 1) hm
  have hg : 0 < g := Real.logb_pos_of_base_lt_one (hQ'.pos 0) (hQ'.mem_Ioo 0).2
    (hQ.pos 0) (hQ.mem_Ioo 0).2
  have hg' : g ≤ 1 := by
    rw [show g = Real.log (Q 0) / Real.log (Q' 0) from rfl,
      div_le_iff_of_neg (Real.log_neg (hQ'.pos 0) (hQ'.mem_Ioo 0).2), one_mul]
    exact Real.log_le_log (hQ'.pos 0) (hp.first_weight_lt hQ hQ').le
  have hD : 0 ≤ D x := by
    have ht : 0 < t := (hQ.bijOn.mapsTo hε).1
    exact nonneg_of_mul_nonneg_left (hDx.ge.trans' ht.le) (Real.rpow_pos_of_pos hx.1 g)
  change ∀ᶠ y in 𝓝 x, D x ≤ D y
  filter_upwards [Ioo_mem_nhds ha hb, Ioo_mem_nhds hx.1 hx.2] with y hy hy01
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hy01.1 g)
  rcases lt_trichotomy y x with h | rfl | h
  · calc D x * y ^ g ≤ D x * x ^ g :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy01.1.le h.le hg.le) hD
        _ = t := hDx
        _ ≤ D y * y ^ g := hleft y hy01 hy.1
  · exact le_rfl
  · have he : y ^ g = x ^ g * (y / x) ^ g := by
      rw [← Real.mul_rpow hx.1.le (div_nonneg hy01.1.le hx.1.le),
        mul_comm x (y / x), div_mul_cancel₀ _ hx.1.ne']
    have hratio : (y / x) ^ g ≤ y / x := by
      simpa using Real.rpow_le_rpow_of_exponent_le ((one_le_div hx.1).mpr h.le) hg'
    calc D x * y ^ g = t * (y / x) ^ g := by rw [he, ← mul_assoc, hDx]
         _ ≤ t * (y / x) := mul_le_mul_of_nonneg_left hratio (hQ.bijOn.mapsTo hε).1.le
         _ = t + (t / x) * (y - x) := by field_simp [hx.1.ne']; ring
         _ ≤ D y * y ^ g := hright y hy01 h hy.2

end MetaMathlibExt
