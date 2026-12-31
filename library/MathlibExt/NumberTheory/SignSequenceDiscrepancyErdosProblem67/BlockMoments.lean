/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Phase functions far from twists have large partial sums

`nonpretentious_window_large`: for every `κ` there are `Q`, `B`, `A` and `ω₀` such that, for every
`ω ≥ ω₀` and all `x` large depending on `ω`, every phase function `g` with `FarFromTwists g Q B A x`
satisfies `∑_{x / ω < n ≤ x} |psum g n| ^ 2 / n ≥ κ log ω`. The argument is that of Section 3 of
Tao, The Erdős discrepancy problem.

The block sum `β n = ∑_{1 ≤ h ≤ H} g(n + h)` equals `psum g (n + H) - psum g n`, so its square is at
most `2 |psum g (n + H)| ^ 2 + 2 |psum g n| ^ 2`. Expanding the square instead gives the diagonal
`H` (since `|g| = 1`) plus correlations at distinct shifts in `[1, H]`, which are small on
logarithmic average (`log_correlations_small`). So the window sum is at least `H log ω / 12`, and
`H` is free.
-/

module

public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.LogCorrelations
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal

open Finset

-- The harmonic sum over a logarithmic window is at least `log ω - 1`.
private lemma logWindow_one_ge {ω x : ℕ} (hω : 1 ≤ ω) (hx : ω ≤ x) :
    Real.log ω - 1 ≤ logWindow ω x (fun _ => 1) := by
  unfold logWindow
  beta_reduce
  have ha1 : 1 ≤ x / ω := (Nat.one_le_div_iff (by omega)).mpr hx
  have hax : x / ω ≤ x := Nat.div_le_self x ω
  have hH (m : ℕ) : (∑ n ∈ Ioc 0 m, (1 : ℝ) / n) = (harmonic m : ℝ) := by
    rw [harmonic_eq_sum_Icc, ← Icc_add_one_left_eq_Ioc, zero_add]
    push_cast
    exact sum_congr rfl fun n _ => one_div _
  have hsplit := sum_Ioc_consecutive (fun n : ℕ => (1 : ℝ) / n) (Nat.zero_le (x / ω)) hax
  rw [hH, hH] at hsplit
  have hup := harmonic_le_one_add_log (x / ω)
  have hlow := log_add_one_le_harmonic x
  have hmul : x / ω * ω ≤ x + 1 := (Nat.div_mul_le_self x ω).trans (Nat.le_succ x)
  have hle : Real.log ((x / ω : ℕ) : ℝ) + Real.log ω ≤ Real.log ((x + 1 : ℕ) : ℝ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hmul)
  linarith

-- The square of a sum of unimodular numbers: the diagonal plus the off-diagonal products.
private lemma sq_norm_sum_unit (z : ℕ → ℂ) (H : ℕ) (hz : ∀ h ∈ range H, ‖z h‖ = 1) :
    ‖∑ h ∈ range H, z h‖ ^ 2 =
      H + (∑ h ∈ range H, ∑ h' ∈ (range H).erase h, z h * starRingEnd ℂ (z h')).re := by
  have hc : ((‖∑ h ∈ range H, z h‖ ^ 2 : ℝ) : ℂ) =
      (∑ h ∈ range H, z h) * starRingEnd ℂ (∑ h ∈ range H, z h) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have he : (∑ h ∈ range H, z h) * starRingEnd ℂ (∑ h ∈ range H, z h) =
      H + ∑ h ∈ range H, ∑ h' ∈ (range H).erase h, z h * starRingEnd ℂ (z h') := by
    rw [map_sum, sum_mul_sum]
    have hd (h : ℕ) (hh : h ∈ range H) : (∑ h' ∈ range H, z h * starRingEnd ℂ (z h')) =
        1 + ∑ h' ∈ (range H).erase h, z h * starRingEnd ℂ (z h') := by
      rw [← add_sum_erase _ _ hh, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz h hh]
      simp
    rw [sum_congr rfl hd, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [← Complex.ofReal_re (‖∑ h ∈ range H, z h‖ ^ 2), hc, he, Complex.add_re,
    Complex.natCast_re]

/- Far from twists at scale `x`, the logarithmic window sum of `|psum g n| ^ 2` is at least
`κ log ω`. -/
theorem nonpretentious_window_large (κ : ℝ) :
    ∃ (Q : ℕ) (B A : ℝ) (ω₀ : ℕ), ∀ ω ≥ ω₀, ∃ X₀ : ℕ, ∀ x ≥ X₀,
      ∀ g : ArithmeticFunction ℂ, IsPhase g → FarFromTwists g Q B A x →
        κ * Real.log ω ≤ logWindow ω x (fun n => ‖psum g n‖ ^ 2) := by
  classical
  obtain ⟨H, hH1, hHκ⟩ : ∃ H : ℕ, 1 ≤ H ∧ 12 * κ ≤ H :=
    ⟨⌈12 * κ⌉₊ + 1, by omega, by have := Nat.le_ceil (12 * κ); push_cast; linarith⟩
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  set ε : ℝ := 1 / (4 * H) with hεdef
  have hε : 0 < ε := by positivity
  let S : Finset (ℕ × ℕ) := (range (H + 1) ×ˢ range (H + 1)).filter fun p => p.1 ≠ p.2
  have hS : ∀ p ∈ S, p.1 ≠ p.2 := fun p hp => (mem_filter.mp hp).2
  obtain ⟨Q, B, A, ω₁, hcorr⟩ := log_correlations_small hε S hS
  refine ⟨Q, B, A, max ω₁ 6561, fun ω hω => ?_⟩
  obtain ⟨X₁, hX₁⟩ := hcorr ω (le_of_max_le_left hω)
  have hω6561 : 6561 ≤ ω := le_of_max_le_right hω
  -- `log ω ≥ 8`
  have hlog8 : 8 ≤ Real.log ω := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 := Real.exp_one_lt_three
    have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : Real.exp 1 ^ 8 ≤ 3 ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le h3.le 8
    have hω' : (6561 : ℝ) ≤ ω := by exact_mod_cast hω6561
    rw [h8]
    linarith [show (3 : ℝ) ^ 8 = 6561 by norm_num]
  refine ⟨max X₁ (2 * ω * H ^ 3 + 2 * H + ω), fun x hx g hg hfar => ?_⟩
  have hxX : 2 * ω * H ^ 3 + 2 * H + ω ≤ x := le_of_max_le_right hx
  have hcor := hX₁ x (le_of_max_le_left hx) g hg hfar
  set a := x / ω with ha
  have hω1 : 1 ≤ ω := by omega
  have haH : H ^ 3 ≤ a := by
    rw [ha, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have hH3 : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
  have haω : a * ω ≤ x := Nat.div_mul_le_self x ω
  have hax : a + H ≤ x := by nlinarith
  have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  -- the block sums and their squares
  let z (n h : ℕ) : ℂ := g (n + (h + 1))
  have hzn (n h : ℕ) : ‖z n h‖ = 1 := hg.2 _ (by omega)
  let β (n : ℕ) : ℂ := ∑ h ∈ range H, z n h
  set L := logWindow ω x (fun n => ‖psum g n‖ ^ 2) with hL
  -- lower bound on the full window from the correlations
  have hfull : (H : ℝ) * (Real.log ω - 1) - H ^ 2 * (ε * Real.log ω) ≤
      ∑ n ∈ Ioc a x, ‖β n‖ ^ 2 / n := by
    have hexp (n : ℕ) : ‖β n‖ ^ 2 / n = H / n +
        (∑ h ∈ range H, ∑ h' ∈ (range H).erase h, z n h * starRingEnd ℂ (z n h') / (n : ℂ)).re := by
      rw [sq_norm_sum_unit (z n) H fun h _ => hzn n h, add_div, ← Complex.div_natCast_re]
      congr 2
      rw [sum_div]
      exact sum_congr rfl fun h _ => by rw [sum_div]
    simp only [hexp, sum_add_distrib, ← Complex.re_sum]
    have hharm := logWindow_one_ge hω1 (by omega : ω ≤ x)
    have h1 : (H : ℝ) * (Real.log ω - 1) ≤ ∑ n ∈ Ioc a x, (H : ℝ) / n := by
      have he : (∑ n ∈ Ioc a x, (H : ℝ) / n) = H * logWindow ω x (fun _ => 1) := by
        rw [logWindow, mul_sum]
        exact sum_congr rfl fun n _ => by ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hharm hHpos.le
    have h2 : -(H ^ 2 * (ε * Real.log ω)) ≤ (∑ n ∈ Ioc a x, ∑ h ∈ range H,
        ∑ h' ∈ (range H).erase h, z n h * starRingEnd ℂ (z n h') / (n : ℂ)).re := by
      rw [sum_comm]
      refine le_trans ?_ (abs_le.mp (Complex.abs_re_le_norm _)).1
      rw [neg_le_neg_iff]
      refine (norm_sum_le _ _).trans ?_
      calc (∑ h ∈ range H, ‖∑ n ∈ Ioc a x, ∑ h' ∈ (range H).erase h,
            z n h * starRingEnd ℂ (z n h') / (n : ℂ)‖)
          ≤ ∑ h ∈ range H, ∑ _h' ∈ (range H).erase h, ε * Real.log ω := by
            refine sum_le_sum fun h hh => ?_
            rw [sum_comm]
            refine (norm_sum_le _ _).trans (sum_le_sum fun h' hh' => ?_)
            have hmem : (h + 1, h' + 1) ∈ S := by
              refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
              · simpa using mem_range.mp hh
              · simpa using mem_range.mp (mem_of_mem_erase hh')
              · simpa using (ne_of_mem_erase hh').symm
            exact hcor _ hmem
        _ ≤ ∑ _h ∈ range H, ∑ _h' ∈ range H, ε * Real.log ω := by
            refine sum_le_sum fun h _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
              fun _ _ _ => by positivity
        _ = H ^ 2 * (ε * Real.log ω) := by simp [sq, mul_assoc]
    linarith
  -- dropping the last `H` points of the window costs at most `H ^ 3 / a ≤ 1`
  have htail : (∑ n ∈ Ioc a x, ‖β n‖ ^ 2 / n) ≤
      (∑ n ∈ Ioc a (x - H), ‖β n‖ ^ 2 / n) + 1 := by
    have hsplit := sum_Ioc_consecutive (fun n : ℕ => ‖β n‖ ^ 2 / (n : ℝ))
      (show a ≤ x - H by omega) (Nat.sub_le x H)
    rw [← hsplit, add_le_add_iff_left]
    have hterm (n : ℕ) (hn : n ∈ Ioc (x - H) x) : ‖β n‖ ^ 2 / n ≤ H ^ 2 / a := by
      have hβ : ‖β n‖ ≤ H := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp [hzn]
      have hn' : (a : ℝ) ≤ n := by exact_mod_cast (show a ≤ n by have := (mem_Ioc.mp hn).1; omega)
      calc ‖β n‖ ^ 2 / n ≤ H ^ 2 / n :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hβ 2) (by positivity)
        _ ≤ H ^ 2 / a := div_le_div_of_nonneg_left (by positivity) hapos hn'
    calc (∑ n ∈ Ioc (x - H) x, ‖β n‖ ^ 2 / n) ≤ ∑ _n ∈ Ioc (x - H) x, (H : ℝ) ^ 2 / a :=
          sum_le_sum hterm
      _ = H * (H ^ 2 / a) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_sub_self (by omega)]
      _ ≤ 1 := by
          rw [← mul_div_assoc, div_le_one hapos]
          have : ((H ^ 3 : ℕ) : ℝ) ≤ a := by exact_mod_cast haH
          push_cast at this
          nlinarith
  -- the block sums are controlled by the partial sums in the window
  have hupper : (∑ n ∈ Ioc a (x - H), ‖β n‖ ^ 2 / n) ≤ 6 * L := by
    have hpt (n : ℕ) (hn : n ∈ Ioc a (x - H)) : ‖β n‖ ^ 2 / n ≤
        4 * (‖psum g (n + H)‖ ^ 2 / ((n + H : ℕ) : ℝ)) + 2 * (‖psum g n‖ ^ 2 / n) := by
      have hn1 : H ≤ n := by have := (mem_Ioc.mp hn).1; omega
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hβ : β n = psum g (n + H) - psum g n := (psum_add_sub g n H).symm
      have hsq : ‖β n‖ ^ 2 ≤ 2 * ‖psum g (n + H)‖ ^ 2 + 2 * ‖psum g n‖ ^ 2 := by
        rw [hβ]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (psum g (n + H)) (psum g n)) 2
        nlinarith [sq_nonneg (‖psum g (n + H)‖ - ‖psum g n‖)]
      have hw : 1 / (n : ℝ) ≤ 2 / ((n + H : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hnpos (by positivity)]
        push_cast
        have : (H : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      calc ‖β n‖ ^ 2 / n ≤ (2 * ‖psum g (n + H)‖ ^ 2 + 2 * ‖psum g n‖ ^ 2) / n :=
            div_le_div_of_nonneg_right hsq hnpos.le
        _ = 2 * ‖psum g (n + H)‖ ^ 2 * (1 / n) + 2 * (‖psum g n‖ ^ 2 / n) := by ring
        _ ≤ 2 * ‖psum g (n + H)‖ ^ 2 * (2 / ((n + H : ℕ) : ℝ)) + 2 * (‖psum g n‖ ^ 2 / n) := by
            gcongr
        _ = _ := by ring
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hshift : (∑ n ∈ Ioc a (x - H), ‖psum g (n + H)‖ ^ 2 / ((n + H : ℕ) : ℝ)) ≤ L := by
      have he : (∑ n ∈ Ioc a (x - H), ‖psum g (n + H)‖ ^ 2 / ((n + H : ℕ) : ℝ)) =
          ∑ m ∈ (Ioc a (x - H)).map (addRightEmbedding H), ‖psum g m‖ ^ 2 / (m : ℝ) := by
        rw [sum_map]
        rfl
      rw [he, hL, logWindow]
      refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => by positivity
      obtain ⟨n, hn, rfl⟩ := mem_map.mp hm
      have := mem_Ioc.mp hn
      exact mem_Ioc.mpr ⟨by simp; omega, by simp; omega⟩
    have hsub : (∑ n ∈ Ioc a (x - H), ‖psum g n‖ ^ 2 / (n : ℝ)) ≤ L := by
      rw [hL, logWindow]
      exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.sub_le x H))
        fun _ _ _ => by positivity
    linarith
  -- combine
  have hεH : (H : ℝ) ^ 2 * (ε * Real.log ω) = H * Real.log ω / 4 := by
    rw [hεdef]
    field_simp
  have h8H := mul_le_mul_of_nonneg_left hlog8 hHpos.le
  have hH1' : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hmain : (H : ℝ) * Real.log ω / 12 ≤ L := by linarith
  have hlog0 : 0 ≤ Real.log ω := by linarith
  have hκH : κ * Real.log ω ≤ H * Real.log ω / 12 := by
    nlinarith [mul_le_mul_of_nonneg_right hHκ hlog0]
  linarith

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal
