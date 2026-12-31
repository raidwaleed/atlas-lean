/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Three statistics of a phase function with a large sum

`phase_statistics_large`: for every `κ` there are `ω ≥ 2`, `H > 0`, `K` and `0 < δ ≤ 1` such that,
for all large `X`, all `N ≥ X ^ K` and all phase functions `g`, the window sums of `|psum g n| ^ 2`
at the scales `X` and `Y = ⌊X ^ (δ / 2)⌋`, divided by `log ω`, and `zetaStat H X N g`, divided by
`log X`, add up to at least `κ`.

The three statistics are nonnegative. If `g` is far from twists at `X` or at `Y`, the window sum at
that scale is large (`nonpretentious_window_large`). Otherwise `g` is close at each of the two
scales to a twist, of height at most `A X` and `A Y`. Closeness at `X` passes down to `Y`, so the
two heights differ by less than `1` (`close_twists_same_height_pow`); the height at `X` is therefore
at most `X ^ δ`, and the zeta-weighted statistic is large (`pretentious_zeta_large`).
-/

module

public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.BlockMoments
public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.PretentiousCase
public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal

open Finset Filter

-- Window sums of nonnegative summands are nonnegative.
private lemma logWindow_nonneg {ω x : ℕ} {F : ℕ → ℝ} (h : ∀ n, 0 ≤ F n) : 0 ≤ logWindow ω x F :=
  sum_nonneg fun n _ => div_nonneg (h n) (Nat.cast_nonneg n)

-- The zeta-weighted statistic is nonnegative.
private lemma zetaStat_nonneg (H X N : ℕ) (g : ℕ → ℂ) : 0 ≤ zetaStat H X N g :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)

-- A floor of a number at least `1` is at least half of it.
private lemma half_le_floor {z : ℝ} (hz : 1 ≤ z) : z / 2 ≤ (⌊z⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊z⌋₊ := by exact_mod_cast Nat.one_le_floor_iff z |>.mpr hz
  have h2 := Nat.lt_floor_add_one z
  linarith

/- At every large scale, the three normalised statistics of a phase function add up to at least
`κ`. -/
theorem phase_statistics_large (κ : ℝ) :
    ∃ (ω H K : ℕ) (δ : ℝ), 2 ≤ ω ∧ 0 < H ∧ 0 < δ ∧ δ ≤ 1 ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ N ≥ X ^ K,
      ∀ g : ArithmeticFunction ℂ, IsPhase g →
        κ ≤ logWindow ω X (fun n => ‖psum g n‖ ^ 2) / Real.log ω +
          logWindow ω ⌊(X : ℝ) ^ (δ / 2)⌋₊ (fun n => ‖psum g n‖ ^ 2) / Real.log ω +
          zetaStat H X N g / Real.log X := by
  obtain ⟨Q, B, A, ω₀, hnp⟩ := nonpretentious_window_large κ
  obtain ⟨H, K, δ₀, hH, hδ₀, X₂, hp⟩ := pretentious_zeta_large κ Q B
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set e := δ / 2 with hedef
  have he : 0 < e := by positivity
  set K' := ⌈1 / e⌉₊ + 1 with hK'
  have hK'pos : 0 < K' := by omega
  have heK : 1 ≤ e * K' := by
    have h1 := Nat.le_ceil (1 / e)
    have h2 : ((⌈1 / e⌉₊ : ℕ) : ℝ) ≤ K' := by rw [hK']; push_cast; linarith
    rw [div_le_iff₀ he] at h1
    nlinarith
  obtain ⟨Xs, hsep⟩ := close_twists_same_height_pow Q B (2 * (|A| + 1) * 2 ^ K') K' hK'pos
  set ω := max ω₀ 2 with hωdef
  obtain ⟨X₁, hX₁⟩ := hnp ω (le_max_left _ _)
  refine ⟨ω, H, K, δ, le_max_right _ _, hH, hδ, hδ1, ?_⟩
  -- the scale conditions, eventually in `X`
  have hrpow : Tendsto (fun X : ℕ => (X : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hY : Tendsto (fun X : ℕ => ⌊(X : ℝ) ^ e⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hrpow
  have hev : ∀ᶠ X : ℕ in atTop, X₂ ≤ X ∧ X₁ ≤ X ∧ 2 ≤ X ∧ X₁ ≤ ⌊(X : ℝ) ^ e⌋₊ ∧
      Xs ≤ ⌊(X : ℝ) ^ e⌋₊ ∧ 1 ≤ (X : ℝ) ^ e ∧
      (|A| + 1) * (X : ℝ) ^ e + 1 ≤ ((X : ℝ) ^ e) ^ 2 := by
    filter_upwards [eventually_ge_atTop X₂, eventually_ge_atTop X₁, eventually_ge_atTop 2,
      hY.eventually (eventually_ge_atTop X₁), hY.eventually (eventually_ge_atTop Xs),
      hrpow.eventually (eventually_ge_atTop 1),
      hrpow.eventually (eventually_ge_atTop (|A| + 2))] with X h1 h2 h3 h4 h5 h6 h7
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    nlinarith [abs_nonneg A]
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨X₀, fun X hX N hN g hg => ?_⟩
  obtain ⟨hX2, hX1, hX2', hY1, hYs, hXe1, hXe⟩ := hX₀ X hX
  set Y := ⌊(X : ℝ) ^ e⌋₊ with hYdef
  have hlogω : 0 < Real.log ω := Real.log_pos (by exact_mod_cast (by omega : 1 < ω))
  have hlogX : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hS1 := div_nonneg (logWindow_nonneg (ω := ω) (x := X) fun n => sq_nonneg ‖psum g n‖)
    hlogω.le
  have hS2 := div_nonneg (logWindow_nonneg (ω := ω) (x := Y) fun n => sq_nonneg ‖psum g n‖)
    hlogω.le
  have hS3 := div_nonneg (zetaStat_nonneg H X N g) hlogX.le
  by_cases hfX : FarFromTwists g Q B A X
  · have h := hX₁ X hX1 g hg hfX
    have : κ ≤ logWindow ω X (fun n => ‖psum g n‖ ^ 2) / Real.log ω := by
      rw [le_div_iff₀ hlogω]; linarith
    linarith
  by_cases hfY : FarFromTwists g Q B A Y
  · have h := hX₁ Y hY1 g hg hfY
    have : κ ≤ logWindow ω Y (fun n => ‖psum g n‖ ^ 2) / Real.log ω := by
      rw [le_div_iff₀ hlogω]; linarith
    linarith
  obtain ⟨t, ht, hcX⟩ := not_farFromTwists.mp hfX
  obtain ⟨u, hu, hcY⟩ := not_farFromTwists.mp hfY
  have hX1r : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hYle : (Y : ℝ) ≤ (X : ℝ) ^ e := Nat.floor_le (by positivity)
  have hXeX : (X : ℝ) ^ e ≤ X := by
    calc (X : ℝ) ^ e ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1r (by linarith)
      _ = X := Real.rpow_one _
  have hYX : Y ≤ X := by exact_mod_cast hYle.trans hXeX
  have hYhalf : (X : ℝ) ^ e / 2 ≤ Y := half_le_floor hXe1
  -- `X ≤ 2 ^ K' Y ^ K'`
  have hXY : (X : ℝ) ≤ 2 ^ K' * (Y : ℝ) ^ K' := by
    have h1 : ((X : ℝ) ^ e / 2) ^ K' ≤ (Y : ℝ) ^ K' :=
      pow_le_pow_left₀ (by positivity) hYhalf K'
    have h2 : ((X : ℝ) ^ e) ^ K' = (X : ℝ) ^ (e * K') := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h3 : (X : ℝ) ≤ (X : ℝ) ^ (e * K') := by
      calc (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1r heK
    rw [div_pow, h2, div_le_iff₀ (by positivity)] at h1
    linarith
  have hdiff : |t - u| ≤ 2 * (|A| + 1) * 2 ^ K' * (Y : ℝ) ^ K' := by
    have h1 : |t - u| ≤ |t| + |u| := abs_sub _ _
    have hYr : (Y : ℝ) ≤ X := by exact_mod_cast hYX
    have ht' : |t| ≤ |A| * X := ht.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith))
    have hu' : |u| ≤ |A| * X := hu.trans (mul_le_mul_of_nonneg_right (le_abs_self A)
      (by linarith)) |>.trans (mul_le_mul_of_nonneg_left hYr (abs_nonneg A))
    nlinarith [abs_nonneg A]
  have hlt := hsep Y hYs g hg.norm_le t u (hcX.mono_scale hYX) hcY hdiff
  have htX : |t| ≤ (X : ℝ) ^ δ₀ := by
    have h1 : |t| ≤ |u| + 1 := by
      have := abs_sub_abs_le_abs_sub t u
      linarith
    have hu' : |u| ≤ |A| * (X : ℝ) ^ e :=
      hu.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg _)) |>.trans
        (mul_le_mul_of_nonneg_left hYle (abs_nonneg A))
    have h2 : ((X : ℝ) ^ e) ^ 2 = (X : ℝ) ^ δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hedef]
      norm_num
    have h3 : (X : ℝ) ^ δ ≤ (X : ℝ) ^ δ₀ := Real.rpow_le_rpow_of_exponent_le hX1r (min_le_left _ _)
    nlinarith [abs_nonneg A]
  have h := hp X hX2 N hN g hg t htX hcX
  have : κ ≤ zetaStat H X N g / Real.log X := by
    rw [le_div_iff₀ hlogX]; linarith
  linarith

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal
