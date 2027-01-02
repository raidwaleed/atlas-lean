/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.Monomial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The exponent bookkeeping of the differenced logarithmic estimate

Comparisons, by logarithms, of the terms produced by process B and the dual sum estimate with the
terms of `norm_sum_logRatio_le`, for `t ≥ 1`, `M ≥ 1`, `K = th/(2π)`, `t^(3/8) ≤ 4M ≤ 64 t^(7/18)`
and `1 ≤ h ≤ 8 t^(1/12)`, with `K/(8M²) ≤ M' ≤ 8K/M²` for the dual blocks. The size conditions and
some of the comparisons also assume `log t ≥ 10⁴`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

/- The logarithmic form of the hypotheses. -/
public structure LogHyp (t h M : ℝ) : Prop where
  ht : 1 ≤ t
  hh : 1 ≤ h
  hM : 1 ≤ M
  hlh : Real.log h ≤ 3 * Real.log 2 + 1 / 12 * Real.log t
  hlM1 : 3 / 8 * Real.log t ≤ 2 * Real.log 2 + Real.log M
  hlM2 : Real.log M ≤ 4 * Real.log 2 + 7 / 18 * Real.log t

public lemma logHyp_of {t h M : ℝ} (ht : 1 ≤ t) (hh : 1 ≤ h) (hM : 1 ≤ M)
    (hh8 : h ≤ 8 * t ^ (1 / 12 : ℝ)) (h38 : t ^ (3 / 8 : ℝ) ≤ 4 * M)
    (h718 : M ≤ 16 * t ^ (7 / 18 : ℝ)) : LogHyp t h M := by
  have htpos : 0 < t := by linarith
  have hhpos : 0 < h := by linarith
  have hMpos : 0 < M := by linarith
  have l8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have l16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  refine ⟨ht, hh, hM, ?_, ?_, ?_⟩
  · have := Real.log_le_log hhpos hh8
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow htpos, l8] at this; exact this
  · have := Real.log_le_log (by positivity) h38
    rw [Real.log_rpow htpos, Real.log_mul (by norm_num) hMpos.ne', l4] at this; exact this
  · have := Real.log_le_log hMpos h718
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow htpos, l16] at this; exact this

private lemma log_le_of' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Real.log a ≤ Real.log b) :
    a ≤ b := (Real.log_le_log_iff ha hb).mp h

/- Numerical facts. -/
public lemma log_two_facts : 0 < Real.log 2 ∧ Real.log 2 < 1 ∧ 0 < Real.log (2 * Real.pi) ∧
    Real.log (2 * Real.pi) < 3 * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h21 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); linarith
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  refine ⟨h2, h21, Real.log_pos (by linarith), ?_⟩
  have : Real.log (2 * Real.pi) < Real.log 8 := Real.log_lt_log (by positivity) (by linarith)
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at this; push_cast at this; exact this


section

variable {t h M M' : ℝ} (H : LogHyp t h M) (hM' : 0 < M')
  (hM'u : Real.log M' ≤ Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M + 3 * Real.log 2)
  (hM'l : Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M - 3 * Real.log 2 ≤ Real.log M')
  (hT : 10000 ≤ Real.log t)

private lemma pos_facts (H : LogHyp t h M) : 0 < t ∧ 0 < h ∧ 0 < M ∧ 0 < t * h / (2 * Real.pi) := by
  have := H.ht; have := H.hh; have := H.hM
  refine ⟨by linarith, by linarith, by linarith, by positivity⟩

private lemma log_K (H : LogHyp t h M) : Real.log (t * h / (2 * Real.pi)) =
    Real.log t + Real.log h - Real.log (2 * Real.pi) := by
  obtain ⟨ht, hh, -, -⟩ := pos_facts H
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul ht.ne' hh.ne']

private lemma log_W (H : LogHyp t h M) :
    Real.log ((t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ))) =
      -(1 / 2) * (Real.log (t * h / (2 * Real.pi)) - 4 * Real.log 2 - 3 * Real.log M) := by
  obtain ⟨-, -, hM, hK⟩ := pos_facts H
  rw [Real.log_rpow (by positivity), Real.log_div hK.ne' (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  push_cast; ring

private lemma log_mono' {X m p q : ℝ} (hX : 0 < X) (hm : 0 < m) :
    Real.log (mono X m 1 p q) = p * Real.log X + q * Real.log m := by
  unfold mono
  rw [one_mul, Real.log_mul (by positivity) (by positivity), Real.log_rpow hX, Real.log_rpow hm]

private lemma log_X' (H : LogHyp t h M) (hM' : 0 < M') :
    Real.log (Real.sqrt (t * h / (2 * Real.pi) / M')) =
      1 / 2 * (Real.log (t * h / (2 * Real.pi)) - Real.log M') := by
  obtain ⟨-, -, -, hK⟩ := pos_facts H
  rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity), Real.log_div hK.ne' hM'.ne']

private lemma log_T1 (H : LogHyp t h M) :
    Real.log ((t * h / M) ^ (2 / 9 : ℝ) * M ^ (7 / 18 : ℝ)) =
      2 / 9 * (Real.log t + Real.log h - Real.log M) + 7 / 18 * Real.log M := by
  obtain ⟨ht, hh, hM, -⟩ := pos_facts H
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow hM, Real.log_div (by positivity) hM.ne', Real.log_mul ht.ne' hh.ne']

private lemma log_T5 (H : LogHyp t h M) :
    Real.log ((t * h) ^ (1 / 9 : ℝ) * M ^ (11 / 24 : ℝ)) =
      1 / 9 * (Real.log t + Real.log h) + 11 / 24 * Real.log M := by
  obtain ⟨ht, hh, hM, -⟩ := pos_facts H
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow hM, Real.log_mul ht.ne' hh.ne']

private lemma log_T2 (H : LogHyp t h M) :
    Real.log ((t * h / M) ^ (2 / 5 : ℝ)) = 2 / 5 * (Real.log t + Real.log h - Real.log M) := by
  obtain ⟨ht, hh, hM, -⟩ := pos_facts H
  rw [Real.log_rpow (by positivity), Real.log_div (by positivity) hM.ne', Real.log_mul ht.ne'
      hh.ne']

private lemma log_T3 (H : LogHyp t h M) :
    Real.log (M ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ)) =
      3 / 2 * Real.log M - 1 / 2 * (Real.log t + Real.log h) := by
  obtain ⟨ht, hh, hM, -⟩ := pos_facts H
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hM, Real.log_rpow (by positivity),
    Real.log_mul ht.ne' hh.ne']
  ring

private lemma log_c (n : ℕ) : Real.log ((2 : ℝ) ^ n) = n * Real.log 2 := by
  rw [Real.log_pow]


private lemma log_l2 (H : LogHyp t h M) :
    Real.log (t * h / (2 * Real.pi) / (16 * M ^ 3)) =
      Real.log (t * h / (2 * Real.pi)) - 4 * Real.log 2 - 3 * Real.log M := by
  obtain ⟨-, -, hM, hK⟩ := pos_facts H
  rw [Real.log_div hK.ne' (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  push_cast; ring

private lemma log_l3 (H : LogHyp t h M) :
    Real.log (224 * (t * h / (2 * Real.pi)) / M ^ 4) =
      Real.log 224 + Real.log (t * h / (2 * Real.pi)) - 4 * Real.log M := by
  obtain ⟨-, -, hM, hK⟩ := pos_facts H
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hK.ne', Real.log_pow]
  push_cast; ring

/- The main term. -/
public lemma cmp_B1 (H : LogHyp t h M) (hM' : 0 < M')
    (hM'u : Real.log M' ≤ Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M + 3 * Real.log 2) :
    (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) *
        mono (Real.sqrt (t * h / (2 * Real.pi) / M')) M' 1 (1 / 9) (13 / 18) ≤
      2 ^ 30 * ((t * h / M) ^ (2 / 9 : ℝ) * M ^ (7 / 18 : ℝ)) := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  have hX : 0 < Real.sqrt (t * h / (2 * Real.pi) / M') := Real.sqrt_pos.mpr (by positivity)
  refine log_le_of' (mul_pos (by positivity) (mono_pos hX hM' one_pos)) (by positivity) ?_
  rw [Real.log_mul (by positivity) (mono_pos hX hM' one_pos).ne', log_W H, log_mono' hX hM',
    log_X' H hM', Real.log_mul (by positivity) (by positivity), log_T1 H, log_c, log_K H]
  rw [log_K H] at hM'u
  push_cast
  linarith

public lemma cmp_B2 (H : LogHyp t h M) (hM' : 0 < M')
    (hM'u : Real.log M' ≤ Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M + 3 * Real.log 2) :
    (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) *
        mono (Real.sqrt (t * h / (2 * Real.pi) / M')) M' 1 (13 / 72) (11 / 18) ≤
      2 ^ 30 * ((t * h) ^ (1 / 9 : ℝ) * M ^ (11 / 24 : ℝ)) := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  have hX : 0 < Real.sqrt (t * h / (2 * Real.pi) / M') := Real.sqrt_pos.mpr (by positivity)
  refine log_le_of' (mul_pos (by positivity) (mono_pos hX hM' one_pos)) (by positivity) ?_
  rw [Real.log_mul (by positivity) (mono_pos hX hM' one_pos).ne', log_W H, log_mono' hX hM',
    log_X' H hM', Real.log_mul (by positivity) (by positivity), log_T5 H, log_c, log_K H]
  rw [log_K H] at hM'u
  push_cast
  linarith

end


section

variable {t h M M' : ℝ}

public lemma cmp_B3 (H : LogHyp t h M) (hM' : 0 < M')
    (hM'u : Real.log M' ≤ Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M + 3 * Real.log 2)
    (hT : 10000 ≤ Real.log t) :
    (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) *
        mono (Real.sqrt (t * h / (2 * Real.pi) / M')) M' 1 (7 / 36) (17 / 36) ≤
      2 ^ 30 * ((t * h / M) ^ (2 / 9 : ℝ) * M ^ (7 / 18 : ℝ)) := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  have hX : 0 < Real.sqrt (t * h / (2 * Real.pi) / M') := Real.sqrt_pos.mpr (by positivity)
  have hlh0 : 0 ≤ Real.log h := Real.log_nonneg H.hh
  refine log_le_of' (mul_pos (by positivity) (mono_pos hX hM' one_pos)) (by positivity) ?_
  rw [Real.log_mul (by positivity) (mono_pos hX hM' one_pos).ne', log_W H, log_mono' hX hM',
    log_X' H hM', Real.log_mul (by positivity) (by positivity), log_T1 H, log_c, log_K H]
  rw [log_K H] at hM'u
  have := H.hlM2
  push_cast
  linarith

public lemma cmp_B4 (H : LogHyp t h M) (hM' : 0 < M')
    (hM'u : Real.log M' ≤ Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M + 3 * Real.log 2)
    (hT : 10000 ≤ Real.log t) :
    (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) *
        mono (Real.sqrt (t * h / (2 * Real.pi) / M')) M' 1 (-(1 / 4)) 1 ≤
      2 ^ 30 * (t * h / M) ^ (2 / 5 : ℝ) := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  have hX : 0 < Real.sqrt (t * h / (2 * Real.pi) / M') := Real.sqrt_pos.mpr (by positivity)
  have hlh0 : 0 ≤ Real.log h := Real.log_nonneg H.hh
  refine log_le_of' (mul_pos (by positivity) (mono_pos hX hM' one_pos)) (by positivity) ?_
  rw [Real.log_mul (by positivity) (mono_pos hX hM' one_pos).ne', log_W H, log_mono' hX hM',
    log_X' H hM', Real.log_mul (by positivity) (by positivity), log_T2 H, log_c, log_K H]
  rw [log_K H] at hM'u
  have := H.hlM1
  have := H.hlh
  push_cast
  linarith

public lemma cmp_B5 (H : LogHyp t h M) (hM' : 0 < M')
    (hM'u : Real.log M' ≤ Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M + 3 * Real.log 2)
    (hT : 10000 ≤ Real.log t) :
    (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) * Real.sqrt M' ≤
      2 ^ 30 * ((t * h / M) ^ (2 / 9 : ℝ) * M ^ (7 / 18 : ℝ)) := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  have hlh0 : 0 ≤ Real.log h := Real.log_nonneg H.hh
  refine log_le_of' (mul_pos (by positivity) (Real.sqrt_pos.mpr hM')) (by positivity) ?_
  rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hM').ne', log_W H, Real.sqrt_eq_rpow,
    Real.log_rpow hM', Real.log_mul (by positivity) (by positivity), log_T1 H, log_c, log_K H]
  rw [log_K H] at hM'u
  have := H.hlM2
  push_cast
  linarith

public lemma cmp_B6 (H : LogHyp t h M) (hM' : 0 < M')
    (hM'u : Real.log M' ≤ Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M + 3 * Real.log 2) :
    (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) *
        mono (Real.sqrt (t * h / (2 * Real.pi) / M')) M' 1 (7 / 45) (11 / 18) ≤
      2 ^ 30 * ((t * h) ^ (1 / 9 : ℝ) * M ^ (11 / 24 : ℝ)) := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  have hX : 0 < Real.sqrt (t * h / (2 * Real.pi) / M') := Real.sqrt_pos.mpr (by positivity)
  have hlM0 : 0 ≤ Real.log M := Real.log_nonneg H.hM
  refine log_le_of' (mul_pos (by positivity) (mono_pos hX hM' one_pos)) (by positivity) ?_
  rw [Real.log_mul (by positivity) (mono_pos hX hM' one_pos).ne', log_W H, log_mono' hX hM',
    log_X' H hM', Real.log_mul (by positivity) (by positivity), log_T5 H, log_c, log_K H]
  rw [log_K H] at hM'u
  push_cast
  linarith

/- The terms of process B. -/
public lemma cmp_P1 (H : LogHyp t h M) :
    (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) ≤
      2 ^ 30 * (M ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  refine log_le_of' (by positivity) (by positivity) ?_
  rw [log_W H, Real.log_mul (by positivity) (by positivity), log_T3 H, log_c, log_K H]
  push_cast
  linarith

public lemma cmp_P2 (H : LogHyp t h M) (hT : 10000 ≤ Real.log t) :
    (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (-(4 / 5 : ℝ)) *
        (224 * (t * h / (2 * Real.pi)) / M ^ 4) ^ (1 / 5 : ℝ) ≤
      2 ^ 30 * (M ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  have hlh0 : 0 ≤ Real.log h := Real.log_nonneg H.hh
  have h224 : Real.log 224 ≤ 8 * Real.log 2 := by
    have : Real.log 224 ≤ Real.log (2 ^ 8) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this; push_cast at this; exact this
  have h224' : 0 ≤ Real.log 224 := Real.log_nonneg (by norm_num)
  refine log_le_of' (by positivity) (by positivity) ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), log_l2 H, log_l3 H,
    Real.log_mul (by positivity) (by positivity), log_T3 H, log_c, log_K H]
  have := H.hlM2
  push_cast
  linarith

public lemma cmp_P3 (H : LogHyp t h M) :
    Real.log (2 + M * (t * h / (2 * Real.pi) / (16 * M ^ 3))) ≤ 2 ^ 30 * (1 + Real.log t) := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  have hlt : 0 ≤ Real.log t := Real.log_nonneg H.ht
  have hx : M * (t * h / (2 * Real.pi) / (16 * M ^ 3)) ≤ t * h := by
    rw [show M * (t * h / (2 * Real.pi) / (16 * M ^ 3)) = t * h * (1 / (32 * Real.pi * M ^ 2)) by
      field_simp; ring]
    have : 1 / (32 * Real.pi * M ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := Real.pi_gt_three
      have : 1 ≤ M ^ 2 := one_le_pow₀ H.hM
      nlinarith
    have : 0 < t * h := by positivity
    nlinarith
  have h1 : Real.log (2 + M * (t * h / (2 * Real.pi) / (16 * M ^ 3))) ≤ Real.log (3 * (t * h)) :=
    Real.log_le_log (by positivity) (by nlinarith [H.ht, H.hh])
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul ht.ne' hh.ne'] at h1
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have := H.hlh
  nlinarith

public lemma cmp_P4 (H : LogHyp t h M) :
    M * (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (1 / 5 : ℝ) *
        (224 * (t * h / (2 * Real.pi)) / M ^ 4) ^ (1 / 5 : ℝ) ≤
      2 ^ 30 * (t * h / M) ^ (2 / 5 : ℝ) := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  have h224 : Real.log 224 ≤ 8 * Real.log 2 := by
    have : Real.log 224 ≤ Real.log (2 ^ 8) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this; push_cast at this; exact this
  refine log_le_of' (by positivity) (by positivity) ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity), log_l2 H, log_l3 H,
    Real.log_mul (by positivity) (by positivity), log_T2 H, log_c, log_K H]
  push_cast
  linarith

end


section

variable {t h M M' : ℝ}

/- The size conditions for large `t`. -/
public lemma cond_h (H : LogHyp t h M) (hT : 10000 ≤ Real.log t) : 2 * h ≤ M := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  refine log_le_of' (by positivity) hM ?_
  rw [Real.log_mul (by norm_num) hh.ne']
  have := H.hlh; have := H.hlM1
  linarith

public lemma cond_KM (H : LogHyp t h M) (hT : 10000 ≤ Real.log t) :
    4 * M ^ 2 ≤ t * h / (2 * Real.pi) := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  refine log_le_of' (by positivity) hK ?_
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, log_K H]
  have := H.hlM2; have := Real.log_nonneg H.hh
  push_cast
  linarith

public lemma cond_block (H : LogHyp t h M) (hM' : 0 < M')
    (hM'u : Real.log M' ≤ Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M + 3 * Real.log 2)
    (hM'l : Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M - 3 * Real.log 2 ≤ Real.log M')
    (hT : 10000 ≤ Real.log t) :
    h ^ 2 ≤ t * h / (2 * Real.pi) / (300 * M') ∧ M' ≤ Real.sqrt (t * h / (2 * Real.pi) / M') ∧
    2 ≤ M' ^ (5 / 9 : ℝ) * Real.sqrt (t * h / (2 * Real.pi) / M') ^ (-(2 / 9) : ℝ) ∧
    200 * (M' ^ (5 / 9 : ℝ) * Real.sqrt (t * h / (2 * Real.pi) / M') ^ (-(2 / 9) : ℝ)) ≤ M' := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  have hX : 0 < Real.sqrt (t * h / (2 * Real.pi) / M') := Real.sqrt_pos.mpr (by positivity)
  have hlX := log_X' H hM'
  have hlK := log_K H
  have hlh0 := Real.log_nonneg H.hh
  have h300 : Real.log 300 ≤ 9 * Real.log 2 := by
    have : Real.log 300 ≤ Real.log (2 ^ 9) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this; push_cast at this; exact this
  have h200 : Real.log 200 ≤ 8 * Real.log 2 := by
    have : Real.log 200 ≤ Real.log (2 ^ 8) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this; push_cast at this; exact this
  have := H.hlh; have := H.hlM1; have := H.hlM2
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine log_le_of' (by positivity) (by positivity) ?_
    rw [Real.log_pow, Real.log_div hK.ne' (by positivity), Real.log_mul (by norm_num) hM'.ne']
    push_cast
    linarith
  · refine log_le_of' hM' hX ?_
    rw [hlX]; linarith
  · refine log_le_of' (by norm_num) (by positivity) ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hM', Real.log_rpow hX, hlX]
    linarith
  · refine log_le_of' (by positivity) hM' ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hM', Real.log_rpow hX, hlX]
    linarith

/- The logarithm in the dual sum estimate. -/
public lemma cmp_log (H : LogHyp t h M) (hM' : 0 < M')
    (hM'u : Real.log M' ≤ Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M + 3 * Real.log 2) :
    Real.sqrt (Real.log (2 + M' * Real.sqrt (t * h / (2 * Real.pi) / M')) + 1) ≤
      2 ^ 5 * (1 + Real.log t) := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts H
  obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
  have hX : 0 < Real.sqrt (t * h / (2 * Real.pi) / M') := Real.sqrt_pos.mpr (by positivity)
  have hlt := Real.log_nonneg H.ht
  have hlh0 := Real.log_nonneg H.hh
  have hlM0 := Real.log_nonneg H.hM
  -- `M' X' = √(K M') ≤ 2^20 t h`
  have hMX : M' * Real.sqrt (t * h / (2 * Real.pi) / M') ≤ 2 ^ 20 * (t * h) := by
    refine log_le_of' (by positivity) (by positivity) ?_
    rw [Real.log_mul hM'.ne' hX.ne', log_X' H hM', Real.log_mul (by positivity) (by positivity),
      Real.log_mul ht.ne' hh.ne', log_c]
    rw [log_K H] at hM'u ⊢
    push_cast
    linarith
  have h1 : Real.log (2 + M' * Real.sqrt (t * h / (2 * Real.pi) / M')) ≤ Real.log (2 ^ 21 * (t *
      h)) :=
    Real.log_le_log (by positivity) (by
      have : (1 : ℝ) ≤ t * h := by nlinarith [H.ht, H.hh]
      have : (2 : ℝ) ≤ 2 ^ 20 * (t * h) := by nlinarith
      nlinarith)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul ht.ne' hh.ne', log_c] at h1
  have hpos : 0 ≤ Real.log (2 + M' * Real.sqrt (t * h / (2 * Real.pi) / M')) :=
    Real.log_nonneg (by have : 0 ≤ M' * Real.sqrt (t * h / (2 * Real.pi) / M') := by positivity
                        linarith)
  have hx1 : 1 ≤ Real.log (2 + M' * Real.sqrt (t * h / (2 * Real.pi) / M')) + 1 := by linarith
  calc Real.sqrt (Real.log (2 + M' * Real.sqrt (t * h / (2 * Real.pi) / M')) + 1)
      ≤ Real.log (2 + M' * Real.sqrt (t * h / (2 * Real.pi) / M')) + 1 := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
    _ ≤ 2 ^ 5 * (1 + Real.log t) := by
        have := H.hlh
        push_cast at h1
        linarith

end

public lemma pos_facts' {t h M : ℝ} (H : LogHyp t h M) :
    0 < t ∧ 0 < h ∧ 0 < M ∧ 0 < t * h / (2 * Real.pi) := pos_facts H

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
