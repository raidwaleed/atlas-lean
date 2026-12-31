/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.ProcessB
public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.FourthDerivative
import MathlibExt.NumberTheory.GcdSumMoments.High.Shift
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.LogRatio

/-!
# The exponent pair `(1/11, 3/4)` for the logarithmic phase

`(1/11, 3/4) = A B A B A A B (0, 1)`. Let `t ≥ 1`, natural `M ≥ 1` and `B ≤ 2M` with
`t^(3/8) ≤ 4M` and `M ≤ 16 t^(7/18)`, and let `S` be the alternating sum of `n^(-it)` over
`M ≤ n < B`. Weyl differencing with shifts `h < H` (`norm_sum_Ico_sq_mul_le_correlations`, the
outer `A`) gives a diagonal term bounded by `M` and, for `1 ≤ h < H`, correlations of modulus
`|S_h|`, where `S_h` is the sum of `e(g_h(n))` over `M ≤ n < B - h` and
`g_h(x) = (t/2π) log(1 + h/x)`. For `1 ≤ h ≤ 8 t^(1/12)` the pair `(2/9, 11/18) = B (1/9, 13/18)`
gives `|S_h| ≪ (th/M)^(2/9) M^(7/18)` up to logarithms and the error terms of process B and of the
fourth derivative test (`norm_sum_logRatio_le`). Inside it, for `log t ≥ 10⁴`: `S_h = 0` when
`B - h ≤ M`; otherwise process B turns `S_h` into a dual sum over indices `|ν| ≍ th/M²`, `ν < 0`,
with the explicit dual phase `φ_h(ν) = g_h(X(ν)) - ν X(ν)`,
`X(ν) = (-h + √(h² + 2th/(π|ν|)))/2`, whose second to fifth derivatives are compared with those of
the monomial model `2 √(th/(2π) · |ν|)`; the bound `(1/9, 13/18) = A B (1/14, 11/14)` for the
dual sums uses Weyl differencing, process B again and the fourth derivative test
(`norm_sum_exp_fourth_deriv`) on the doubly dual phase, whose fourth derivative is given through
the inverse function (`dual_phase_props`).

With `H = max 1 ⌊M^(15/22) t^(-2/11)⌋ ≤ 8 t^(1/12)` this gives
`|S| ≤ C t^(1/11) M^(29/44) (1 + log t)^k`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex
open scoped Real

/- The `(2/9, 11/18)` estimate for the differenced logarithmic phase, with the error terms of
process B and of the fourth derivative test, for natural `M ≥ 1`, `B ≤ 2M`, `1 ≤ h ≤ 8 t^(1/12)`
and `t ≥ 1` with `t^(3/8) ≤ 4M`, `M ≤ 16 t^(7/18)`. -/
public theorem norm_sum_logRatio_le : ∃ C : ℝ, ∃ k : ℕ, ∀ {M B h : ℕ} {t : ℝ}, 1 ≤ M →
    B ≤ 2 * M → 1 ≤ h → (h : ℝ) ≤ 8 * t ^ (1 / 12 : ℝ) → 1 ≤ t → t ^ (3 / 8 : ℝ) ≤ 4 * M →
    (M : ℝ) ≤ 16 * t ^ (7 / 18 : ℝ) →
    ‖∑ n ∈ Ico M B, cexp (↑(t * Real.log (1 + h / n)) * I)‖ ≤
      C * (1 + Real.log t) ^ k * ((t * h / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ) +
        (t * h / M) ^ (2 / 5 : ℝ) + (M : ℝ) ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ) + 1 +
        (t * h) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ)) :=
  norm_sum_logRatio_le'

/- The correlations of the alternating logarithmic terms. -/
private lemma corr_eq (t : ℝ) {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t) *
      (starRingEnd ℂ) ((-1 : ℂ) ^ (n + h) * cexp (-(Real.log (n + h : ℕ) : ℂ) * I * t)) =
      (-1 : ℂ) ^ h * cexp (↑(t * Real.log (1 + h / n)) * I) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log (1 + h / n) = Real.log ((n + h : ℕ) : ℝ) - Real.log n := by
    rw [← Real.log_div (by positivity) hn0.ne']
    congr 1; push_cast; field_simp
  rw [map_mul, map_pow, map_neg, map_one, ← Complex.exp_conj, hlog]
  have hc : (starRingEnd ℂ) (-(Real.log (n + h : ℕ) : ℂ) * I * t) =
      (Real.log (n + h : ℕ) : ℂ) * I * t := by
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hc]
  have hpow : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + h) = (-1 : ℂ) ^ h := by
    rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  calc (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t) *
        ((-1 : ℂ) ^ (n + h) * cexp ((Real.log (n + h : ℕ) : ℂ) * I * t))
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + h)) *
        (cexp (-(Real.log n : ℂ) * I * t) * cexp ((Real.log (n + h : ℕ) : ℂ) * I * t)) := by ring
    _ = _ := by
        rw [hpow, ← Complex.exp_add]
        congr 2; push_cast; ring

/- For `1 ≤ h ≤ H`: the increasing error terms of the `(2/9, 11/18)` estimate are at most their
values at `H`, and the decreasing term `M^(3/2) (th)^(-1/2)` at most its value at `h = 1`. -/
private lemma bound_mono {M : ℕ} {t h H : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t) (h1 : 1 ≤ h) (hhH : h ≤ H) :
    (t * h / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ) + (t * h / M) ^ (2 / 5 : ℝ) +
      (M : ℝ) ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ) + 1 +
      (t * h) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ) ≤
    (t * H / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ) + (t * H / M) ^ (2 / 5 : ℝ) +
      (M : ℝ) ^ (3 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ) + 1 +
      (t * H) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have htpos : 0 < t := by linarith
  have e1 : (t * h / M) ^ (2 / 9 : ℝ) ≤ (t * H / M) ^ (2 / 9 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
  have e2 : (t * h / M) ^ (2 / 5 : ℝ) ≤ (t * H / M) ^ (2 / 5 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
  have e3 : (t * h) ^ (-(1 / 2) : ℝ) ≤ t ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos htpos (by nlinarith) (by norm_num)
  have hM72 : 0 ≤ (M : ℝ) ^ (7 / 18 : ℝ) := by positivity
  have hM32 : 0 ≤ (M : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have e4 : (t * h) ^ (1 / 9 : ℝ) ≤ (t * H) ^ (1 / 9 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
  have := mul_le_mul_of_nonneg_right e1 hM72
  have := mul_le_mul_of_nonneg_left e3 hM32
  have := mul_le_mul_of_nonneg_right e4 (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ (11 / 24 : ℝ))
  linarith

/- Logarithmic form of the hypotheses on `M` and `t`. -/
private lemma log_facts {M : ℕ} {t : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t)
    (h38 : t ^ (3 / 8 : ℝ) ≤ 4 * M) (h718 : (M : ℝ) ≤ 16 * t ^ (7 / 18 : ℝ)) :
    0 ≤ Real.log t ∧ 0 ≤ Real.log M ∧ 0 < Real.log 2 ∧
    3 / 8 * Real.log t ≤ 2 * Real.log 2 + Real.log M ∧
    Real.log M ≤ 4 * Real.log 2 + 7 / 18 * Real.log t := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have htpos : 0 < t := by linarith
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hl16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  refine ⟨Real.log_nonneg ht, Real.log_nonneg hM1, Real.log_pos (by norm_num), ?_, ?_⟩
  · have := Real.log_le_log (by positivity) h38
    rw [Real.log_rpow htpos, Real.log_mul (by norm_num) hMpos.ne', hl4] at this
    exact this
  · have := Real.log_le_log hMpos h718
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow htpos, hl16] at this
    exact this

private lemma log_le_of {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Real.log a ≤ Real.log b) :
    a ≤ b := (Real.log_le_log_iff ha hb).mp h

private lemma log_Z {M : ℕ} {t : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t) :
    Real.log (t ^ (2 / 11 : ℝ) * (M : ℝ) ^ (29 / 22 : ℝ)) =
      2 / 11 * Real.log t + 29 / 22 * Real.log M := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have htpos : 0 < t := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow htpos, Real.log_rpow hMpos]

private lemma log_x {M : ℕ} {t : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t) :
    Real.log ((M : ℝ) ^ (15 / 22 : ℝ) * t ^ (-(2 / 11) : ℝ)) =
      15 / 22 * Real.log M - 2 / 11 * Real.log t := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have htpos : 0 < t := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hMpos, Real.log_rpow htpos]
  ring

private lemma term2 {M : ℕ} {t H : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t) (hH : 1 ≤ H)
    (hlH : Real.log H ≤ max 0 (15 / 22 * Real.log M - 2 / 11 * Real.log t))
    (hf : 3 / 8 * Real.log t ≤ 2 * Real.log 2 + Real.log M) (hl2 : 0 < Real.log 2)
    (hlt : 0 ≤ Real.log t) :
    M * ((t * H / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ)) ≤
      4 * (t ^ (2 / 11 : ℝ) * (M : ℝ) ^ (29 / 22 : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have htpos : 0 < t := by linarith
  have hHpos : 0 < H := by linarith
  refine log_le_of (by positivity) (by positivity) ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow hMpos, Real.log_div (by positivity) hMpos.ne',
    Real.log_mul htpos.ne' hHpos.ne', Real.log_mul (by norm_num) (by positivity), log_Z hM ht,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  rcases le_total (15 / 22 * Real.log M - 2 / 11 * Real.log t) 0 with h | h
  · rw [max_eq_left h] at hlH; linarith
  · rw [max_eq_right h] at hlH; linarith

private lemma term3 {M : ℕ} {t H : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t) (hH : 1 ≤ H)
    (hlH : Real.log H ≤ max 0 (15 / 22 * Real.log M - 2 / 11 * Real.log t))
    (hf : 3 / 8 * Real.log t ≤ 2 * Real.log 2 + Real.log M) (hl2 : 0 < Real.log 2)
    (hlt : 0 ≤ Real.log t) :
    M * (t * H / M) ^ (2 / 5 : ℝ) ≤ 4 * (t ^ (2 / 11 : ℝ) * (M : ℝ) ^ (29 / 22 : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have htpos : 0 < t := by linarith
  have hHpos : 0 < H := by linarith
  refine log_le_of (by positivity) (by positivity) ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_div (by positivity) hMpos.ne', Real.log_mul htpos.ne' hHpos.ne',
    Real.log_mul (by norm_num) (by positivity), log_Z hM ht,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  rcases le_total (15 / 22 * Real.log M - 2 / 11 * Real.log t) 0 with h | h
  · rw [max_eq_left h] at hlH; linarith
  · rw [max_eq_right h] at hlH; linarith

private lemma term4 {M : ℕ} {t : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t)
    (hf : Real.log M ≤ 4 * Real.log 2 + 7 / 18 * Real.log t) (hl2 : 0 < Real.log 2)
    (hlt : 0 ≤ Real.log t) :
    M * ((M : ℝ) ^ (3 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ)) ≤
      256 * (t ^ (2 / 11 : ℝ) * (M : ℝ) ^ (29 / 22 : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have htpos : 0 < t := by linarith
  refine log_le_of (by positivity) (by positivity) ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hMpos, Real.log_rpow htpos, Real.log_mul (by norm_num) (by positivity),
    log_Z hM ht, show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
  push_cast
  linarith

private lemma term5 {M : ℕ} {t : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t) (hlt : 0 ≤ Real.log t)
    (hlM : 0 ≤ Real.log M) : (M : ℝ) * 1 ≤ t ^ (2 / 11 : ℝ) * (M : ℝ) ^ (29 / 22 : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have htpos : 0 < t := by linarith
  refine log_le_of (by positivity) (by positivity) ?_
  rw [mul_one, log_Z hM ht]
  linarith

private lemma term1 {M : ℕ} {t H : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t) (hH : 1 ≤ H)
    (hHx : H ≤ max 1 ((M : ℝ) ^ (15 / 22 : ℝ) * t ^ (-(2 / 11) : ℝ)))
    (hHx' : (M : ℝ) ^ (15 / 22 : ℝ) * t ^ (-(2 / 11) : ℝ) ≤ 2 * H) :
    (M : ℝ) ^ 2 / H ≤ 2 * (t ^ (2 / 11 : ℝ) * (M : ℝ) ^ (29 / 22 : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have htpos : 0 < t := by linarith
  have hHpos : 0 < H := by linarith
  set Z := t ^ (2 / 11 : ℝ) * (M : ℝ) ^ (29 / 22 : ℝ) with hZ
  set x := (M : ℝ) ^ (15 / 22 : ℝ) * t ^ (-(2 / 11) : ℝ) with hx
  have hMZ : (M : ℝ) ^ 2 = Z * x := by
    rw [hZ, hx]
    rw [show (M : ℝ) ^ 2 = (M : ℝ) ^ (29 / 22 : ℝ) * (M : ℝ) ^ (15 / 22 : ℝ) by
      rw [← Real.rpow_add hMpos, ← Real.rpow_natCast]; norm_num]
    rw [show t ^ (2 / 11 : ℝ) * (M : ℝ) ^ (29 / 22 : ℝ) * ((M : ℝ) ^ (15 / 22 : ℝ) *
      t ^ (-(2 / 11) : ℝ)) = (t ^ (2 / 11 : ℝ) * t ^ (-(2 / 11) : ℝ)) *
        ((M : ℝ) ^ (29 / 22 : ℝ) * (M : ℝ) ^ (15 / 22 : ℝ)) by ring, ← Real.rpow_add htpos]
    norm_num
  have hZpos : 0 < Z := by positivity
  rw [div_le_iff₀ hHpos, hMZ]
  calc Z * x ≤ Z * (2 * H) := mul_le_mul_of_nonneg_left hHx' hZpos.le
    _ = 2 * Z * H := by ring

private lemma term6 {M : ℕ} {t H : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t) (hH : 1 ≤ H)
    (hlH : Real.log H ≤ max 0 (15 / 22 * Real.log M - 2 / 11 * Real.log t))
    (hf : Real.log M ≤ 4 * Real.log 2 + 7 / 18 * Real.log t) (hl2 : 0 < Real.log 2)
    (hlt : 0 ≤ Real.log t) (hlM : 0 ≤ Real.log M) :
    M * ((t * H) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ)) ≤
      2 * (t ^ (2 / 11 : ℝ) * (M : ℝ) ^ (29 / 22 : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have htpos : 0 < t := by linarith
  have hHpos : 0 < H := by linarith
  refine log_le_of (by positivity) (by positivity) ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow hMpos, Real.log_mul htpos.ne' hHpos.ne',
    Real.log_mul (by norm_num) (by positivity), log_Z hM ht]
  rcases le_total (15 / 22 * Real.log M - 2 / 11 * Real.log t) 0 with h | h
  · rw [max_eq_left h] at hlH; linarith
  · rw [max_eq_right h] at hlH; linarith

/- The power inequalities of the final step. -/
private lemma power_bounds {M : ℕ} {t H : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t)
    (h38 : t ^ (3 / 8 : ℝ) ≤ 4 * M) (h718 : (M : ℝ) ≤ 16 * t ^ (7 / 18 : ℝ)) (hH : 1 ≤ H)
    (hHx : H ≤ max 1 ((M : ℝ) ^ (15 / 22 : ℝ) * t ^ (-(2 / 11) : ℝ)))
    (hHx' : (M : ℝ) ^ (15 / 22 : ℝ) * t ^ (-(2 / 11) : ℝ) ≤ 2 * H) :
    (M : ℝ) ^ 2 / H ≤ 2 * (t ^ (2 / 11 : ℝ) * (M : ℝ) ^ (29 / 22 : ℝ)) ∧
    M * ((t * H / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ) + (t * H / M) ^ (2 / 5 : ℝ) +
      (M : ℝ) ^ (3 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ) + 1 +
      (t * H) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ)) ≤
      267 * (t ^ (2 / 11 : ℝ) * (M : ℝ) ^ (29 / 22 : ℝ)) := by
  obtain ⟨hlt, hlM, hl2, hf1, hf2⟩ := log_facts hM ht h38 h718
  have hHpos : 0 < H := by linarith
  have hlH : Real.log H ≤ max 0 (15 / 22 * Real.log M - 2 / 11 * Real.log t) := by
    rw [← log_x hM ht]
    set x := (M : ℝ) ^ (15 / 22 : ℝ) * t ^ (-(2 / 11) : ℝ) with hx
    have hxpos : 0 < x := by
      have : (0 : ℝ) < M := by exact_mod_cast hM
      positivity
    rcases le_total x 1 with h | h
    · have : H ≤ 1 := hHx.trans (max_le le_rfl h)
      exact (Real.log_nonpos hHpos.le this).trans (le_max_left _ _)
    · have : H ≤ x := hHx.trans (max_le h le_rfl)
      exact (Real.log_le_log hHpos this).trans (le_max_right _ _)
  refine ⟨term1 hM ht hH hHx hHx', ?_⟩
  have t2 := term2 hM ht hH hlH hf1 hl2 hlt
  have t3 := term3 hM ht hH hlH hf1 hl2 hlt
  have t4 := term4 hM ht hf2 hl2 hlt
  have t5 := term5 hM ht hlt hlM
  have t6 := term6 hM ht hH hlH hf2 hl2 hlt hlM
  have e : M * ((t * H / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ) + (t * H / M) ^ (2 / 5 : ℝ) +
      (M : ℝ) ^ (3 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ) + 1 +
      (t * H) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ)) =
      M * ((t * H / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ)) + M * (t * H / M) ^ (2 / 5 : ℝ) +
      M * ((M : ℝ) ^ (3 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ)) + (M : ℝ) * 1 +
      M * ((t * H) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ)) := by ring
  rw [e]
  linarith

/- The last step of `norm_sum_alternating_exponentPair_of_chain`. -/
private lemma chain_final {M t H C' L E S : ℝ} (hMpos : 0 < M) (htpos : 0 < t) (hHpos : 0 < H)
    (hC'0 : 0 ≤ C') (hL1 : 1 ≤ L) (hE0 : 0 ≤ E)
    (p1 : M ^ 2 / H ≤ 2 * (t ^ (2 / 11 : ℝ) * M ^ (29 / 22 : ℝ)))
    (p2 : M * E ≤ 267 * (t ^ (2 / 11 : ℝ) * M ^ (29 / 22 : ℝ)))
    (h1 : S ^ 2 * H ≤ 4 * M * (M + H * (C' * L * E))) (hS0 : 0 ≤ S := by positivity) :
    S ≤ Real.sqrt (8 + 1068 * C') * t ^ (1 / 11 : ℝ) * M ^ (29 / 44 : ℝ) * L := by
  set Z : ℝ := t ^ (2 / 11 : ℝ) * M ^ (29 / 22 : ℝ) with hZ
  have hZpos : 0 < Z := by positivity
  have hS2 : S ^ 2 ≤ (8 + 1068 * C') * Z * L := by
    have h2 : S ^ 2 ≤ 4 * (M ^ 2 / H) + 4 * C' * L * (M * E) := by
      rw [← le_div_iff₀ hHpos] at h1
      refine h1.trans (le_of_eq ?_)
      field_simp
    have h3 : 4 * (M ^ 2 / H) ≤ 8 * Z * L := by
      have := mul_le_mul_of_nonneg_left p1 (by norm_num : (0 : ℝ) ≤ 4)
      have : 8 * Z ≤ 8 * Z * L := le_mul_of_one_le_right (by positivity) hL1
      linarith
    have h4 : 4 * C' * L * (M * E) ≤ 1068 * C' * Z * L := by
      have := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ 4 * C' * L)
      linarith
    linarith
  have hsq : Real.sqrt ((8 + 1068 * C') * Z * L) ≤
      Real.sqrt (8 + 1068 * C') * t ^ (1 / 11 : ℝ) * M ^ (29 / 44 : ℝ) * L := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hZs : Real.sqrt Z = t ^ (1 / 11 : ℝ) * M ^ (29 / 44 : ℝ) := by
      rw [hZ, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul htpos.le, ← Real.rpow_mul hMpos.le]
      norm_num
    rw [hZs]
    have hLs : Real.sqrt L ≤ L := by
      rw [Real.sqrt_le_left (by linarith)]
      have : L * 1 ≤ L * L := mul_le_mul_of_nonneg_left hL1 (by linarith)
      nlinarith
    have : 0 ≤ Real.sqrt (8 + 1068 * C') * (t ^ (1 / 11 : ℝ) * M ^ (29 / 44 : ℝ)) := by
      positivity
    calc Real.sqrt (8 + 1068 * C') * (t ^ (1 / 11 : ℝ) * M ^ (29 / 44 : ℝ)) * Real.sqrt L
        ≤ Real.sqrt (8 + 1068 * C') * (t ^ (1 / 11 : ℝ) * M ^ (29 / 44 : ℝ)) * L :=
          mul_le_mul_of_nonneg_left hLs this
      _ = _ := by ring
  calc S = Real.sqrt (S ^ 2) := (Real.sqrt_sq hS0).symm
    _ ≤ Real.sqrt ((8 + 1068 * C') * Z * L) := Real.sqrt_le_sqrt hS2
    _ ≤ _ := hsq

/- The exponent pair `(1/11, 3/4)` for the alternating logarithmic phase in the range used. -/
public theorem norm_sum_alternating_exponentPair_of_chain :
    ∃ C : ℝ, ∃ k : ℕ, ∀ {M B : ℕ}, 1 ≤ M → B ≤ 2 * M → ∀ {t : ℝ}, 1 ≤ t →
      t ^ (3 / 8 : ℝ) ≤ 4 * M → (M : ℝ) ≤ 16 * t ^ (7 / 18 : ℝ) →
      ‖∑ n ∈ Ico M B, (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t)‖ ≤
        C * t ^ (1 / 11 : ℝ) * (M : ℝ) ^ (29 / 44 : ℝ) * (1 + Real.log t) ^ k := by
  obtain ⟨C, k, hch⟩ := norm_sum_logRatio_le
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  refine ⟨Real.sqrt (8 + 1068 * C'), k, fun {M B} hM hB {t} ht h38 h718 => ?_⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have htpos : 0 < t := by linarith
  set L : ℝ := (1 + Real.log t) ^ k with hL
  have hL1 : 1 ≤ L := one_le_pow₀ (by linarith [Real.log_nonneg ht])
  set x : ℝ := (M : ℝ) ^ (15 / 22 : ℝ) * t ^ (-(2 / 11) : ℝ) with hx
  have hxpos : 0 < x := by positivity
  obtain ⟨hlt, hlM, hl2, hf1, hf2⟩ := log_facts hM ht h38 h718
  set H : ℕ := max 1 ⌊x⌋₊ with hHdef
  have hH1 : 1 ≤ H := le_max_left _ _
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hxM : x ≤ M := by
    refine log_le_of hxpos hMpos ?_
    rw [log_x hM ht]; linarith
  have hHM : H ≤ M := max_le hM (Nat.floor_le_of_le hxM)
  have hHx : (H : ℝ) ≤ max 1 x := by
    rw [hHdef]; push_cast
    exact max_le_max le_rfl (Nat.floor_le hxpos.le)
  have hHx' : x ≤ 2 * H := by
    rcases le_total x 1 with h | h
    · have : (1 : ℝ) ≤ H := by exact_mod_cast hH1
      linarith
    · have h1 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
      have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast h)
      have h3 : (⌊x⌋₊ : ℝ) ≤ H := by rw [hHdef]; push_cast; exact le_max_right _ _
      linarith
  have hHt : (H : ℝ) ≤ 8 * t ^ (1 / 12 : ℝ) := by
    refine hHx.trans (max_le ?_ ?_)
    · have : 1 ≤ t ^ (1 / 12 : ℝ) := Real.one_le_rpow ht (by norm_num)
      linarith
    · refine log_le_of hxpos (by positivity) ?_
      rw [log_x hM ht, Real.log_mul (by norm_num) (by positivity), Real.log_rpow htpos,
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; linarith
  set u : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t) with hu
  have hW := norm_sum_Ico_sq_mul_le_correlations hB (by omega : 0 < H) hHM u
  set E : ℝ := (t * H / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ) + (t * H / M) ^ (2 / 5 : ℝ) +
    (M : ℝ) ^ (3 / 2 : ℝ) * t ^ (-(1 / 2) : ℝ) + 1 +
    (t * H) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  have hcorr : ∀ h ∈ range H, ‖∑ n ∈ Ico M (B - h), u n * (starRingEnd ℂ) (u (n + h))‖ ≤
      (if h = 0 then (M : ℝ) else 0) + C' * L * E := by
    intro h hh
    have hh' : h < H := mem_range.mp hh
    have he : ∑ n ∈ Ico M (B - h), u n * (starRingEnd ℂ) (u (n + h)) =
        (-1 : ℂ) ^ h * ∑ n ∈ Ico M (B - h), cexp (↑(t * Real.log (1 + h / n)) * I) := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      exact corr_eq t (le_trans hM (mem_Ico.mp hn).1) h
    rw [he, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hCLE : 0 ≤ C' * L * E := by positivity
    split_ifs with h0
    · subst h0
      refine (norm_sum_le _ _).trans ?_
      simp only [Complex.norm_exp_ofReal_mul_I, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have : B - 0 - M ≤ M := by omega
      have : ((B - 0 - M : ℕ) : ℝ) ≤ M := by exact_mod_cast this
      linarith
    · have h1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr h0
      have hhH : (h : ℝ) ≤ H := by exact_mod_cast hh'.le
      have hch' := hch hM (show B - h ≤ 2 * M by omega) h1 ((Nat.cast_le.mpr hh'.le).trans hHt)
        ht h38 h718
      have hmono := bound_mono hM ht (by exact_mod_cast h1 : (1 : ℝ) ≤ h) hhH
      rw [zero_add]
      refine hch'.trans ?_
      calc C * (1 + Real.log t) ^ k * ((t * h / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ) +
            (t * h / M) ^ (2 / 5 : ℝ) + (M : ℝ) ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ) + 1 +
            (t * h) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ))
          ≤ C' * L * ((t * h / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ) +
            (t * h / M) ^ (2 / 5 : ℝ) + (M : ℝ) ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ) + 1 +
            (t * h) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ)) := by
            gcongr; exact le_max_left _ _
        _ ≤ C' * L * E := mul_le_mul_of_nonneg_left hmono (by positivity)
  have hsum : ∑ h ∈ range H, ‖∑ n ∈ Ico M (B - h), u n * (starRingEnd ℂ) (u (n + h))‖ ≤
      M + H * (C' * L * E) := by
    refine (sum_le_sum hcorr).trans ?_
    rw [sum_add_distrib, sum_ite_eq' (range H) 0 (fun _ => (M : ℝ)), if_pos (by simp; omega),
      sum_const, card_range, nsmul_eq_mul]
  obtain ⟨p1, p2⟩ := power_bounds hM ht h38 h718 (by exact_mod_cast hH1) hHx hHx'
  have h1 : ‖∑ n ∈ Ico M B, (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t)‖ ^ 2 * H ≤
      4 * M * (M + H * (C' * L * E)) :=
    hW.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact chain_final hMpos htpos hHpos hC'0 hL1 hE0 p1 p2 h1

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
