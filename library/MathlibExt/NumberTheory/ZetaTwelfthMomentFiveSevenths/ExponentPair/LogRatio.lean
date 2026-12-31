/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.FirstB
public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.LogRatioArith
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.Dyadic

/-!
# The `(2/9, 11/18)` estimate for the differenced logarithmic phase

For natural `M ≥ 1`, `B ≤ 2M`, `1 ≤ h ≤ 8 t^(1/12)` and `t ≥ 1` with `t^(3/8) ≤ 4M` and
`M ≤ 16 t^(7/18)`: for `log t < 10⁴` the trivial bound suffices; otherwise the sum is empty when
`B ≤ M`, and for `M < B` process B on `g(x) = (t/2π) log(1 + h/x)` (`first_B`), summation by
parts (`norm_dual_sum_le`), dyadic splitting (`norm_sum_dyadic_le`) and the exponent pair
`(1/9, 13/18)` for the dual sums (`norm_sum_dual_le`) give `norm_sum_logRatio_le'`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex Set
open scoped Real

/- The range of the dual variable. -/
private lemma range_facts {t h M : ℝ} {B : ℕ} (H : LogHyp t h M) (hT : 10000 ≤ Real.log t)
    (hMB : M + 1 ≤ B) (hB : (B : ℝ) ≤ 2 * M) :
    1 ≤ (-⌊t * h / (2 * Real.pi) / h * (1 / ((B : ℝ) - 1 / 2 + h) - 1 / ((B : ℝ) - 1 / 2))⌋).toNat ∧
    (-⌊t * h / (2 * Real.pi) / h * (1 / (M - 1 / 2 + h) - 1 / (M - 1 / 2))⌋).toNat ≤
      32 * (-⌊t * h / (2 * Real.pi) / h * (1 / ((B : ℝ) - 1 / 2 + h) - 1 / ((B : ℝ) - 1 /
          2))⌋).toNat ∧
    ∀ m : ℕ, (-⌊t * h / (2 * Real.pi) / h * (1 / ((B : ℝ) - 1 / 2 + h) - 1 / ((B : ℝ) - 1 /
        2))⌋).toNat ≤ m →
      m ≤ (-⌊t * h / (2 * Real.pi) / h * (1 / (M - 1 / 2 + h) - 1 / (M - 1 / 2))⌋).toNat →
      Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M - 3 * Real.log 2 ≤ Real.log m ∧
      Real.log m ≤ Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M + 3 * Real.log 2 := by
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts' H
  set K := t * h / (2 * Real.pi) with hKdef
  have h2h := cond_h H hT
  have hKM := cond_KM H hT
  set a : ℝ := M - 1 / 2 with ha_def
  set b : ℝ := (B : ℝ) - 1 / 2 with hb_def
  have ha : M / 2 ≤ a := by have := H.hM; linarith
  have hab : a < b := by linarith
  have hb : b ≤ 2 * M := by linarith
  have hbh : b + h ≤ 3 * M := by linarith
  have ha0 : 0 < a := by linarith
  have eg : ∀ z, 0 < z → K / h * (1 / (z + h) - 1 / z) = -(K / (z * (z + h))) := fun z hz => by
    field_simp; ring
  rw [eg b (by linarith), eg a ha0, Int.floor_neg, Int.floor_neg, neg_neg, neg_neg]
  set x₁ := K / (b * (b + h)) with hx₁
  set x₂ := K / (a * (a + h)) with hx₂
  have hb0 : 0 < b := by linarith
  have hbh0 : 0 < b + h := by linarith
  have hx₁0 : 0 < x₁ := div_pos hK (mul_pos hb0 hbh0)
  have hx₁l : K / (6 * M ^ 2) ≤ x₁ := by
    apply div_le_div_of_nonneg_left hK.le (mul_pos hb0 hbh0)
    nlinarith
  have hah0 : 0 < a + h := by linarith
  have hx₂u : x₂ ≤ 4 * K / M ^ 2 := by
    rw [hx₂, div_le_div_iff₀ (mul_pos ha0 hah0) (by positivity)]
    have : M ^ 2 / 4 ≤ a * (a + h) := by nlinarith
    nlinarith
  have hc1 : (x₁ : ℝ) ≤ ((⌈x₁⌉).toNat : ℝ) := by
    have h1 := Int.le_ceil x₁
    have h2 : (0 : ℤ) ≤ ⌈x₁⌉ := Int.ceil_nonneg hx₁0.le
    have : (((⌈x₁⌉).toNat : ℕ) : ℤ) = ⌈x₁⌉ := Int.toNat_of_nonneg h2
    have h3 : ((((⌈x₁⌉).toNat : ℕ) : ℤ) : ℝ) = ((⌈x₁⌉ : ℤ) : ℝ) := by rw [this]
    push_cast at h3; linarith
  have hc2 : (((⌈x₂⌉).toNat : ℕ) : ℝ) ≤ x₂ + 1 := by
    have h1 := Int.ceil_lt_add_one x₂
    have h2 : (0 : ℤ) ≤ ⌈x₂⌉ := Int.ceil_nonneg (div_pos hK (mul_pos ha0 hah0)).le
    have : (((⌈x₂⌉).toNat : ℕ) : ℤ) = ⌈x₂⌉ := Int.toNat_of_nonneg h2
    have h3 : ((((⌈x₂⌉).toNat : ℕ) : ℤ) : ℝ) = ((⌈x₂⌉ : ℤ) : ℝ) := by rw [this]
    push_cast at h3; linarith
  have hKM2 : 4 ≤ K / M ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((⌈x₁⌉).toNat : ℝ) := lt_of_lt_of_le hx₁0 hc1
    exact_mod_cast this
  · have : (((⌈x₂⌉).toNat : ℕ) : ℝ) ≤ 32 * (((⌈x₁⌉).toNat : ℕ) : ℝ) := by
      have e1 : K / (6 * M ^ 2) = (K / M ^ 2) / 6 := by field_simp
      have e2 : 4 * K / M ^ 2 = 4 * (K / M ^ 2) := by ring
      rw [e1] at hx₁l; rw [e2] at hx₂u
      linarith
    exact_mod_cast this
  · intro m h1 h2
    have hm1 : x₁ ≤ (m : ℝ) := hc1.trans (by exact_mod_cast h1)
    have hm2 : (m : ℝ) ≤ x₂ + 1 := le_trans (by exact_mod_cast h2) hc2
    have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le hx₁0 hm1
    obtain ⟨l2, l21, lpi, lpi3⟩ := log_two_facts
    have hlK : Real.log (K / M ^ 2) = Real.log K - 2 * Real.log M := by
      rw [Real.log_div hK.ne' (by positivity), Real.log_pow]; push_cast; ring
    constructor
    · have : K / (6 * M ^ 2) ≤ (m : ℝ) := hx₁l.trans hm1
      have h3 := Real.log_le_log (by positivity) this
      rw [show K / (6 * M ^ 2) = (K / M ^ 2) / 6 by field_simp, Real.log_div (by positivity)
        (by norm_num), hlK] at h3
      have h6 : Real.log 6 ≤ 3 * Real.log 2 := by
        have : Real.log 6 ≤ Real.log (2 ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_pow] at this; push_cast at this; exact this
      linarith
    · have : (m : ℝ) ≤ 8 * (K / M ^ 2) := by
        have e2 : 4 * K / M ^ 2 = 4 * (K / M ^ 2) := by ring
        rw [e2] at hx₂u; linarith
      have h3 := Real.log_le_log hm0 this
      rw [Real.log_mul (by norm_num) (by positivity), hlK,
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h3
      push_cast at h3
      linarith

/- One dyadic block of the dual sum, weighted by `l₂^{-1/2}`. -/
private lemma block_bound : ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ {t h M : ℝ} {m m' : ℕ}, LogHyp t h M →
    10000 ≤ Real.log t → 1 ≤ m →
    Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M - 3 * Real.log 2 ≤ Real.log m →
    Real.log m ≤ Real.log (t * h / (2 * Real.pi)) - 2 * Real.log M + 3 * Real.log 2 → m' ≤ 2 * m →
    (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) *
        ‖∑ u ∈ Finset.Ico m m', cexp (2 * π * dPhi (t * h / (2 * Real.pi)) h u * I)‖ ≤
      C₄ * (1 + Real.log t) * ((t * h / M) ^ (2 / 9 : ℝ) * M ^ (7 / 18 : ℝ) +
        (t * h / M) ^ (2 / 5 : ℝ) + M ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ) + 1 +
        (t * h) ^ (1 / 9 : ℝ) * M ^ (11 / 24 : ℝ)) := by
  obtain ⟨C₂, hC₂0, hdual⟩ := norm_sum_dual_le
  refine ⟨C₂ * 2 ^ 30 * 40, by positivity, fun {t h M m m'} H hT hm hml hmu hm' => ?_⟩
  obtain ⟨ht, hh, hM, hK⟩ := pos_facts' H
  set K := t * h / (2 * Real.pi) with hKdef
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨c1, c2, c3, c4⟩ := cond_block H hm0 hmu hml hT
  have hb := hdual (K := K) (h := h) (M' := m) (B' := m') hK hh hm hm' c1 c2 c3 c4
  set W := (K / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) with hW
  have hW0 : 0 ≤ W := by positivity
  set X := Real.sqrt (K / m) with hX
  have b1 := cmp_B1 H hm0 hmu
  have b2 := cmp_B2 H hm0 hmu
  have b3 := cmp_B3 H hm0 hmu hT
  have b4 := cmp_B4 H hm0 hmu hT
  have b5 := cmp_B5 H hm0 hmu hT
  have b6 := cmp_B6 H hm0 hmu
  have bl := cmp_log H hm0 hmu
  have hlt : 0 ≤ Real.log t := Real.log_nonneg H.ht
  set T1 := (t * h / M) ^ (2 / 9 : ℝ) * M ^ (7 / 18 : ℝ)
  set T2 := (t * h / M) ^ (2 / 5 : ℝ)
  set T3 := M ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ)
  set T5 := (t * h) ^ (1 / 9 : ℝ) * M ^ (11 / 24 : ℝ)
  have hT1 : 0 ≤ T1 := by positivity
  have hT2 : 0 ≤ T2 := by positivity
  have hT3 : 0 ≤ T3 := by positivity
  have hT5 : 0 ≤ T5 := by positivity
  -- the square root term
  have hsq : W * Real.sqrt (m * (Real.log (2 + m * X) + 1)) ≤ 2 ^ 30 * T1 * (2 ^ 5 * (1 + Real.log
      t)) := by
    rw [Real.sqrt_mul hm0.le, ← mul_assoc]
    exact mul_le_mul b5 bl (Real.sqrt_nonneg _) (by positivity)
  have hmono : ∀ p q : ℝ, 0 ≤ mono X m 1 p q := fun p q =>
    (mono_pos (Real.sqrt_pos.mpr (by positivity)) hm0 one_pos).le
  calc W * ‖∑ u ∈ Finset.Ico m m', cexp (2 * π * dPhi K h u * I)‖
      ≤ W * (C₂ * (mono X m 1 (1 / 9) (13 / 18) + mono X m 1 (13 / 72) (11 / 18) +
          mono X m 1 (7 / 36) (17 / 36) + mono X m 1 (-(1 / 4)) 1 +
          Real.sqrt (m * (Real.log (2 + m * X) + 1)) + mono X m 1 (7 / 45) (11 / 18))) :=
        mul_le_mul_of_nonneg_left hb hW0
    _ = C₂ * (W * mono X m 1 (1 / 9) (13 / 18) + W * mono X m 1 (13 / 72) (11 / 18) +
          W * mono X m 1 (7 / 36) (17 / 36) + W * mono X m 1 (-(1 / 4)) 1 +
          W * Real.sqrt (m * (Real.log (2 + m * X) + 1)) + W * mono X m 1 (7 / 45) (11 / 18)) := by
        ring
    _ ≤ C₂ * (2 ^ 30 * T1 + 2 ^ 30 * T5 + 2 ^ 30 * T1 + 2 ^ 30 * T2 +
          2 ^ 30 * T1 * (2 ^ 5 * (1 + Real.log t)) + 2 ^ 30 * T5) := by
        gcongr
    _ ≤ C₂ * 2 ^ 30 * 40 * (1 + Real.log t) * (T1 + T2 + T3 + 1 + T5) := by
        have hL : 1 ≤ 1 + Real.log t := by linarith
        have e : C₂ * (2 ^ 30 * T1 + 2 ^ 30 * T5 + 2 ^ 30 * T1 + 2 ^ 30 * T2 +
            2 ^ 30 * T1 * (2 ^ 5 * (1 + Real.log t)) + 2 ^ 30 * T5) =
            C₂ * 2 ^ 30 * (2 * T1 + 2 * T5 + T2 + 32 * (1 + Real.log t) * T1) := by ring
        rw [e]
        have hC : 0 ≤ C₂ * 2 ^ 30 := by positivity
        have h1 : 2 * T1 + 2 * T5 + T2 + 32 * (1 + Real.log t) * T1 ≤
            40 * (1 + Real.log t) * (T1 + T2 + T3 + 1 + T5) := by
          nlinarith [mul_le_mul_of_nonneg_right hL hT1, mul_le_mul_of_nonneg_right hL hT2,
            mul_le_mul_of_nonneg_right hL hT5, mul_nonneg (by linarith : (0:ℝ) ≤ 1 + Real.log
                t) hT3]
        calc C₂ * 2 ^ 30 * (2 * T1 + 2 * T5 + T2 + 32 * (1 + Real.log t) * T1)
            ≤ C₂ * 2 ^ 30 * (40 * (1 + Real.log t) * (T1 + T2 + T3 + 1 + T5)) :=
              mul_le_mul_of_nonneg_left h1 hC
          _ = _ := by ring

/- The dual sum of `first_B` for large `t`. -/
private lemma dual_part : ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ {t h M : ℝ} {B : ℕ}, LogHyp t h M →
    10000 ≤ Real.log t → M + 1 ≤ B → (B : ℝ) ≤ 2 * M →
    ‖∑ u ∈ Finset.Ico (-⌊t * h / (2 * Real.pi) / h *
          (1 / ((B : ℝ) - 1 / 2 + h) - 1 / ((B : ℝ) - 1 / 2))⌋).toNat
        (-⌊t * h / (2 * Real.pi) / h * (1 / (M - 1 / 2 + h) - 1 / (M - 1 / 2))⌋).toNat,
      cexp (2 * π * (dPhi (t * h / (2 * Real.pi)) h u + 1 / 8) * I) /
        (Real.sqrt (t * h / (2 * Real.pi) / h * (1 / (dX (t * h / (2 * Real.pi)) h u + 0) ^ 2 -
          1 / (dX (t * h / (2 * Real.pi)) h u + h) ^ 2)) : ℂ)‖ ≤
      C₅ * (1 + Real.log t) * ((t * h / M) ^ (2 / 9 : ℝ) * M ^ (7 / 18 : ℝ) +
        (t * h / M) ^ (2 / 5 : ℝ) + M ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ) + 1 +
        (t * h) ^ (1 / 9 : ℝ) * M ^ (11 / 24 : ℝ)) := by
  obtain ⟨C₄, hC₄0, hblk⟩ := block_bound
  refine ⟨10 * C₄, by positivity, fun {t h M B} H hT hMB1 hB2 => ?_⟩
  obtain ⟨hU1, hU32, hrange⟩ := range_facts (B := B) H hT hMB1 hB2
  obtain ⟨ht0, hh0, hM0, hK⟩ := pos_facts' H
  have h2h := cond_h H hT
  have hlt : 0 ≤ Real.log t := Real.log_nonneg H.ht
  set K := t * h / (2 * Real.pi) with hKdef
  set Ts := (t * h / M) ^ (2 / 9 : ℝ) * M ^ (7 / 18 : ℝ) + (t * h / M) ^ (2 / 5 : ℝ) +
    M ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ) + 1 + (t * h) ^ (1 / 9 : ℝ) * M ^ (11 / 24 : ℝ)
    with hTs
  have hTs0 : 0 ≤ Ts := by positivity
  set W := (K / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) with hW
  have hW0 : 0 < W := by positivity
  set Dm := C₄ * (1 + Real.log t) * Ts / W with hDm
  have hDm0 : 0 ≤ Dm := by positivity
  have ha0 : 0 < M - 1 / 2 := by have := H.hM; linarith
  have hab : M - 1 / 2 < (B : ℝ) - 1 / 2 := by linarith
  have hG : ∀ x ∈ Icc (M - 1 / 2) ((B : ℝ) - 1 / 2),
      K / (16 * M ^ 3) ≤ K / h * (1 / (x + 0) ^ 2 - 1 / (x + h) ^ 2) :=
    fun x hx => (gPh_bounds (x := x) hK hh0 hM0 (by have := H.hM; linarith [hx.1])
      (by linarith [hx.2]) (by have := H.hh; linarith [hx.1])).1
  have hKp := fun (U : ℕ) (hU1' : (-⌊K / h * (1 / ((B : ℝ) - 1 / 2 + h) - 1 / ((B : ℝ) - 1 /
      2))⌋).toNat ≤ U)
      (hU2' : U ≤ (-⌊K / h * (1 / (M - 1 / 2 + h) - 1 / (M - 1 / 2))⌋).toNat) =>
    show ‖∑ u ∈ Finset.Ico (-⌊K / h * (1 / ((B : ℝ) - 1 / 2 + h) - 1 / ((B : ℝ) - 1 / 2))⌋).toNat U,
        cexp (2 * π * dPhi K h u * I)‖ ≤ 5 * Dm from by
      refine norm_sum_dyadic_le hU1 (hU2'.trans hU32) (fun m m' hm hm' hm'U => ?_) hDm0
      rcases le_total m' m with h0 | h0
      · rw [Finset.Ico_eq_empty_of_le h0, Finset.sum_empty, norm_zero]; exact hDm0
      obtain ⟨hl1, hl2⟩ := hrange m hm (by omega)
      have hb := hblk (t := t) (h := h) (M := M) (m := m) (m' := m') H hT (by omega) hl1 hl2 hm'
      rw [hDm, le_div_iff₀ hW0, mul_comm]
      exact hb
  have hD := norm_dual_sum_le hK hh0 ha0 hab (by positivity) hG hKp
  refine hD.trans (le_of_eq ?_)
  rw [hDm]; field_simp; ring

/- The error terms of `first_B` for large `t`. -/
private lemma pb_part {t h M : ℝ} (H : LogHyp t h M) (hT : 10000 ≤ Real.log t) :
    (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) +
      (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (-(4 / 5 : ℝ)) *
        (224 * (t * h / (2 * Real.pi)) / M ^ 4) ^ (1 / 5 : ℝ) +
      Real.log (2 + M * (t * h / (2 * Real.pi) / (16 * M ^ 3))) +
      M * (t * h / (2 * Real.pi) / (16 * M ^ 3)) ^ (1 / 5 : ℝ) *
        (224 * (t * h / (2 * Real.pi)) / M ^ 4) ^ (1 / 5 : ℝ) ≤
      2 ^ 30 * 4 * (1 + Real.log t) * ((t * h / M) ^ (2 / 9 : ℝ) * M ^ (7 / 18 : ℝ) +
        (t * h / M) ^ (2 / 5 : ℝ) + M ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ) + 1 +
        (t * h) ^ (1 / 9 : ℝ) * M ^ (11 / 24 : ℝ)) := by
  obtain ⟨ht0, hh0, hM0, hK⟩ := pos_facts' H
  have hlt : 0 ≤ Real.log t := Real.log_nonneg H.ht
  have p1 := cmp_P1 H
  have p2 := cmp_P2 H hT
  have p3 := cmp_P3 H
  have p4 := cmp_P4 H
  set T1 := (t * h / M) ^ (2 / 9 : ℝ) * M ^ (7 / 18 : ℝ)
  set T2 := (t * h / M) ^ (2 / 5 : ℝ)
  set T3 := M ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ)
  set T5 := (t * h) ^ (1 / 9 : ℝ) * M ^ (11 / 24 : ℝ)
  have hT1 : 0 ≤ T1 := by positivity
  have hT2 : 0 ≤ T2 := by positivity
  have hT3 : 0 ≤ T3 := by positivity
  have hT5 : 0 ≤ T5 := by positivity
  have hL1 : 1 ≤ 1 + Real.log t := by linarith
  have k3 := mul_le_mul_of_nonneg_right hL1 hT3
  have k2 := mul_le_mul_of_nonneg_right hL1 hT2
  have k1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log t) hT1
  have k5 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log t) hT5
  have e : 2 ^ 30 * 4 * (1 + Real.log t) * (T1 + T2 + T3 + 1 + T5) =
      2 ^ 30 * 4 * ((1 + Real.log t) * T1 + (1 + Real.log t) * T2 + (1 + Real.log t) * T3 +
        (1 + Real.log t) + (1 + Real.log t) * T5) := by ring
  rw [e]
  nlinarith

/- The triangle inequality through an intermediate term. -/
private lemma norm_le_of_sub {S D : ℂ} {x y : ℝ} (h1 : ‖S - D‖ ≤ x) (h2 : ‖D‖ ≤
    y) : ‖S‖ ≤ x + y := by
  have := norm_add_le (S - D) D
  rw [sub_add_cancel] at this
  linarith

/- The `(2/9, 11/18)` estimate for the differenced logarithmic phase, with the error terms of
process B and of the fourth derivative test, for natural `M ≥ 1`, `B ≤ 2M`, `1 ≤ h ≤ 8 t^(1/12)`
and `t ≥ 1` with `t^(3/8) ≤ 4M`, `M ≤ 16 t^(7/18)`. -/
public theorem norm_sum_logRatio_le' : ∃ C : ℝ, ∃ k : ℕ, ∀ {M B h : ℕ} {t : ℝ}, 1 ≤ M →
    B ≤ 2 * M → 1 ≤ h → (h : ℝ) ≤ 8 * t ^ (1 / 12 : ℝ) → 1 ≤ t → t ^ (3 / 8 : ℝ) ≤ 4 * M →
    (M : ℝ) ≤ 16 * t ^ (7 / 18 : ℝ) →
    ‖∑ n ∈ Finset.Ico M B, cexp (↑(t * Real.log (1 + h / n)) * I)‖ ≤
      C * (1 + Real.log t) ^ k * ((t * h / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ) +
        (t * h / M) ^ (2 / 5 : ℝ) + (M : ℝ) ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ) + 1 +
        (t * h) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ)) := by
  obtain ⟨CB, hCB0, hFB⟩ := first_B
  obtain ⟨C₅, hC₅0, hDP⟩ := dual_part
  refine ⟨max (16 * Real.exp 10000) (CB * 2 ^ 30 * 4 + C₅), 1,
    fun {M B h t} hM hB hh hh8 ht h38 h718 => ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have htpos : 0 < t := by linarith
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht
  have hTs1 : 1 ≤ (t * h / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ) +
      (t * h / M) ^ (2 / 5 : ℝ) + (M : ℝ) ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ) + 1 +
      (t * h) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ) := by
    have : 0 ≤ (t * h / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ) := by positivity
    have : 0 ≤ (t * h / M) ^ (2 / 5 : ℝ) := by positivity
    have : 0 ≤ (M : ℝ) ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ) := by positivity
    have : 0 ≤ (t * h) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ) := by positivity
    linarith
  set Ts := (t * h / M) ^ (2 / 9 : ℝ) * (M : ℝ) ^ (7 / 18 : ℝ) +
      (t * h / M) ^ (2 / 5 : ℝ) + (M : ℝ) ^ (3 / 2 : ℝ) * (t * h) ^ (-(1 / 2) : ℝ) + 1 +
      (t * h) ^ (1 / 9 : ℝ) * (M : ℝ) ^ (11 / 24 : ℝ) with hTs
  set C := max (16 * Real.exp 10000) (CB * 2 ^ 30 * 4 + C₅) with hC
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  have hLTs : 1 ≤ (1 + Real.log t) ^ 1 * Ts := by
    rw [pow_one]; nlinarith
  have hCTs : C ≤ C * (1 + Real.log t) ^ 1 * Ts := by
    have := mul_le_mul_of_nonneg_left hLTs hC0
    linarith
  by_cases hT : Real.log t < 10000
  · -- the trivial bound
    refine le_trans ?_ hCTs
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ n ∈ Finset.Ico M B, ‖cexp (↑(t * Real.log (1 + h / n)) * I)‖ ≤ 1 := fun n _ => by
      rw [Complex.norm_exp_ofReal_mul_I]
    refine (Finset.sum_le_sum h1).trans ?_
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hBM : ((B - M : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : B - M ≤ M)
    have ht1 : t ^ (7 / 18 : ℝ) ≤ t := by
      calc t ^ (7 / 18 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
        _ = t := Real.rpow_one t
    have hte : t ≤ Real.exp 10000 := by
      rw [← Real.exp_log htpos]; exact Real.exp_le_exp.mpr hT.le
    calc ((B - M : ℕ) : ℝ) ≤ M := hBM
      _ ≤ 16 * t ^ (7 / 18 : ℝ) := h718
      _ ≤ 16 * Real.exp 10000 := by nlinarith
      _ ≤ C := le_max_left _ _
  push Not at hT
  have H := logHyp_of ht hhr hMr hh8 h38 h718
  by_cases hBM : B ≤ M
  · rw [Finset.Ico_eq_empty_of_le hBM, Finset.sum_empty, norm_zero]
    exact le_trans hC0 hCTs
  push Not at hBM
  obtain ⟨-, hh0, hM0, hK⟩ := pos_facts' H
  have h2h := cond_h H hT
  have hhM : (h : ℝ) ≤ M - 1 / 2 := by linarith
  have hMB1 : (M : ℝ) + 1 ≤ B := by exact_mod_cast hBM
  have hB2 : (B : ℝ) ≤ 2 * M := by exact_mod_cast hB
  have hDg := hDP (t := t) (h := h) (M := M) (B := B) H hT hMB1 hB2
  have hpb := pb_part H hT
  have hfb := hFB hK hh0 hM hBM hB hhM
  -- the sum is a sum of `e(g(n))`
  have hS : ∑ n ∈ Finset.Ico M B, cexp (↑(t * Real.log (1 + h / n)) * I) =
      ∑ n ∈ Finset.Ico M B, cexp (2 * π * gPh (t * h / (2 * Real.pi)) h n * I) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    simp only [gPh]
    have hh' : ((h : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [hS]
  have hfb' := hfb.trans (mul_le_mul_of_nonneg_left hpb hCB0)
  refine (norm_le_of_sub hfb' hDg).trans ?_
  rw [pow_one]
  have hLTs' : 0 ≤ (1 + Real.log t) * Ts := by positivity
  calc CB * (2 ^ 30 * 4 * (1 + Real.log t) * Ts) + C₅ * (1 + Real.log t) * Ts =
      (CB * 2 ^ 30 * 4 + C₅) * ((1 + Real.log t) * Ts) := by ring
    _ ≤ C * ((1 + Real.log t) * Ts) := mul_le_mul_of_nonneg_right (le_max_right _ _) hLTs'
    _ = _ := by ring

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
