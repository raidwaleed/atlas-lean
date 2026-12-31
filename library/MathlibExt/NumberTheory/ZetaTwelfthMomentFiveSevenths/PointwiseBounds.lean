/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.Blocks
import MathlibExt.NumberTheory.GcdSumMoments.High.LogFourthDerivative
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.Chain
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.Abel
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pointwise bounds for the dyadic blocks

For natural `M ≥ 1` and `B ≤ 2M`, and `t ≥ 1` with `t^(3/8) ≤ 4M` and `M ≤ 16 t^(7/18)`, the
exponent pair `(1/11, 3/4)` bounds the alternating sum of `n^(-it)` over `M ≤ n < B` by
`C t^(1/11) M^(29/44) (1 + log t)^k`. For every `ε > 0`, summation by parts with the smooth weight
then gives `|block (5/7) M t| ≤ C U^(1/8 + ε) M^(-1/7)` for `U ≥ 2`, `1 ≤ M ≤ 2 U^(7/18)` and
`U/2 - 1 ≤ t ≤ U + 1`, from bounds for the alternating sums over `a ≤ n < b` with `M ≤ a ≤ 4M`
and `b ≤ 2a`: for `U < 64` the trivial bound; otherwise the trivial bound for `a < t^(1/4)`, the
fourth derivative estimate `norm_sum_alternating_log_sq` for `t^(1/4) ≤ a < t^(3/8)`, and the
exponent pair for `a ≥ t^(3/8)`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex
open MetaMathlibExt.ZetaTwelfthMoment (cutoff)
open scoped ContDiff ComplexConjugate

/- The exponent pair `(1/11, 3/4)` for the alternating logarithmic phase, with a logarithmic
loss, for natural `M ≥ 1`, `B ≤ 2M` and `t ≥ 1` with `t^(3/8) ≤ 4M`, `M ≤ 16 t^(7/18)`. -/
public theorem norm_sum_alternating_exponentPair :
    ∃ C : ℝ, ∃ k : ℕ, ∀ {M B : ℕ}, 1 ≤ M → B ≤ 2 * M → ∀ {t : ℝ}, 1 ≤ t →
      t ^ (3 / 8 : ℝ) ≤ 4 * M → (M : ℝ) ≤ 16 * t ^ (7 / 18 : ℝ) →
      ‖∑ n ∈ Ico M B, (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t)‖ ≤
        C * t ^ (1 / 11 : ℝ) * (M : ℝ) ^ (29 / 44 : ℝ) * (1 + Real.log t) ^ k :=
  norm_sum_alternating_exponentPair_of_chain

private lemma norm_alt_term (t : ℝ) (n : ℕ) :
    ‖(-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t)‖ = 1 := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    show (-(Real.log n : ℂ) * I * t : ℂ) = ((-(Real.log n) * t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_sum_alt_le_card (t : ℝ) (a b : ℕ) :
    ‖∑ n ∈ Ico a b, (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t)‖ ≤ ((b - a : ℕ) : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_alt_term, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, le_refl]

/- For `x ≥ 1`, `k ∈ ℕ` and `δ > 0`, `(1 + log x)^k` is at most a constant times `x^δ`. -/
private lemma one_add_log_pow_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ k ≤ C * x ^ δ := by
  set η : ℝ := δ / (k + 1) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨(1 + 1 / η) ^ k, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxη : 1 ≤ x ^ η := Real.one_le_rpow hx hη0.le
  have hl : 1 + Real.log x ≤ (1 + 1 / η) * x ^ η := by
    have := Real.log_le_rpow_div hx0.le hη0
    rw [div_eq_mul_one_div, mul_comm] at this
    nlinarith
  have hl0 : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  calc (1 + Real.log x) ^ k ≤ ((1 + 1 / η) * x ^ η) ^ k := pow_le_pow_left₀ hl0 hl k
    _ = (1 + 1 / η) ^ k * x ^ (η * k) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ η), ← Real.rpow_mul hx0.le]
    _ ≤ (1 + 1 / η) ^ k * x ^ δ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (by positivity)
        rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

/- Long sums `t^(3/8) ≤ a`: the exponent pair. -/
private lemma case_pair {ε C₀ Cl U t : ℝ} {k : ℕ} (hε : 0 < ε)
    (hK4 : ∀ {M B : ℕ}, 1 ≤ M → B ≤ 2 * M → ∀ {t : ℝ}, 1 ≤ t →
      t ^ (3 / 8 : ℝ) ≤ 4 * M → (M : ℝ) ≤ 16 * t ^ (7 / 18 : ℝ) →
      ‖∑ n ∈ Ico M B, (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t)‖ ≤
        C₀ * t ^ (1 / 11 : ℝ) * (M : ℝ) ^ (29 / 44 : ℝ) * (1 + Real.log t) ^ k)
    (hlog : ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ k ≤ Cl * x ^ ε)
    (hU1 : 1 ≤ U) (ht1 : U / 4 ≤ t) (ht2 : t ≤ 2 * U) (ht1' : 1 ≤ t) {a b : ℕ} (ha1 : 1 ≤ a)
    (hba : b ≤ 2 * a) (h8 : t ^ 3 ≤ (a : ℝ) ^ 8) (haU : (a : ℝ) ≤ 8 * U ^ (7 / 18 : ℝ)) :
    ‖∑ n ∈ Ico a b, (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t)‖ ≤
      max C₀ 0 * 2 ^ (1 / 11 : ℝ) * 8 ^ (27 / 308 : ℝ) * Cl * 2 ^ ε * U ^ (1 / 8 + ε) *
        (a : ℝ) ^ (4 / 7 : ℝ) := by
  have hUpos : 0 < U := by linarith
  have htpos : 0 < t := by linarith
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hta : t ^ (3 / 8 : ℝ) ≤ a := by
    have e1 : t ^ (3 / 8 : ℝ) = (t ^ 3) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; norm_num
    have e2 : (a : ℝ) = ((a : ℝ) ^ 8) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hapos.le]; norm_num
    rw [e1, e2]; exact Real.rpow_le_rpow (by positivity) h8 (by norm_num)
  have h716 : (a : ℝ) ≤ 16 * t ^ (7 / 18 : ℝ) := by
    have h1 : (U / 4) ^ (7 / 18 : ℝ) ≤ t ^ (7 / 18 : ℝ) :=
      Real.rpow_le_rpow (by positivity) ht1 (by norm_num)
    have h2 : (U / 4) ^ (7 / 18 : ℝ) = U ^ (7 / 18 : ℝ) / 4 ^ (7 / 18 : ℝ) :=
      Real.div_rpow hUpos.le (by norm_num) _
    have h3 : (4 : ℝ) ^ (7 / 18 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      conv_rhs => rw [← Real.rpow_one 2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : U ^ (7 / 18 : ℝ) / 2 ≤ U ^ (7 / 18 : ℝ) / 4 ^ (7 / 18 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h3
    linarith
  have hK := hK4 ha1 hba ht1' (by linarith) h716
  have hl := hlog t ht1'
  set S := ‖∑ n ∈ Ico a b, (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t)‖
  have ha29 : (a : ℝ) ^ (29 / 44 : ℝ) = (a : ℝ) ^ (27 / 308 : ℝ) * (a : ℝ) ^ (4 / 7 : ℝ) := by
    rw [← Real.rpow_add hapos]; norm_num
  have ha27 : (a : ℝ) ^ (27 / 308 : ℝ) ≤ 8 ^ (27 / 308 : ℝ) * U ^ (3 / 88 : ℝ) := by
    have h1 := Real.rpow_le_rpow hapos.le haU (show (0 : ℝ) ≤ 27 / 308 by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hUpos.le] at h1
    norm_num at h1 ⊢
    exact h1
  have ht11 : t ^ (1 / 11 : ℝ) * t ^ ε ≤ 2 ^ (1 / 11 : ℝ) * 2 ^ ε * (U ^ (1 / 11 : ℝ) * U ^ ε) := by
    rw [← Real.rpow_add htpos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add hUpos, ← Real.mul_rpow (by norm_num) hUpos.le]
    exact Real.rpow_le_rpow htpos.le ht2 (by positivity)
  have hUU : U ^ (1 / 11 : ℝ) * U ^ ε * U ^ (3 / 88 : ℝ) = U ^ (1 / 8 + ε) := by
    rw [← Real.rpow_add hUpos, ← Real.rpow_add hUpos]; ring_nf
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hCl0 : 0 ≤ Cl := by
    have := hlog 1 le_rfl
    simp at this
    nlinarith [this]
  calc S ≤ C₀ * t ^ (1 / 11 : ℝ) * (a : ℝ) ^ (29 / 44 : ℝ) * (1 + Real.log t) ^ k := hK
    _ ≤ max C₀ 0 * t ^ (1 / 11 : ℝ) * (a : ℝ) ^ (29 / 44 : ℝ) * (Cl * t ^ ε) := by
        have hlog0 : 0 ≤ (1 + Real.log t) ^ k := pow_nonneg (by linarith [Real.log_nonneg ht1']) _
        calc C₀ * t ^ (1 / 11 : ℝ) * (a : ℝ) ^ (29 / 44 : ℝ) * (1 + Real.log t) ^ k
            ≤ max C₀ 0 * t ^ (1 / 11 : ℝ) * (a : ℝ) ^ (29 / 44 : ℝ) * (1 + Real.log t) ^ k := by
              gcongr; exact le_max_left _ _
          _ ≤ max C₀ 0 * t ^ (1 / 11 : ℝ) * (a : ℝ) ^ (29 / 44 : ℝ) * (Cl * t ^ ε) := by
              gcongr
    _ = max C₀ 0 * Cl * (t ^ (1 / 11 : ℝ) * t ^ ε) * (a : ℝ) ^ (27 / 308 : ℝ) *
          (a : ℝ) ^ (4 / 7 : ℝ) := by rw [ha29]; ring
    _ ≤ max C₀ 0 * Cl * (2 ^ (1 / 11 : ℝ) * 2 ^ ε * (U ^ (1 / 11 : ℝ) * U ^ ε)) *
          (8 ^ (27 / 308 : ℝ) * U ^ (3 / 88 : ℝ)) * (a : ℝ) ^ (4 / 7 : ℝ) := by
        gcongr
    _ = max C₀ 0 * 2 ^ (1 / 11 : ℝ) * 8 ^ (27 / 308 : ℝ) * Cl * 2 ^ ε *
          (U ^ (1 / 11 : ℝ) * U ^ ε * U ^ (3 / 88 : ℝ)) * (a : ℝ) ^ (4 / 7 : ℝ) := by ring
    _ = _ := by rw [hUU]

/- Middle sums `t^(1/4) ≤ a < t^(3/8)`: the fourth derivative estimate. -/
private lemma case_fourth {ε Cl' U t : ℝ} (hε : 0 < ε)
    (hlog' : ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ 1 ≤ Cl' * x ^ (2 * ε)) (hCl' : 0 < Cl')
    (hU1 : 1 ≤ U) (ht1' : 1 ≤ t) (ht2 : t ≤ 2 * U) {a b : ℕ} (ha1 : 1 ≤ a) (hba : b ≤ 2 * a)
    (h4 : t ≤ (a : ℝ) ^ 4) (h8 : (a : ℝ) ^ 8 < t ^ 3) :
    ‖∑ n ∈ Ico a b, (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t)‖ ≤
      400 * (Cl' + 1) * 2 ^ (1 / 8 + ε) * U ^ (1 / 8 + ε) * (a : ℝ) ^ (4 / 7 : ℝ) := by
  have htpos : 0 < t := by linarith
  have hUpos : 0 < U := by linarith
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  set S := ‖∑ n ∈ Ico a b, (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t)‖ with hS
  set Q : ℝ := ((a : ℝ) ^ 4 / t) ^ (1 / 7 : ℝ) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow ((one_le_div htpos).mpr h4) (by norm_num)
  have hQpos : 0 < Q := by linarith
  have ha4 : ((a : ℝ) ^ 4) ^ (1 / 7 : ℝ) = (a : ℝ) ^ (4 / 7 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hapos.le]; norm_num
  have hQeq : Q = (a : ℝ) ^ (4 / 7 : ℝ) / t ^ (1 / 7 : ℝ) := by
    rw [hQ, Real.div_rpow (by positivity) htpos.le, ha4]
  have hQa : Q ≤ a := by
    have hb : (a : ℝ) ^ 4 / t ≤ (a : ℝ) ^ 7 := by
      rw [div_le_iff₀ htpos]
      have : (a : ℝ) ^ 4 ≤ (a : ℝ) ^ 7 := pow_le_pow_right₀ ha1r (by norm_num)
      nlinarith [pow_pos hapos 7]
    calc Q ≤ ((a : ℝ) ^ 7) ^ (1 / 7 : ℝ) := Real.rpow_le_rpow (by positivity) hb (by norm_num)
      _ = a := by rw [← Real.rpow_natCast, ← Real.rpow_mul hapos.le]; norm_num
  have hQ7 : t * Q ^ 7 ≤ (a : ℝ) ^ 4 := by
    have : Q ^ 7 = (a : ℝ) ^ 4 / t := by
      rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [this, mul_div_cancel₀ _ htpos.ne']
  have hat' : (a : ℝ) ≤ t := by
    by_contra hc
    have hc' : t < a := lt_of_not_ge hc
    have h1 : t ^ 3 ≤ t ^ 8 := pow_le_pow_right₀ ht1' (by norm_num)
    have h2 : t ^ 8 < (a : ℝ) ^ 8 := pow_lt_pow_left₀ hc' htpos.le (by norm_num)
    linarith
  have hls := norm_sum_alternating_log_sq ha1 hba htpos (by linarith) hQ1 hQa hQ7
  have hls' : S ^ 2 * Q ≤ 160000 * (a : ℝ) ^ 2 * (1 + Real.log a) := hls
  -- Step A
  set Y : ℝ := (a : ℝ) ^ (4 / 7 : ℝ) with hY
  have hYpos : 0 < Y := by positivity
  have h7pos : 0 < t ^ (1 / 7 : ℝ) := by positivity
  have ha2 : (a : ℝ) ^ 2 = (a : ℝ) ^ (10 / 7 : ℝ) * Y := by
    rw [hY, ← Real.rpow_add hapos, show (10 / 7 : ℝ) + 4 / 7 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hA : S ^ 2 ≤ 160000 * (a : ℝ) ^ (10 / 7 : ℝ) * (1 + Real.log a) * t ^ (1 / 7 : ℝ) := by
    have h1 : S ^ 2 * Q * t ^ (1 / 7 : ℝ) ≤
        160000 * (a : ℝ) ^ 2 * (1 + Real.log a) * t ^ (1 / 7 : ℝ) :=
      mul_le_mul_of_nonneg_right hls' h7pos.le
    have h2 : S ^ 2 * Q * t ^ (1 / 7 : ℝ) = S ^ 2 * Y := by
      rw [hQeq, mul_assoc, div_mul_cancel₀ _ h7pos.ne']
    rw [h2, ha2] at h1
    have h3 : S ^ 2 * Y ≤
        (160000 * (a : ℝ) ^ (10 / 7 : ℝ) * (1 + Real.log a) * t ^ (1 / 7 : ℝ)) * Y := by
      linarith
    exact le_of_mul_le_mul_right h3 hYpos
  -- Step B
  set X : ℝ := U ^ (1 / 8 + ε) with hX
  set W : ℝ := (2 : ℝ) ^ (1 / 8 + ε) with hW
  have hX2 : X ^ 2 = U ^ (1 / 4 + 2 * ε) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hUpos.le]; norm_num; ring_nf
  have hW2 : W ^ 2 = (2 : ℝ) ^ (1 / 4 + 2 * ε) := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num; ring_nf
  have hY2 : (a : ℝ) ^ (10 / 7 : ℝ) = Y ^ 2 * (a : ℝ) ^ (2 / 7 : ℝ) := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul hapos.le, ← Real.rpow_add hapos]; norm_num
  have ha27 : (a : ℝ) ^ (2 / 7 : ℝ) ≤ t ^ (3 / 28 : ℝ) := by
    have e1 : (a : ℝ) ^ (2 / 7 : ℝ) = ((a : ℝ) ^ 8) ^ (1 / 28 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hapos.le]; norm_num
    have e2 : t ^ (3 / 28 : ℝ) = (t ^ 3) ^ (1 / 28 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; norm_num
    rw [e1, e2]; exact Real.rpow_le_rpow (by positivity) h8.le (by norm_num)
  have hloga : 1 + Real.log a ≤ Cl' * t ^ (2 * ε) := by
    have h1 := hlog' t ht1'
    rw [pow_one] at h1
    have : Real.log a ≤ Real.log t := Real.log_le_log hapos hat'
    linarith
  have htt : t ^ (3 / 28 : ℝ) * t ^ (2 * ε) * t ^ (1 / 7 : ℝ) ≤ W ^ 2 * X ^ 2 := by
    rw [hW2, hX2, ← Real.rpow_add htpos, ← Real.rpow_add htpos,
      ← Real.mul_rpow (by norm_num) hUpos.le]
    have e : (3 / 28 : ℝ) + 2 * ε + 1 / 7 = 1 / 4 + 2 * ε := by ring
    rw [e]
    exact Real.rpow_le_rpow htpos.le ht2 (by positivity)
  have hB : (a : ℝ) ^ (10 / 7 : ℝ) * (1 + Real.log a) * t ^ (1 / 7 : ℝ) ≤
      Cl' * (W ^ 2 * X ^ 2) * Y ^ 2 := by
    rw [hY2]
    have hlog0 : 0 ≤ 1 + Real.log a := by linarith [Real.log_nonneg ha1r]
    calc Y ^ 2 * (a : ℝ) ^ (2 / 7 : ℝ) * (1 + Real.log a) * t ^ (1 / 7 : ℝ)
        ≤ Y ^ 2 * t ^ (3 / 28 : ℝ) * (Cl' * t ^ (2 * ε)) * t ^ (1 / 7 : ℝ) := by gcongr
      _ = Cl' * (t ^ (3 / 28 : ℝ) * t ^ (2 * ε) * t ^ (1 / 7 : ℝ)) * Y ^ 2 := by ring
      _ ≤ Cl' * (W ^ 2 * X ^ 2) * Y ^ 2 := by gcongr
  -- Step C
  have hC : S ^ 2 ≤ (400 * (Cl' + 1) * W * X * Y) ^ 2 := by
    have hsq : (400 * (Cl' + 1) * W * X * Y) ^ 2 =
        160000 * (Cl' + 1) ^ 2 * (W ^ 2 * X ^ 2) * Y ^ 2 := by ring
    rw [hsq]
    have hCl : Cl' ≤ (Cl' + 1) ^ 2 := by nlinarith
    have hpos : 0 ≤ (W ^ 2 * X ^ 2) * Y ^ 2 := by positivity
    calc S ^ 2 ≤ 160000 * (a : ℝ) ^ (10 / 7 : ℝ) * (1 + Real.log a) * t ^ (1 / 7 : ℝ) := hA
      _ = 160000 * ((a : ℝ) ^ (10 / 7 : ℝ) * (1 + Real.log a) * t ^ (1 / 7 : ℝ)) := by ring
      _ ≤ 160000 * (Cl' * (W ^ 2 * X ^ 2) * Y ^ 2) := by gcongr
      _ = 160000 * Cl' * ((W ^ 2 * X ^ 2) * Y ^ 2) := by ring
      _ ≤ 160000 * (Cl' + 1) ^ 2 * ((W ^ 2 * X ^ 2) * Y ^ 2) := by gcongr
      _ = 160000 * (Cl' + 1) ^ 2 * (W ^ 2 * X ^ 2) * Y ^ 2 := by ring
  have hS0 : 0 ≤ S := norm_nonneg _
  have hR0 : 0 ≤ 400 * (Cl' + 1) * W * X * Y := by positivity
  exact (pow_le_pow_iff_left₀ hS0 hR0 (by norm_num : (2 : ℕ) ≠ 0)).mp hC

/- For `ε > 0`, `U ≥ 2`, `1 ≤ M ≤ 2 U^(7/18)` and `U/2 - 1 ≤ t ≤ U + 1`: a bound
`C U^(1/8 + ε) M^(4/7)` for the alternating sums on `[a, b)`, `b ≤ 2a`, with `M ≤ a ≤ 4M`. -/
private theorem norm_sum_alt_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : ℝ}, 2 ≤ U → ∀ {M : ℝ}, 1 ≤ M → M ≤ 2 * U ^ (7 / 18 : ℝ) →
      ∀ t ∈ Set.Icc (U / 2 - 1) (U + 1), ∀ {a b : ℕ}, M ≤ a → (a : ℝ) ≤ 4 * M → b ≤ 2 * a →
        ‖∑ n ∈ Ico a b, (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t)‖ ≤
          C * U ^ (1 / 8 + ε) * M ^ (4 / 7 : ℝ) := by
  obtain ⟨C₀, k, hK4⟩ := norm_sum_alternating_exponentPair
  obtain ⟨Cl, hCl, hlog⟩ := one_add_log_pow_le k hε
  obtain ⟨Cl', hCl', hlog'⟩ := one_add_log_pow_le 1 (show 0 < 2 * ε by positivity)
  set Ca : ℝ := 4 * (8 * (64 : ℝ) ^ (7 / 18 : ℝ)) ^ (3 / 7 : ℝ) with hCa
  set Cc : ℝ := 400 * (Cl' + 1) * 2 ^ (1 / 8 + ε) with hCc
  set Cd : ℝ := max C₀ 0 * 2 ^ (1 / 11 : ℝ) * 8 ^ (27 / 308 : ℝ) * Cl * 2 ^ ε with hCd
  set C' : ℝ := 2 + Cc + Cd with hC'
  refine ⟨Ca + 4 ^ (4 / 7 : ℝ) * C', by positivity, ?_⟩
  intro U hU M hM1 hM2 t ht a b haM haM' hba
  have hUpos : 0 < U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hMpos : 0 < M := by linarith
  have ha1 : (1 : ℝ) ≤ a := hM1.trans haM
  have ha1' : 1 ≤ a := by exact_mod_cast ha1
  have hapos : (0 : ℝ) < a := by linarith
  set S := ‖∑ n ∈ Ico a b, (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t)‖ with hS
  have hcard : S ≤ a := by
    refine (norm_sum_alt_le_card t a b).trans ?_
    have : b - a ≤ a := by omega
    exact_mod_cast this
  have hUe : 1 ≤ U ^ (1 / 8 + ε) := Real.one_le_rpow hU1 (by positivity)
  have hM47 : 0 ≤ M ^ (4 / 7 : ℝ) := by positivity
  -- conversion from `a ^ (4/7)` to `M ^ (4/7)`
  have ha47 : (a : ℝ) ^ (4 / 7 : ℝ) ≤ 4 ^ (4 / 7 : ℝ) * M ^ (4 / 7 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hMpos.le]
    exact Real.rpow_le_rpow hapos.le haM' (by norm_num)
  have hsplit : (a : ℝ) = (a : ℝ) ^ (3 / 7 : ℝ) * (a : ℝ) ^ (4 / 7 : ℝ) := by
    rw [← Real.rpow_add hapos]; norm_num
  by_cases hU64 : U < 64
  · -- small heights: the trivial bound
    have h1 : (a : ℝ) ^ (3 / 7 : ℝ) ≤ (8 * (64 : ℝ) ^ (7 / 18 : ℝ)) ^ (3 / 7 : ℝ) := by
      refine Real.rpow_le_rpow hapos.le ?_ (by norm_num)
      have h64 : U ^ (7 / 18 : ℝ) ≤ (64 : ℝ) ^ (7 / 18 : ℝ) :=
        Real.rpow_le_rpow hUpos.le hU64.le (by norm_num)
      linarith
    have hX : 0 ≤ (8 * (64 : ℝ) ^ (7 / 18 : ℝ)) ^ (3 / 7 : ℝ) := by positivity
    have h4 : (4 : ℝ) ^ (4 / 7 : ℝ) ≤ 4 := by
      conv_rhs => rw [← Real.rpow_one 4]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (a : ℝ) ≤ Ca * M ^ (4 / 7 : ℝ) := by
      calc (a : ℝ) = (a : ℝ) ^ (3 / 7 : ℝ) * (a : ℝ) ^ (4 / 7 : ℝ) := hsplit
        _ ≤ (8 * (64 : ℝ) ^ (7 / 18 : ℝ)) ^ (3 / 7 : ℝ) * (4 ^ (4 / 7 : ℝ) * M ^ (4 / 7 : ℝ)) :=
            mul_le_mul h1 ha47 (by positivity) hX
        _ = ((4 : ℝ) ^ (4 / 7 : ℝ) * (8 * (64 : ℝ) ^ (7 / 18 : ℝ)) ^ (3 / 7 : ℝ)) *
            M ^ (4 / 7 : ℝ) := by ring
        _ ≤ Ca * M ^ (4 / 7 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hM47
            rw [hCa]
            exact mul_le_mul_of_nonneg_right h4 hX
    have hCa0 : 0 ≤ Ca := by positivity
    have hC'0 : 0 ≤ (4 : ℝ) ^ (4 / 7 : ℝ) * C' := by positivity
    calc S ≤ a := hcard
      _ ≤ Ca * M ^ (4 / 7 : ℝ) := h2
      _ ≤ (Ca + 4 ^ (4 / 7 : ℝ) * C') * U ^ (1 / 8 + ε) * M ^ (4 / 7 : ℝ) := by
          have h3 : Ca ≤ (Ca + 4 ^ (4 / 7 : ℝ) * C') * U ^ (1 / 8 + ε) :=
            (le_add_of_nonneg_right hC'0).trans (le_mul_of_one_le_right (by positivity) hUe)
          exact mul_le_mul_of_nonneg_right h3 hM47
  · replace hU64 : 64 ≤ U := le_of_not_gt hU64
    have ht1 : U / 4 ≤ t := by linarith [ht.1]
    have ht2 : t ≤ 2 * U := by linarith [ht.2]
    have htpos : 0 < t := by linarith
    have ht1' : 1 ≤ t := by linarith
    -- main claim: `S ≤ C' U^(1/8+ε) a^(4/7)`
    have ha47pos : 0 ≤ (a : ℝ) ^ (4 / 7 : ℝ) := by positivity
    have hUe0 : 0 ≤ U ^ (1 / 8 + ε) := by positivity
    have hCc0 : 0 ≤ Cc := by positivity
    have hCd0 : 0 ≤ Cd := by positivity
    have hmain : S ≤ C' * U ^ (1 / 8 + ε) * (a : ℝ) ^ (4 / 7 : ℝ) := by
      rcases lt_or_ge ((a : ℝ) ^ 4) t with h4 | h4
      · -- (i) short sums: the trivial bound
        have h1 : (a : ℝ) ^ (3 / 7 : ℝ) ≤ t ^ (3 / 28 : ℝ) := by
          have : (a : ℝ) ^ (3 / 7 : ℝ) = ((a : ℝ) ^ 4) ^ (3 / 28 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hapos.le]; norm_num
          rw [this]; exact Real.rpow_le_rpow (by positivity) h4.le (by norm_num)
        have h2 : t ^ (3 / 28 : ℝ) ≤ 2 * U ^ (1 / 8 + ε) := by
          calc t ^ (3 / 28 : ℝ) ≤ (2 * U) ^ (3 / 28 : ℝ) :=
                Real.rpow_le_rpow htpos.le ht2 (by norm_num)
            _ = 2 ^ (3 / 28 : ℝ) * U ^ (3 / 28 : ℝ) := Real.mul_rpow (by norm_num) hUpos.le
            _ ≤ 2 * U ^ (1 / 8 + ε) := by
                apply mul_le_mul _ _ (by positivity) (by norm_num)
                · conv_rhs => rw [← Real.rpow_one 2]
                  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                · exact Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
        calc S ≤ a := hcard
          _ = (a : ℝ) ^ (3 / 7 : ℝ) * (a : ℝ) ^ (4 / 7 : ℝ) := hsplit
          _ ≤ (2 * U ^ (1 / 8 + ε)) * (a : ℝ) ^ (4 / 7 : ℝ) :=
              mul_le_mul_of_nonneg_right (h1.trans h2) ha47pos
          _ ≤ C' * U ^ (1 / 8 + ε) * (a : ℝ) ^ (4 / 7 : ℝ) := by
              rw [hC']; gcongr; linarith
      rcases lt_or_ge ((a : ℝ) ^ 8) (t ^ 3) with h8 | h8
      · -- (ii) the fourth derivative estimate
        refine (case_fourth hε hlog' hCl' hU1 ht1' ht2 ha1' hba h4 h8).trans ?_
        gcongr
        rw [hC']; linarith
      · -- (iii) the exponent pair
        have haU : (a : ℝ) ≤ 8 * U ^ (7 / 18 : ℝ) := by linarith
        refine (case_pair hε hK4 hlog hU1 ht1 ht2 ht1' ha1' hba h8 haU).trans ?_
        gcongr
        rw [hC']; linarith
    calc S ≤ C' * U ^ (1 / 8 + ε) * (a : ℝ) ^ (4 / 7 : ℝ) := hmain
      _ ≤ C' * U ^ (1 / 8 + ε) * (4 ^ (4 / 7 : ℝ) * M ^ (4 / 7 : ℝ)) :=
          mul_le_mul_of_nonneg_left ha47 (by positivity)
      _ = (4 ^ (4 / 7 : ℝ) * C') * U ^ (1 / 8 + ε) * M ^ (4 / 7 : ℝ) := by ring
      _ ≤ (Ca + 4 ^ (4 / 7 : ℝ) * C') * U ^ (1 / 8 + ε) * M ^ (4 / 7 : ℝ) := by
          have : 0 ≤ Ca := by positivity
          gcongr
          linarith

/- The cutoff is Lipschitz. -/
private lemma cutoff_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |cutoff x - cutoff y| ≤ L * |x - y| :=
    by
  have hd : ContDiff ℝ ∞ ⇑cutoff := cutoff.contDiff
  obtain ⟨K, h⟩ := cutoff.hasCompactSupport.deriv.exists_bound_of_continuous
    (hd.continuous_deriv (by simp))
  refine ⟨K, (norm_nonneg _).trans (h 0), fun x y => ?_⟩
  have hb := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hd.differentiable (by simp) x) (fun x _ ↦ h x) (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hb

/- Pointwise bound for the blocks at real part `5/7`, for `ε > 0`, `U ≥ 2`,
`1 ≤ M ≤ 2 U^(7/18)` and `U/2 - 1 ≤ t ≤ U + 1`. -/
public theorem norm_block_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ {U : ℝ}, 2 ≤ U → ∀ {M : ℝ}, 1 ≤ M → M ≤ 2 * U ^ (7 / 18 : ℝ) →
      ∀ t ∈ Set.Icc (U / 2 - 1) (U + 1),
        ‖block (5 / 7) M t‖ ≤ C * U ^ (1 / 8 + ε) * M ^ (-(1 / 7) : ℝ) := by
  obtain ⟨Cp, hCp, hps⟩ := norm_sum_alt_bound hε
  obtain ⟨Lc, hLc, hlip⟩ := cutoff_lipschitz
  refine ⟨(6 * Lc + 2) * (2 * Cp), fun {U} hU {M} hM1 hM2 t ht => ?_⟩
  have hMpos : 0 < M := by linarith
  set u : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * cexp (-(Real.log n : ℂ) * I * t) with hu
  set w : ℕ → ℝ := fun n => cutoff (n / (2 * M)) - cutoff (n / M) with hw
  set φ : ℕ → ℝ := fun n => w n * (n : ℝ) ^ (-(5 / 7 : ℝ)) with hφ
  set L : ℕ := ⌊4 * M⌋₊ with hL
  set m₀ : ℕ := ⌊M⌋₊ + 1 with hm₀
  have hm₀M : M < m₀ := by rw [hm₀]; push_cast; exact Nat.lt_floor_add_one M
  have hm₀M' : (m₀ : ℝ) ≤ M + 1 := by
    rw [hm₀]; push_cast; linarith [Nat.floor_le hMpos.le]
  have hm₀1 : 1 ≤ m₀ := by rw [hm₀]; omega
  have hLm : m₀ ≤ L + 1 := by
    have : (m₀ : ℝ) ≤ L + 1 := by
      rw [hL]
      have := Nat.lt_floor_add_one (4 * M)
      linarith
    exact_mod_cast this
  have hL4 : (L : ℝ) ≤ 4 * M := Nat.floor_le (by positivity)
  have h4m : L + 1 ≤ 4 * m₀ := by
    have : (L : ℝ) < 4 * m₀ := by linarith
    have : L < 4 * m₀ := by exact_mod_cast this
    omega
  -- the block as a conjugate sum
  have hconj : block (5 / 7) M t = conj (∑ n ∈ Icc 1 L, (φ n : ℂ) * u n) := by
    rw [block, map_sum]
    refine sum_congr rfl fun n _ => ?_
    have he : conj (cexp (-(Real.log n : ℂ) * I * t)) = cexp (↑(t * Real.log n) * I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    simp only [hφ, hw, hu]
    rw [map_mul, map_mul, Complex.conj_ofReal, map_pow, map_neg, map_one, he]
    ring
  -- restrict to `n ≥ m₀` and reindex
  have hshift : ∑ n ∈ Icc 1 L, (φ n : ℂ) * u n =
      ∑ j ∈ range (L + 1 - m₀), (φ (m₀ + j) : ℂ) * u (m₀ + j) := by
    rw [← Finset.sum_Ico_eq_sum_range (fun k => (φ k : ℂ) * u k), ← Finset.Ico_add_one_right_eq_Icc]
    symm
    refine Finset.sum_subset (Finset.Ico_subset_Ico_left hm₀1) fun n hn hn' => ?_
    have hnm : (n : ℝ) ≤ M := by
      rw [Finset.mem_Ico] at hn hn'
      have : n < m₀ := by omega
      have : n ≤ ⌊M⌋₊ := by omega
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le hMpos.le)
    have hw0 : w n = 0 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp only [hw]
      rw [ZetaTwelfthMoment.cutoff_one, ZetaTwelfthMoment.cutoff_one, sub_self]
      · rw [abs_of_nonneg (by positivity), div_le_one hMpos]; exact hnm
      · rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
    simp [hφ, hw0]
  rw [hconj, Complex.norm_conj, hshift]
  -- summation by parts
  set N := L + 1 - m₀ with hN
  have hNM : (N : ℝ) ≤ 3 * M + 1 := by
    have : N + m₀ = L + 1 := by omega
    have h' : (N : ℝ) + m₀ = L + 1 := by exact_mod_cast this
    linarith
  have hM57 : 0 < M ^ (-(5 / 7) : ℝ) := by positivity
  have hpow_le : ∀ n : ℕ, M ≤ n → (n : ℝ) ^ (-(5 / 7 : ℝ)) ≤ M ^ (-(5 / 7) : ℝ) :=
    fun n hn => Real.rpow_le_rpow_of_nonpos hMpos hn (by norm_num)
  have hw1 : ∀ n, |w n| ≤ 1 := by
    intro n
    rw [hw, abs_le]
    constructor <;> linarith [cutoff.nonneg (x := (n : ℝ) / (2 * M)), cutoff.le_one (x := (n : ℝ) /
        (2 * M)),
      cutoff.nonneg (x := (n : ℝ) / M), cutoff.le_one (x := (n : ℝ) / M)]
  have hR : ∀ j < N, |φ (m₀ + j)| ≤ M ^ (-(5 / 7) : ℝ) := by
    intro j _
    have hn : M ≤ ((m₀ + j : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [hφ]; simp only
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m₀ + j : ℕ) : ℝ) ^ (-(5 / 7 : ℝ)))]
    calc |w (m₀ + j)| * ((m₀ + j : ℕ) : ℝ) ^ (-(5 / 7 : ℝ))
        ≤ 1 * M ^ (-(5 / 7) : ℝ) := mul_le_mul (hw1 _) (hpow_le _ hn) (by positivity) zero_le_one
      _ = M ^ (-(5 / 7) : ℝ) := one_mul _
  have hV : ∑ j ∈ range (N - 1), |φ (m₀ + (j + 1)) - φ (m₀ + j)| ≤
      (6 * Lc + 1) * M ^ (-(5 / 7) : ℝ) := by
    set r : ℕ → ℝ := fun n => (n : ℝ) ^ (-(5 / 7 : ℝ)) with hr
    have hr_anti : ∀ n : ℕ, 1 ≤ n → r (n + 1) ≤ r n := fun n hn =>
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) (by push_cast; linarith) (by norm_num)
    have hwd : ∀ n : ℕ, |w (n + 1) - w n| ≤ 3 * Lc / (2 * M) := by
      intro n
      have h1 := hlip ((n + 1 : ℕ) / (2 * M)) (n / (2 * M))
      have h2 := hlip ((n + 1 : ℕ) / M) (n / M)
      have e1 : |((n + 1 : ℕ) : ℝ) / (2 * M) - n / (2 * M)| = 1 / (2 * M) := by
        push_cast; rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
      have e2 : |((n + 1 : ℕ) : ℝ) / M - n / M| = 1 / M := by
        push_cast; rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
      rw [e1] at h1; rw [e2] at h2
      have : w (n + 1) - w n = (cutoff (((n + 1 : ℕ) : ℝ) / (2 * M)) - cutoff (n / (2 * M))) -
          (cutoff (((n + 1 : ℕ) : ℝ) / M) - cutoff (n / M)) := by simp only [hw]; ring
      rw [this]
      calc |(cutoff (((n + 1 : ℕ) : ℝ) / (2 * M)) - cutoff (n / (2 * M))) -
            (cutoff (((n + 1 : ℕ) : ℝ) / M) - cutoff (n / M))|
          ≤ |cutoff (((n + 1 : ℕ) : ℝ) / (2 * M)) - cutoff (n / (2 * M))| +
            |cutoff (((n + 1 : ℕ) : ℝ) / M) - cutoff (n / M)| := abs_sub _ _
        _ ≤ Lc * (1 / (2 * M)) + Lc * (1 / M) := add_le_add h1 h2
        _ = 3 * Lc / (2 * M) := by field_simp; ring
    have hterm : ∀ j : ℕ, |φ (m₀ + (j + 1)) - φ (m₀ + j)| ≤
        3 * Lc / (2 * M) * M ^ (-(5 / 7) : ℝ) + (r (m₀ + j) - r (m₀ + j + 1)) := by
      intro j
      set n := m₀ + j with hn
      have hn1 : 1 ≤ n := by omega
      have hnM : M ≤ ((n + 1 : ℕ) : ℝ) := by
        rw [hn]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hrn1 : r (n + 1) ≤ M ^ (-(5 / 7) : ℝ) := hpow_le _ hnM
      have hr0 : 0 ≤ r (n + 1) := by simp only [hr]; positivity
      have hφe : φ (n + 1) - φ n = (w (n + 1) - w n) * r (n + 1) + w n * (r (n + 1) - r n) := by
        simp only [hφ, hr]; ring
      rw [show m₀ + (j + 1) = n + 1 by omega, hφe]
      calc |(w (n + 1) - w n) * r (n + 1) + w n * (r (n + 1) - r n)|
          ≤ |w (n + 1) - w n| * r (n + 1) + |w n| * |r (n + 1) - r n| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hr0]
        _ ≤ 3 * Lc / (2 * M) * M ^ (-(5 / 7) : ℝ) + 1 * (r n - r (n + 1)) := by
            apply add_le_add
            · exact mul_le_mul (hwd n) hrn1 hr0 (by positivity)
            · have hrr := hr_anti n hn1
              rw [abs_of_nonpos (show r (n + 1) - r n ≤ 0 by linarith), neg_sub]
              exact mul_le_mul_of_nonneg_right (hw1 n) (show 0 ≤ r n - r (n + 1) by linarith)
        _ = _ := by rw [one_mul]
    have htel : ∑ j ∈ range (N - 1), (r (m₀ + j) - r (m₀ + j + 1)) ≤ M ^ (-(5 / 7) : ℝ) := by
      have h := Finset.sum_range_sub' (fun j => r (m₀ + j)) (N - 1)
      simp only [← add_assoc] at h
      rw [h]
      have h0 : 0 ≤ r (m₀ + (N - 1)) := by simp only [hr]; positivity
      have h1 : r (m₀ + 0) ≤ M ^ (-(5 / 7) : ℝ) := hpow_le _ (by simpa using hm₀M.le)
      linarith
    have hcount : ((N - 1 : ℕ) : ℝ) * (3 * Lc / (2 * M)) ≤ 6 * Lc := by
      have hN1 : ((N - 1 : ℕ) : ℝ) ≤ 3 * M + 1 := (Nat.cast_le.mpr (Nat.sub_le N 1)).trans hNM
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ∑ j ∈ range (N - 1), |φ (m₀ + (j + 1)) - φ (m₀ + j)|
        ≤ ∑ j ∈ range (N - 1), (3 * Lc / (2 * M) * M ^ (-(5 / 7) : ℝ) +
            (r (m₀ + j) - r (m₀ + j + 1))) := sum_le_sum fun j _ => hterm j
      _ = ((N - 1 : ℕ) : ℝ) * (3 * Lc / (2 * M)) * M ^ (-(5 / 7) : ℝ) +
            ∑ j ∈ range (N - 1), (r (m₀ + j) - r (m₀ + j + 1)) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ 6 * Lc * M ^ (-(5 / 7) : ℝ) + M ^ (-(5 / 7) : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right hcount hM57.le) htel
      _ = (6 * Lc + 1) * M ^ (-(5 / 7) : ℝ) := by ring
  have hK : ∀ n ≤ N, ‖∑ j ∈ range n, u (m₀ + j)‖ ≤
      2 * Cp * U ^ (1 / 8 + ε) * M ^ (4 / 7 : ℝ) := by
    intro n hn
    have e := Finset.sum_Ico_eq_sum_range u m₀ (m₀ + n)
    rw [Nat.add_sub_cancel_left] at e
    rw [← e]
    have hm4 : (m₀ : ℝ) ≤ 4 * M := by linarith
    have hP : 0 ≤ Cp * U ^ (1 / 8 + ε) * M ^ (4 / 7 : ℝ) := by positivity
    by_cases h2 : m₀ + n ≤ 2 * m₀
    · refine (hps hU hM1 hM2 t ht hm₀M.le hm4 h2).trans ?_
      linarith
    · rw [← Finset.sum_Ico_consecutive u (show m₀ ≤ 2 * m₀ by omega) (show 2 * m₀ ≤ m₀ + n by
        omega)]
      refine (norm_add_le _ _).trans ?_
      have hA := hps hU hM1 hM2 t ht hm₀M.le hm4 (le_refl (2 * m₀))
      have h2M : M ≤ ((2 * m₀ : ℕ) : ℝ) := by push_cast; linarith
      have h2M' : ((2 * m₀ : ℕ) : ℝ) ≤ 4 * M := by push_cast; linarith
      have hB := hps hU hM1 hM2 t ht h2M h2M' (show m₀ + n ≤ 2 * (2 * m₀) by omega)
      linarith
  have hAbel := norm_sum_mul_le (N := N) (fun j => φ (m₀ + j)) (fun j => u (m₀ +
      j)) hM57.le hR hV hK
  refine hAbel.trans (le_of_eq ?_)
  have hMM : M ^ (-(5 / 7) : ℝ) * M ^ (4 / 7 : ℝ) = M ^ (-(1 / 7) : ℝ) := by
    rw [← Real.rpow_add hMpos]; norm_num
  calc (M ^ (-(5 / 7) : ℝ) + (6 * Lc + 1) * M ^ (-(5 / 7) : ℝ)) *
        (2 * Cp * U ^ (1 / 8 + ε) * M ^ (4 / 7 : ℝ))
      = (6 * Lc + 2) * (2 * Cp) * U ^ (1 / 8 + ε) * (M ^ (-(5 / 7) : ℝ) * M ^ (4 / 7 : ℝ)) := by
        ring
    _ = (6 * Lc + 2) * (2 * Cp) * U ^ (1 / 8 + ε) * M ^ (-(1 / 7) : ℝ) := by rw [hMM]

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
