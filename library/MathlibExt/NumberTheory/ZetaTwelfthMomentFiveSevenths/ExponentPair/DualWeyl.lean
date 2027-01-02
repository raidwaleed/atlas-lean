/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.DualSum
import MathlibExt.NumberTheory.GcdSumMoments.High.Shift

/-!
# The dual sums: the exponent pair `(1/9, 13/18)`

For `K, h > 0`, natural `M' ≥ 1` and `B' ≤ 2M'` with `h² ≤ K/(300 M')`, put `X = √(K/M')` and
`H = M'^{5/9} X^{-2/9}`, and assume `M' ≤ X`, `2 ≤ H` and `200 H ≤ M'`. Weyl differencing
(`norm_sum_Ico_sq_mul_le_correlations`) with `H₀ = ⌊H⌋`, the zero shift bounded trivially and
`norm_sum_dual_diff_le` for `1 ≤ r < H₀`, gives, for `φ = dPhi K h`,
`‖∑_{M' ≤ u < B'} e(φ(u))‖ ≪ X^{1/9} M'^{13/18} + X^{13/72} M'^{11/18} + X^{7/36} M'^{17/36} +
X^{-1/4} M' + √(M' (log (2 + M' X) + 1)) + X^{7/45} M'^{11/18}` (`norm_sum_dual_le`).
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex
open scoped Real ComplexConjugate

/- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/- The square root of a monomial. -/
private lemma sqrt_mono {X m : ℝ} (hX : 0 < X) (hm : 0 < m) (a b : ℝ) :
    Real.sqrt (mono X m 1 a b) = mono X m 1 (a / 2) (b / 2) := by
  rw [Real.sqrt_eq_rpow, mono_rpow hX hm one_pos, Real.one_rpow]
  congr 1 <;> ring

/- A shifted monomial, for `X, m > 0`, `p ≥ 0` and `1 ≤ r ≤ H = m^{5/9} X^{-2/9}`. -/
private lemma mono_r_le {X m r p q : ℝ} (hX : 0 < X) (hm : 0 < m) (hr : 1 ≤ r)
    (hrH : r ≤ m ^ (5 / 9 : ℝ) * X ^ (-(2 / 9) : ℝ)) (hp : 0 ≤ p) :
    mono (r * X) m 1 p q ≤ mono X m 1 (7 / 9 * p) (q + 5 / 9 * p) := by
  have hr0 : 0 < r := by linarith
  unfold mono
  rw [one_mul, one_mul, Real.mul_rpow hr0.le hX.le]
  have h1 : r ^ p ≤ (m ^ (5 / 9 : ℝ) * X ^ (-(2 / 9) : ℝ)) ^ p := Real.rpow_le_rpow hr0.le hrH hp
  have h2 : (m ^ (5 / 9 : ℝ) * X ^ (-(2 / 9) : ℝ)) ^ p * X ^ p * m ^ q =
      X ^ (7 / 9 * p) * m ^ (q + 5 / 9 * p) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm.le,
      ← Real.rpow_mul hX.le, Real.rpow_add hm, mul_comm (m ^ q)]
    rw [show 7 / 9 * p = -(2 / 9) * p + p by ring, Real.rpow_add hX]
    ring_nf
  calc r ^ p * X ^ p * m ^ q ≤ (m ^ (5 / 9 : ℝ) * X ^ (-(2 / 9) : ℝ)) ^ p * X ^ p * m ^ q := by
        gcongr
    _ = _ := h2

private lemma mono_r_le_neg {X m r p q : ℝ} (hX : 0 < X) (hm : 0 < m) (hr : 1 ≤ r) (hp : p ≤ 0) :
    mono (r * X) m 1 p q ≤ mono X m 1 p q := by
  have hr0 : 0 < r := by linarith
  unfold mono
  rw [one_mul, one_mul, Real.mul_rpow hr0.le hX.le]
  have : r ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr hp
  have : 0 ≤ X ^ p * m ^ q := by positivity
  calc r ^ p * X ^ p * m ^ q = r ^ p * (X ^ p * m ^ q) := by ring
    _ ≤ 1 * (X ^ p * m ^ q) := by gcongr
    _ = X ^ p * m ^ q := by ring

/- For `X, m > 0` and `1 ≤ r ≤ H = m^{5/9} X^{-2/9} ≤ m`, a bound for the right-hand side of
`norm_sum_dual_diff_le`, uniform in `r`. -/
private lemma T_le {X m r : ℝ} (hX : 0 < X) (hm : 0 < m) (hr : 1 ≤ r)
    (hrH : r ≤ m ^ (5 / 9 : ℝ) * X ^ (-(2 / 9) : ℝ)) (hHm : m ^ (5 / 9 : ℝ) * X ^ (-(2 / 9) : ℝ) ≤
        m) :
    mono (r * X) m 1 (2 / 7) (2 / 7) + mono (r * X) m 1 (13 / 28) (-(1 / 28)) +
        mono (r * X) m 1 (1 / 2) (-(1 / 3)) + mono (r * X) m 1 (-(1 / 2)) 1 +
        Real.log (2 + r * X) + 1 + mono (r * X) m 1 (2 / 5) 0 ≤
      mono X m 1 (2 / 9) (4 / 9) + mono X m 1 (13 / 36) (2 / 9) + mono X m 1 (7 / 18) (-(1 / 18)) +
        mono X m 1 (-(1 / 2)) 1 + Real.log (2 + m * X) + 1 + mono X m 1 (14 / 45) (2 / 9) := by
  have h1 := mono_r_le hX hm hr hrH (p := 2 / 7) (q := 2 / 7) (by norm_num)
  have h2 := mono_r_le hX hm hr hrH (p := 13 / 28) (q := -(1 / 28)) (by norm_num)
  have h3 := mono_r_le hX hm hr hrH (p := 1 / 2) (q := -(1 / 3)) (by norm_num)
  have h4 := mono_r_le_neg hX hm hr (p := -(1 / 2)) (q := 1) (by norm_num)
  have h7 := mono_r_le hX hm hr hrH (p := 2 / 5) (q := 0) (by norm_num)
  have e1 : mono X m 1 (7 / 9 * (2 / 7)) (2 / 7 + 5 / 9 * (2 / 7)) = mono X m 1 (2 / 9) (4 /
      9) := by
    congr 1 <;> norm_num
  have e2 : mono X m 1 (7 / 9 * (13 / 28)) (-(1 / 28) + 5 / 9 * (13 / 28)) =
      mono X m 1 (13 / 36) (2 / 9) := by congr 1 <;> norm_num
  have e3 : mono X m 1 (7 / 9 * (1 / 2)) (-(1 / 3) + 5 / 9 * (1 / 2)) =
      mono X m 1 (7 / 18) (-(1 / 18)) := by congr 1 <;> norm_num
  have e7 : mono X m 1 (7 / 9 * (2 / 5)) (0 + 5 / 9 * (2 / 5)) = mono X m 1 (14 / 45) (2 / 9) := by
    congr 1 <;> norm_num
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e7] at h7
  have hl : Real.log (2 + r * X) ≤ Real.log (2 + m * X) := by
    apply Real.log_le_log (by positivity)
    have : r ≤ m := hrH.trans hHm
    nlinarith
  linarith

/- The final arithmetic of the Weyl step. -/
private lemma weyl_final {D H₀ H M C₁ Tb A : ℝ} (hD : 0 ≤ D) (hH : 0 < H) (hH₀ : H / 2 ≤ H₀)
    (hC₁ : 0 ≤ C₁) (hT : 0 ≤ Tb) (hM : 0 < M) (hA : M ^ 2 / H = A)
    (hW : D ^ 2 * H₀ ≤ 4 * M * (M + H₀ * (C₁ * Tb))) :
    D ≤ Real.sqrt (8 * A) + Real.sqrt (4 * C₁ * (M * Tb)) := by
  have hH₀0 : 0 < H₀ := by linarith
  have h1 : D ^ 2 ≤ 8 * A + 4 * C₁ * (M * Tb) := by
    have h2 : D ^ 2 ≤ 4 * M * M / H₀ + 4 * C₁ * (M * Tb) := by
      rw [← mul_le_mul_iff_of_pos_right hH₀0]
      calc D ^ 2 * H₀ ≤ 4 * M * (M + H₀ * (C₁ * Tb)) := hW
        _ = (4 * M * M / H₀ + 4 * C₁ * (M * Tb)) * H₀ := by field_simp
    have h3 : 4 * M * M / H₀ ≤ 8 * A := by
      rw [← hA, div_le_iff₀ hH₀0]
      have : 8 * (M ^ 2 / H) * H₀ ≥ 8 * (M ^ 2 / H) * (H / 2) :=
        mul_le_mul_of_nonneg_left hH₀ (by positivity)
      have e : 8 * (M ^ 2 / H) * (H / 2) = 4 * M * M := by field_simp; norm_num
      linarith
    linarith
  have hA0 : 0 ≤ A := by rw [← hA]; positivity
  calc D = Real.sqrt (D ^ 2) := (Real.sqrt_sq hD).symm
    _ ≤ Real.sqrt (8 * A + 4 * C₁ * (M * Tb)) := Real.sqrt_le_sqrt h1
    _ ≤ Real.sqrt (8 * A) + Real.sqrt (4 * C₁ * (M * Tb)) := sqrt_add_le (by positivity)
        (by positivity)

/- For `X, m > 0`: `m · mono X m 1 a b = mono X m 1 a (b + 1)`. -/
private lemma mul_mono {X m : ℝ} (hX : 0 < X) (hm : 0 < m) (a b : ℝ) :
    m * mono X m 1 a b = mono X m 1 a (b + 1) := by
  unfold mono; rw [Real.rpow_add hm, Real.rpow_one]; ring

/- The square root of the Weyl bound, term by term. -/
private lemma split_sqrt {X m C₁ L : ℝ} (hX : 0 < X) (hm : 0 < m) (hC₁ : 0 ≤ C₁) (hL : 0 ≤ L) :
    Real.sqrt (8 * mono X m 1 (2 / 9) (13 / 9)) + Real.sqrt (4 * C₁ * (m * (mono X m 1 (2 / 9) (4 /
        9) +
      mono X m 1 (13 / 36) (2 / 9) + mono X m 1 (7 / 18) (-(1 / 18)) + mono X m 1 (-(1 / 2)) 1 + L +
      mono X m 1 (14 / 45) (2 / 9)))) ≤
    (Real.sqrt 8 + Real.sqrt (4 * C₁)) * (mono X m 1 (1 / 9) (13 / 18) + mono X m 1 (13 / 72) (11 /
        18) +
      mono X m 1 (7 / 36) (17 / 36) + mono X m 1 (-(1 / 4)) 1 + Real.sqrt (m * L) +
      mono X m 1 (7 / 45) (11 / 18)) := by
  have hM : ∀ a b : ℝ, 0 ≤ mono X m 1 a b := fun a b => (mono_pos hX hm one_pos).le
  have e : m * (mono X m 1 (2 / 9) (4 / 9) + mono X m 1 (13 / 36) (2 / 9) +
      mono X m 1 (7 / 18) (-(1 / 18)) + mono X m 1 (-(1 / 2)) 1 + L + mono X m 1 (14 / 45) (2 /
          9)) =
      mono X m 1 (2 / 9) (13 / 9) + mono X m 1 (13 / 36) (11 / 9) + mono X m 1 (7 / 18) (17 / 18) +
        mono X m 1 (-(1 / 2)) 2 + m * L + mono X m 1 (14 / 45) (11 / 9) := by
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_mono hX hm, mul_mono hX hm, mul_mono hX hm,
      mul_mono hX hm, mul_mono hX hm]
    norm_num
  rw [e]
  have s1 : Real.sqrt (8 * mono X m 1 (2 / 9) (13 / 9)) = Real.sqrt 8 * mono X m 1 (1 / 9) (13 /
      18) := by
    rw [Real.sqrt_mul (by norm_num), sqrt_mono hX hm]; congr 2 <;> norm_num
  have hmL : 0 ≤ m * L := by positivity
  set a₁ := mono X m 1 (2 / 9) (13 / 9)
  set a₂ := mono X m 1 (13 / 36) (11 / 9)
  set a₃ := mono X m 1 (7 / 18) (17 / 18)
  set a₄ := mono X m 1 (-(1 / 2)) 2
  set a₆ := mono X m 1 (14 / 45) (11 / 9)
  have q : Real.sqrt (a₁ + a₂ + a₃ + a₄ + m * L + a₆) ≤ Real.sqrt a₁ + Real.sqrt a₂ + Real.sqrt a₃ +
      Real.sqrt a₄ + Real.sqrt (m * L) + Real.sqrt a₆ := by
    have h1 := hM (2 / 9) (13 / 9); have h2 := hM (13 / 36) (11 / 9); have h3 := hM (7 / 18) (17 /
        18)
    have h4 := hM (-(1 / 2)) 2; have h6 := hM (14 / 45) (11 / 9)
    calc Real.sqrt (a₁ + a₂ + a₃ + a₄ + m * L + a₆)
        ≤ Real.sqrt (a₁ + a₂ + a₃ + a₄ + m * L) + Real.sqrt a₆ := sqrt_add_le (by positivity) h6
      _ ≤ Real.sqrt (a₁ + a₂ + a₃ + a₄) + Real.sqrt (m * L) + Real.sqrt a₆ := by
          gcongr; exact sqrt_add_le (by positivity) hmL
      _ ≤ Real.sqrt (a₁ + a₂ + a₃) + Real.sqrt a₄ + Real.sqrt (m * L) + Real.sqrt a₆ := by
          gcongr; exact sqrt_add_le (by positivity) h4
      _ ≤ Real.sqrt (a₁ + a₂) + Real.sqrt a₃ + Real.sqrt a₄ + Real.sqrt (m * L) + Real.sqrt a₆ := by
          gcongr; exact sqrt_add_le (by positivity) h3
      _ ≤ _ := by gcongr; exact sqrt_add_le h1 h2
  have r1 : Real.sqrt a₁ = mono X m 1 (1 / 9) (13 / 18) := by
    rw [sqrt_mono hX hm]; congr 1 <;> norm_num
  have r2 : Real.sqrt a₂ = mono X m 1 (13 / 72) (11 / 18) := by
    rw [sqrt_mono hX hm]; congr 1 <;> norm_num
  have r3 : Real.sqrt a₃ = mono X m 1 (7 / 36) (17 / 36) := by
    rw [sqrt_mono hX hm]; congr 1 <;> norm_num
  have r4 : Real.sqrt a₄ = mono X m 1 (-(1 / 4)) 1 := by
    rw [sqrt_mono hX hm]; congr 1 <;> norm_num
  have r6 : Real.sqrt a₆ = mono X m 1 (7 / 45) (11 / 18) := by
    rw [sqrt_mono hX hm]; congr 1 <;> norm_num
  rw [r1, r2, r3, r4, r6] at q
  rw [s1, Real.sqrt_mul (by positivity)]
  set S := mono X m 1 (1 / 9) (13 / 18) + mono X m 1 (13 / 72) (11 / 18) + mono X m 1 (7 / 36) (17
      / 36) +
    mono X m 1 (-(1 / 4)) 1 + Real.sqrt (m * L) + mono X m 1 (7 / 45) (11 / 18)
  have hS1 : mono X m 1 (1 / 9) (13 / 18) ≤ S := by
    have := hM (13 / 72) (11 / 18); have := hM (7 / 36) (17 / 36); have := hM (-(1 / 4)) 1
    have := Real.sqrt_nonneg (m * L); have := hM (7 / 45) (11 / 18)
    simp only [S]; linarith
  have h8 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg _
  have h4C : 0 ≤ Real.sqrt (4 * C₁) := Real.sqrt_nonneg _
  calc Real.sqrt 8 * mono X m 1 (1 / 9) (13 / 18) + Real.sqrt (4 * C₁) *
        Real.sqrt (a₁ + a₂ + a₃ + a₄ + m * L + a₆)
      ≤ Real.sqrt 8 * S + Real.sqrt (4 * C₁) * S := by gcongr
    _ = _ := by ring

/- The dual sums: the exponent pair `(1/9, 13/18)`, with `X = √(K/M')`. -/
public theorem norm_sum_dual_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {K h : ℝ} {M' B' : ℕ}, 0 < K → 0 < h →
    1 ≤ M' → B' ≤ 2 * M' → h ^ 2 ≤ K / (300 * M') → (M' : ℝ) ≤ Real.sqrt (K / M') →
    2 ≤ (M' : ℝ) ^ (5 / 9 : ℝ) * Real.sqrt (K / M') ^ (-(2 / 9) : ℝ) →
    200 * ((M' : ℝ) ^ (5 / 9 : ℝ) * Real.sqrt (K / M') ^ (-(2 / 9) : ℝ)) ≤ M' →
    ‖∑ u ∈ Finset.Ico M' B', cexp (2 * π * dPhi K h u * I)‖ ≤
      C * (mono (Real.sqrt (K / M')) M' 1 (1 / 9) (13 / 18) +
        mono (Real.sqrt (K / M')) M' 1 (13 / 72) (11 / 18) +
        mono (Real.sqrt (K / M')) M' 1 (7 / 36) (17 / 36) +
        mono (Real.sqrt (K / M')) M' 1 (-(1 / 4)) 1 +
        Real.sqrt (M' * (Real.log (2 + M' * Real.sqrt (K / M')) + 1)) +
        mono (Real.sqrt (K / M')) M' 1 (7 / 45) (11 / 18)) := by
  obtain ⟨C₁, hC₁0, hS⟩ := norm_sum_dual_diff_le
  refine ⟨Real.sqrt 8 + Real.sqrt (4 * C₁), by positivity,
    fun {K h M' B'} hK hh hM hB hρ hXM hH2 hH200 => ?_⟩
  set X := Real.sqrt (K / M') with hX
  set H : ℝ := (M' : ℝ) ^ (5 / 9 : ℝ) * X ^ (-(2 / 9) : ℝ) with hHdef
  have hm0 : (0 : ℝ) < M' := by exact_mod_cast hM
  have hX0 : 0 < X := lt_of_lt_of_le hm0 hXM
  set H₀ : ℕ := ⌊H⌋₊ with hH₀def
  have hH0 : 0 < H := by linarith
  have hH₀1 : 1 ≤ H₀ := Nat.le_floor (by norm_num; linarith)
  have hH₀H : (H₀ : ℝ) ≤ H := Nat.floor_le hH0.le
  have hH₀H2 : H / 2 ≤ H₀ := by
    have := Nat.lt_floor_add_one H
    linarith
  have hHM : H ≤ M' := by linarith
  have hH₀M : H₀ ≤ M' := by
    have : (H₀ : ℝ) ≤ M' := hH₀H.trans hHM
    exact_mod_cast this
  -- Weyl differencing
  set u : ℕ → ℂ := fun n => cexp (2 * π * dPhi K h n * I) with hu
  have hW := norm_sum_Ico_sq_mul_le_correlations hB (by omega : 0 < H₀) hH₀M u
  set Tb := mono X M' 1 (2 / 9) (4 / 9) + mono X M' 1 (13 / 36) (2 / 9) +
    mono X M' 1 (7 / 18) (-(1 / 18)) + mono X M' 1 (-(1 / 2)) 1 + Real.log (2 + M' * X) + 1 +
    mono X M' 1 (14 / 45) (2 / 9) with hTb
  have hTb0 : 0 ≤ Tb := by
    have hM' : ∀ a b : ℝ, 0 ≤ mono X M' 1 a b := fun a b => (mono_pos hX0 hm0 one_pos).le
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + M' * X by nlinarith)
    have := hM' (2 / 9) (4 / 9); have := hM' (13 / 36) (2 / 9); have := hM' (7 / 18) (-(1 / 18))
    have := hM' (-(1 / 2)) 1; have := hM' (14 / 45) (2 / 9)
    simp only [Tb]; linarith
  have hterm : ∀ r ∈ Finset.range H₀,
      ‖∑ n ∈ Finset.Ico M' (B' - r), u n * conj (u (n + r))‖ ≤
        (if r = 0 then (M' : ℝ) else 0) + C₁ * Tb := by
    intro r hr
    have hrH₀ : r < H₀ := Finset.mem_range.mp hr
    have hC0 : 0 ≤ C₁ * Tb := mul_nonneg hC₁0 hTb0
    split_ifs with hr0
    · subst hr0
      refine ((norm_sum_le _ _).trans ?_).trans (le_add_of_nonneg_right hC0)
      have h1 : ∀ n ∈ Finset.Ico M' (B' - 0), ‖u n * conj (u (n + 0))‖ ≤ 1 := fun n _ => by
        simp only [hu, add_zero, norm_mul, Complex.norm_conj]
        rw [show (2 * π * dPhi K h n * I : ℂ) = ((2 * π * dPhi K h n : ℝ) : ℂ) * I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]; norm_num
      refine (Finset.sum_le_sum h1).trans ?_
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have : B' - 0 - M' ≤ M' := by omega
      exact_mod_cast this
    · rw [zero_add]
      have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have hr200 : 200 * r ≤ M' := by
        have : (200 : ℝ) * r ≤ M' := by
          have : (r : ℝ) ≤ H := le_trans (by exact_mod_cast hrH₀.le) hH₀H
          linarith
        exact_mod_cast this
      have hSr := hS hK hh hM hB hr1 hr200 hρ hXM
      have he : ∑ n ∈ Finset.Ico M' (B' - r), u n * conj (u (n + r)) =
          conj (∑ n ∈ Finset.Ico M' (B' - r),
            cexp (2 * π * (dPhi K h ((n : ℝ) + r) - dPhi K h n) * I)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [hu]
        rw [← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sub]
        push_cast; ring
      rw [he, Complex.norm_conj]
      refine hSr.trans (mul_le_mul_of_nonneg_left ?_ hC₁0)
      have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      exact T_le hX0 hm0 hr1' (le_trans (by exact_mod_cast hrH₀.le) hH₀H) hHM
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range H₀) 0 (fun _ => (M' : ℝ)),
    if_pos (by simp; omega), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hW' : ‖∑ n ∈ Finset.Ico M' B', u n‖ ^ 2 * H₀ ≤ 4 * M' * (M' + H₀ * (C₁ * Tb)) :=
    hW.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hA : (M' : ℝ) ^ 2 / H = mono X M' 1 (2 / 9) (13 / 9) := by
    simp only [H]
    unfold mono
    rw [div_eq_iff (by positivity)]
    have hx : X ^ (2 / 9 : ℝ) * X ^ (-(2 / 9) : ℝ) = 1 := by
      rw [← Real.rpow_add hX0]; norm_num
    have hm' : (M' : ℝ) ^ (13 / 9 : ℝ) * (M' : ℝ) ^ (5 / 9 : ℝ) = (M' : ℝ) ^ 2 := by
      rw [← Real.rpow_add hm0, show (13 / 9 : ℝ) + 5 / 9 = 2 by norm_num, Real.rpow_two]
    calc (M' : ℝ) ^ 2 = (X ^ (2 / 9 : ℝ) * X ^ (-(2 / 9) : ℝ)) *
          ((M' : ℝ) ^ (13 / 9 : ℝ) * (M' : ℝ) ^ (5 / 9 : ℝ)) := by rw [hx, hm', one_mul]
      _ = _ := by ring
  have hfin := weyl_final (norm_nonneg _) hH0 hH₀H2 hC₁0 hTb0 hm0 hA hW'
  have hsp := split_sqrt hX0 hm0 hC₁0 (L := Real.log (2 + M' * X) + 1)
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + M' * X by nlinarith); linarith)
  simp only [Tb] at hfin
  have e : mono X M' 1 (2 / 9) (4 / 9) + mono X M' 1 (13 / 36) (2 / 9) +
      mono X M' 1 (7 / 18) (-(1 / 18)) + mono X M' 1 (-(1 / 2)) 1 + Real.log (2 + M' * X) + 1 +
      mono X M' 1 (14 / 45) (2 / 9) = mono X M' 1 (2 / 9) (4 / 9) + mono X M' 1 (13 / 36) (2 / 9) +
      mono X M' 1 (7 / 18) (-(1 / 18)) + mono X M' 1 (-(1 / 2)) 1 + (Real.log (2 + M' * X) + 1) +
      mono X M' 1 (14 / 45) (2 / 9) := by ring
  rw [e] at hfin
  exact hfin.trans hsp

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
