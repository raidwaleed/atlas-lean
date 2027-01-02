/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The dual phase of the differenced logarithmic phase

For `K, h > 0` and `x > 0` the phase `g(x) = (K/h) log(1 + h/x)` has `g'(x) = -K/(x(x+h))`. For
`K > 0`, `h ≥ 0` and `u > 0` the point `X(u) = (S(u) - h)/2`, `S(u) = √(h² + 4K/u)`, satisfies
`X(u) (X(u) + h) = K/u`, so that for `h > 0` it solves `g'(X(u)) = -u`, and the dual phase
`φ(u) = g(X(u)) + u X(u)` has `φ' = X`. With `w = K/u = X(X + h)` and `S² = 4w + h²`:
`X' = -w²/(K S)`, `X'' = 2w³(3w + h²)/(K² S³)`, `X''' = -6w⁴(10w² + 6wh² + h⁴)/(K³ S⁵)` and
`X'''' = 24w⁵(35w³ + 30w²h² + 9wh⁴ + h⁶)/(K⁴ S⁷)`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Real

/- `S(u) = √(h² + 4K/u)`. -/
public def dS (K h u : ℝ) : ℝ := Real.sqrt (h ^ 2 + 4 * K / u)

/- `X(u) = (S(u) - h)/2`. -/
public def dX (K h u : ℝ) : ℝ := (dS K h u - h) / 2

/- The rational functions `R_k(x)`, `1 ≤ k ≤ 4`, with `X^(k)(u) = R_k(X(u))` for `K > 0`,
`h ≥ 0` and `u > 0`, where `w = x(x+h)`, `s = 2x+h`. -/
public def dR1 (K h x : ℝ) : ℝ := -(x * (x + h)) ^ 2 / (K * (2 * x + h))

public def dR2 (K h x : ℝ) : ℝ :=
  2 * (x * (x + h)) ^ 3 * (3 * (x * (x + h)) + h ^ 2) / (K ^ 2 * (2 * x + h) ^ 3)

public def dR3 (K h x : ℝ) : ℝ :=
  -(6 * (x * (x + h)) ^ 4 * (10 * (x * (x + h)) ^ 2 + 6 * (x * (x + h)) * h ^ 2 + h ^ 4)) /
    (K ^ 3 * (2 * x + h) ^ 5)

public def dR4 (K h x : ℝ) : ℝ :=
  24 * (x * (x + h)) ^ 5 * (35 * (x * (x + h)) ^ 3 + 30 * (x * (x + h)) ^ 2 * h ^ 2 +
    9 * (x * (x + h)) * h ^ 4 + h ^ 6) / (K ^ 4 * (2 * x + h) ^ 7)

/- The derivatives of the rational functions. -/
private lemma hasDerivAt_w (h x : ℝ) : HasDerivAt (fun x => x * (x + h)) (2 * x + h) x :=
  ((hasDerivAt_id x).mul ((hasDerivAt_id x).add_const h)).congr_deriv (by simp; ring)

private lemma hasDerivAt_s (h x : ℝ) : HasDerivAt (fun x => 2 * x + h) 2 x :=
  (((hasDerivAt_id x).const_mul 2).add_const h).congr_deriv (by simp)

private lemma hasDerivAt_dR1 {K h x : ℝ} (hK : 0 < K) (hx : 0 < x) (hh : 0 ≤ h) :
    HasDerivAt (dR1 K h) (dR2 K h x / dR1 K h x) x := by
  have hs : 0 < 2 * x + h := by linarith
  have hw : 0 < x * (x + h) := by positivity
  have := (((hasDerivAt_w h x).pow 2).neg).div ((hasDerivAt_s h x).const_mul K)
    (mul_pos hK hs).ne'
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
    simp [dR1])
  simp only [dR1, dR2]
  field_simp
  try simp only [Pi.pow_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply]
  ring

private lemma hasDerivAt_dR2 {K h x : ℝ} (hK : 0 < K) (hx : 0 < x) (hh : 0 ≤ h) :
    HasDerivAt (dR2 K h) (dR3 K h x / dR1 K h x) x := by
  have hs : 0 < 2 * x + h := by linarith
  have hw : 0 < x * (x + h) := by positivity
  have hn := (((hasDerivAt_w h x).pow 3).const_mul 2).mul
    (((hasDerivAt_w h x).const_mul 3).add_const (h ^ 2))
  have hd := ((hasDerivAt_s h x).pow 3).const_mul (K ^ 2)
  have := hn.div hd (mul_ne_zero (pow_ne_zero _ hK.ne') (pow_ne_zero _ hs.ne'))
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
    simp [dR2])
  simp only [dR1, dR3]
  field_simp
  try simp only [Pi.pow_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply]
  ring

private lemma hasDerivAt_dR3 {K h x : ℝ} (hK : 0 < K) (hx : 0 < x) (hh : 0 ≤ h) :
    HasDerivAt (dR3 K h) (dR4 K h x / dR1 K h x) x := by
  have hs : 0 < 2 * x + h := by linarith
  have hw : 0 < x * (x + h) := by positivity
  have hn := ((((hasDerivAt_w h x).pow 4).const_mul 6).mul
    (((((hasDerivAt_w h x).pow 2).const_mul 10).add
      (((hasDerivAt_w h x).const_mul 6).mul_const (h ^ 2))).add_const (h ^ 4))).neg
  have hd := ((hasDerivAt_s h x).pow 5).const_mul (K ^ 3)
  have := hn.div hd (mul_ne_zero (pow_ne_zero _ hK.ne') (pow_ne_zero _ hs.ne'))
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
    simp [dR3])
  simp only [dR1, dR4]
  field_simp
  try simp only [Pi.pow_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply]
  ring

/- For `K > 0`, `h ≥ 0` and `x > 0`, `R₂(x) > 0`. -/
public lemma dR2_pos {K h x : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hx : 0 < x) : 0 < dR2 K h x := by
  have hs : 0 < 2 * x + h := by linarith
  unfold dR2; positivity

/- Numerical facts for `0 ≤ η ≤ 1/100`. -/
private lemma pow_eta_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 100) (m : ℕ) (hm : m ≤ 7) :
    (1 + η / 8) ^ m ≤ 1 + η := by
  have key : ∀ n : ℕ, n ≤ 7 → (1 + η / 8) ^ n ≤ 1 + n * η / 7 := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have ih' := ih (by omega)
      have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast (by omega : n ≤ 6)
      rw [pow_succ]
      calc (1 + η / 8) ^ n * (1 + η / 8) ≤ (1 + n * η / 7) * (1 + η / 8) :=
            mul_le_mul_of_nonneg_right ih' (by linarith)
        _ ≤ 1 + ((n + 1 : ℕ) : ℝ) * η / 7 := by
            push_cast
            have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith [mul_le_mul hn' h1 h0 (by norm_num : (0 : ℝ) ≤ 6)]
  refine (key m hm).trans ?_
  have : (m : ℝ) ≤ 7 := by exact_mod_cast hm
  nlinarith

/- A quotient of quantities close to `N₀` and `D₀`. -/
private lemma ratio_bounds {N D N₀ D₀ η : ℝ} (hN₀ : 0 < N₀) (hD₀ : 0 < D₀) (h0 : 0 ≤ η)
    (h1 : η ≤ 1 / 100) (m : ℕ) (hm : m ≤ 7) (hN1 : N₀ ≤ N) (hN2 : N ≤ N₀ * (1 + 2 * η))
    (hD1 : D₀ ≤ D) (hD2 : D ≤ D₀ * (1 + η / 8) ^ m) :
    (1 - 2 * η) * (N₀ / D₀) ≤ N / D ∧ N / D ≤ (1 + 2 * η) * (N₀ / D₀) := by
  have hD : 0 < D := lt_of_lt_of_le hD₀ hD1
  have hp := pow_eta_le h0 h1 m hm
  constructor
  · rw [le_div_iff₀ hD]
    calc (1 - 2 * η) * (N₀ / D₀) * D ≤ (1 - 2 * η) * (N₀ / D₀) * (D₀ * (1 + η)) := by
          refine mul_le_mul_of_nonneg_left (hD2.trans ?_) ?_
          · exact mul_le_mul_of_nonneg_left hp hD₀.le
          · have : 0 ≤ 1 - 2 * η := by linarith
            positivity
      _ = (1 - 2 * η) * (1 + η) * N₀ := by field_simp
      _ ≤ N₀ := by nlinarith
      _ ≤ N := hN1
  · rw [div_le_iff₀ hD]
    calc N ≤ N₀ * (1 + 2 * η) := hN2
      _ = (1 + 2 * η) * (N₀ / D₀) * D₀ := by field_simp
      _ ≤ (1 + 2 * η) * (N₀ / D₀) * D := mul_le_mul_of_nonneg_left hD1 (by positivity)

/- For `K, x > 0`, `h ≥ 0`, `0 ≤ η ≤ 1/100` and `h² ≤ η x(x+h)`: `-R₁, R₂, -R₃, R₄` lie within
`1 ± 2η` of their monomial models, with `A = √(x(x+h))`. -/
public lemma dR_bounds {K h x η : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hx : 0 < x) (h0 : 0 ≤ η)
    (h1 : η ≤ 1 / 100) (hρ : h ^ 2 ≤ η * (x * (x + h))) :
    ((1 - 2 * η) * (Real.sqrt (x * (x + h)) ^ 3 / (2 * K)) ≤ -dR1 K h x ∧
      -dR1 K h x ≤ (1 + 2 * η) * (Real.sqrt (x * (x + h)) ^ 3 / (2 * K))) ∧
    ((1 - 2 * η) * (3 * Real.sqrt (x * (x + h)) ^ 5 / (4 * K ^ 2)) ≤ dR2 K h x ∧
      dR2 K h x ≤ (1 + 2 * η) * (3 * Real.sqrt (x * (x + h)) ^ 5 / (4 * K ^ 2))) ∧
    ((1 - 2 * η) * (15 * Real.sqrt (x * (x + h)) ^ 7 / (8 * K ^ 3)) ≤ -dR3 K h x ∧
      -dR3 K h x ≤ (1 + 2 * η) * (15 * Real.sqrt (x * (x + h)) ^ 7 / (8 * K ^ 3))) ∧
    ((1 - 2 * η) * (105 * Real.sqrt (x * (x + h)) ^ 9 / (16 * K ^ 4)) ≤ dR4 K h x ∧
      dR4 K h x ≤ (1 + 2 * η) * (105 * Real.sqrt (x * (x + h)) ^ 9 / (16 * K ^ 4))) := by
  have hw : 0 < x * (x + h) := by positivity
  simp only [dR1, dR2, dR3, dR4]
  set A := Real.sqrt (x * (x + h)) with hA
  have hA0 : 0 < A := Real.sqrt_pos.mpr hw
  have hA2 : x * (x + h) = A ^ 2 := (Real.sq_sqrt hw.le).symm
  have hs2 : (2 * x + h) ^ 2 = 4 * A ^ 2 + h ^ 2 := by rw [← hA2]; ring
  have hs0 : 0 < 2 * x + h := by linarith
  have hsl : 2 * A ≤ 2 * x + h := by nlinarith
  have hsu : 2 * x + h ≤ 2 * A * (1 + η / 8) := by
    have h3 : (2 * x + h) ^ 2 ≤ (2 * A * (1 + η / 8)) ^ 2 := by
      rw [hs2]; rw [hA2] at hρ; nlinarith [sq_nonneg η, sq_nonneg A]
    nlinarith [sq_nonneg (2 * x + h - 2 * A * (1 + η / 8))]
  have hρ' : h ^ 2 ≤ η * A ^ 2 := by rw [← hA2]; exact hρ
  rw [hA2]
  set s := 2 * x + h with hs
  have hpow : ∀ m : ℕ, (2 * A) ^ m ≤ s ^ m ∧ s ^ m ≤ (2 * A) ^ m * (1 + η / 8) ^ m :=
    fun m => ⟨pow_le_pow_left₀ (by positivity) hsl m, by
      rw [← mul_pow]; exact pow_le_pow_left₀ hs0.le hsu m⟩
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hh4 : h ^ 4 ≤ η * A ^ 4 := by
    have e4 : h ^ 4 = (h ^ 2) ^ 2 := by ring
    have : (h ^ 2) ^ 2 ≤ (η * A ^ 2) ^ 2 := pow_le_pow_left₀ hh2 hρ' 2
    have : η ^ 2 ≤ η := by nlinarith
    rw [e4]; nlinarith [pow_pos hA0 4]
  have hh6 : h ^ 6 ≤ η * A ^ 6 := by
    have e6 : h ^ 6 = h ^ 4 * h ^ 2 := by ring
    rw [e6]
    calc h ^ 4 * h ^ 2 ≤ (η * A ^ 4) * (η * A ^ 2) :=
          mul_le_mul hh4 hρ' hh2 (by positivity)
      _ ≤ η * A ^ 6 := by
          have : η ^ 2 ≤ η := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right this (pow_pos hA0 6).le]
  have hA8 := pow_pos hA0 8
  have hD : ∀ (k m : ℕ), K ^ k * s ^ m ≤ K ^ k * (2 * A) ^ m * (1 + η / 8) ^ m := fun k m => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpow m).2 (by positivity)
  have hDl : ∀ (k m : ℕ), K ^ k * (2 * A) ^ m ≤ K ^ k * s ^ m := fun k m =>
    mul_le_mul_of_nonneg_left (hpow m).1 (by positivity)
  have q2 : h ^ 2 * A ^ 6 ≤ η * A ^ 8 := by
    have := mul_le_mul_of_nonneg_right hρ' (pow_pos hA0 6).le
    calc h ^ 2 * A ^ 6 ≤ η * A ^ 2 * A ^ 6 := this
      _ = η * A ^ 8 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have r := ratio_bounds (N := (A ^ 2) ^ 2) (D := K * s) (N₀ := A ^ 4) (D₀ := K * (2 * A))
      (by positivity) (by positivity) h0 h1 1 (by norm_num) (le_of_eq (by ring))
      (by have : 0 ≤ 2 * η * A ^ 4 := by positivity
          nlinarith)
      (mul_le_mul_of_nonneg_left hsl hK.le)
      (by have := hD 1 1; simpa using this)
    have e : A ^ 4 / (K * (2 * A)) = A ^ 3 / (2 * K) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [e] at r
    simp only [neg_div, neg_neg]
    exact r
  · have eN : 2 * (A ^ 2) ^ 3 * (3 * A ^ 2 + h ^ 2) = 6 * A ^ 8 + 2 * (h ^ 2 * A ^ 6) := by ring
    have hx0 : 0 ≤ h ^ 2 * A ^ 6 := by positivity
    have r := ratio_bounds (N := 2 * (A ^ 2) ^ 3 * (3 * A ^ 2 + h ^ 2)) (D := K ^ 2 * s ^ 3)
      (N₀ := 6 * A ^ 8) (D₀ := K ^ 2 * (2 * A) ^ 3) (by positivity) (by positivity) h0 h1 3
      (by norm_num) (by rw [eN]; linarith) (by rw [eN]; nlinarith) (hDl 2 3) (hD 2 3)
    have e : 6 * A ^ 8 / (K ^ 2 * (2 * A) ^ 3) = 3 * A ^ 5 / (4 * K ^ 2) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [e] at r
    exact r
  · have eN : 6 * (A ^ 2) ^ 4 * (10 * (A ^ 2) ^ 2 + 6 * A ^ 2 * h ^ 2 + h ^ 4) =
        60 * A ^ 12 + 36 * (h ^ 2 * A ^ 6 * A ^ 4) + 6 * (h ^ 4 * A ^ 8) := by ring
    have hx1 : 0 ≤ h ^ 2 * A ^ 6 * A ^ 4 := by positivity
    have hx2 : 0 ≤ h ^ 4 * A ^ 8 := by positivity
    have q1 : h ^ 2 * A ^ 6 * A ^ 4 ≤ η * A ^ 12 := by
      have := mul_le_mul_of_nonneg_right q2 (pow_pos hA0 4).le
      calc h ^ 2 * A ^ 6 * A ^ 4 ≤ η * A ^ 8 * A ^ 4 := this
        _ = η * A ^ 12 := by ring
    have q3 : h ^ 4 * A ^ 8 ≤ η * A ^ 12 := by
      have := mul_le_mul_of_nonneg_right hh4 hA8.le
      calc h ^ 4 * A ^ 8 ≤ η * A ^ 4 * A ^ 8 := this
        _ = η * A ^ 12 := by ring
    have r := ratio_bounds (N := 6 * (A ^ 2) ^ 4 * (10 * (A ^ 2) ^ 2 + 6 * A ^ 2 * h ^ 2 + h ^ 4))
      (D := K ^ 3 * s ^ 5) (N₀ := 60 * A ^ 12) (D₀ := K ^ 3 * (2 * A) ^ 5) (by positivity)
      (by positivity) h0 h1 5 (by norm_num) (by rw [eN]; linarith) (by rw [eN]; nlinarith)
      (hDl 3 5) (hD 3 5)
    have e : 60 * A ^ 12 / (K ^ 3 * (2 * A) ^ 5) = 15 * A ^ 7 / (8 * K ^ 3) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [e] at r
    simp only [neg_div, neg_neg]
    exact r
  · have eN : 24 * (A ^ 2) ^ 5 * (35 * (A ^ 2) ^ 3 + 30 * (A ^ 2) ^ 2 * h ^ 2 + 9 * A ^ 2 * h ^ 4 +
        h ^ 6) = 840 * A ^ 16 + 720 * (h ^ 2 * A ^ 6 * A ^ 8) + 216 * (h ^ 4 * A ^ 8 * A ^ 4) +
        24 * (h ^ 6 * A ^ 10) := by ring
    have hx1 : 0 ≤ h ^ 2 * A ^ 6 * A ^ 8 := by positivity
    have hx2 : 0 ≤ h ^ 4 * A ^ 8 * A ^ 4 := by positivity
    have hx3 : 0 ≤ h ^ 6 * A ^ 10 := by positivity
    have q1 : h ^ 2 * A ^ 6 * A ^ 8 ≤ η * A ^ 16 := by
      have := mul_le_mul_of_nonneg_right q2 hA8.le
      calc h ^ 2 * A ^ 6 * A ^ 8 ≤ η * A ^ 8 * A ^ 8 := this
        _ = η * A ^ 16 := by ring
    have q3 : h ^ 4 * A ^ 8 * A ^ 4 ≤ η * A ^ 16 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh4 hA8.le) (pow_pos hA0 4).le
      calc h ^ 4 * A ^ 8 * A ^ 4 ≤ η * A ^ 4 * A ^ 8 * A ^ 4 := this
        _ = η * A ^ 16 := by ring
    have q4 : h ^ 6 * A ^ 10 ≤ η * A ^ 16 := by
      have := mul_le_mul_of_nonneg_right hh6 (pow_pos hA0 10).le
      calc h ^ 6 * A ^ 10 ≤ η * A ^ 6 * A ^ 10 := this
        _ = η * A ^ 16 := by ring
    have r := ratio_bounds (N := 24 * (A ^ 2) ^ 5 * (35 * (A ^ 2) ^ 3 + 30 * (A ^ 2) ^ 2 * h ^ 2 +
        9 * A ^ 2 * h ^ 4 + h ^ 6)) (D := K ^ 4 * s ^ 7) (N₀ := 840 * A ^ 16)
      (D₀ := K ^ 4 * (2 * A) ^ 7) (by positivity) (by positivity) h0 h1 7 (by norm_num)
      (by rw [eN]; linarith) (by rw [eN]; nlinarith) (hDl 4 7) (hD 4 7)
    have e : 840 * A ^ 16 / (K ^ 4 * (2 * A) ^ 7) = 105 * A ^ 9 / (16 * K ^ 4) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [e] at r
    exact r

/- The quotient `(3 f'''² - f'' f'''')/f''⁵` of the differenced dual phase, normalised. -/
public lemma Q_alg {α₂ α₃ α₄ : ℝ} (h2 : 9 / 10 ≤ α₂) (h2' : α₂ ≤ 21 / 20) (h3 : 9 / 10 ≤ α₃)
    (h3' : α₃ ≤ 21 / 20) (h4 : 9 / 10 ≤ α₄) (h4' : α₄ ≤ 21 / 20) :
    10 ≤ (400 / 9 * α₃ ^ 2 - 560 / 27 * (α₂ * α₄)) / α₂ ^ 5 ∧
      (400 / 9 * α₃ ^ 2 - 560 / 27 * (α₂ * α₄)) / α₂ ^ 5 ≤ 55 := by
  have hα : 0 < α₂ := by linarith
  have p5l : (9 / 10 : ℝ) ^ 5 ≤ α₂ ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
  have p5u : α₂ ^ 5 ≤ (21 / 20 : ℝ) ^ 5 := pow_le_pow_left₀ hα.le h2' 5
  have n1 : 13 ≤ 400 / 9 * α₃ ^ 2 - 560 / 27 * (α₂ * α₄) := by nlinarith
  have n2 : 400 / 9 * α₃ ^ 2 - 560 / 27 * (α₂ * α₄) ≤ 33 := by nlinarith
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

section

/- In this section `K > 0`, `h ≥ 0` and `u > 0`. -/
variable {K h u : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hu : 0 < u)
include hK hh hu

private lemma dS_sq : dS K h u ^ 2 = h ^ 2 + 4 * K / u := by
  rw [dS, Real.sq_sqrt (by positivity)]

private lemma dS_pos : 0 < dS K h u := Real.sqrt_pos.mpr (by positivity)

private lemma hasDerivAt_dS : HasDerivAt (dS K h) (-(2 * K) / (u ^ 2 * dS K h u)) u := by
  have h1 : HasDerivAt (fun u => h ^ 2 + 4 * K / u) (-(4 * K) / u ^ 2) u := by
    have := ((hasDerivAt_inv hu.ne').const_mul (4 * K)).const_add (h ^ 2)
    refine (this.congr_deriv (by field_simp)).congr_of_eventuallyEq ?_
    filter_upwards with v
    simp [div_eq_mul_inv]
  have h2 := h1.sqrt (by positivity : h ^ 2 + 4 * K / u ≠ 0)
  refine h2.congr_deriv ?_
  rw [show Real.sqrt (h ^ 2 + 4 * K / u) = dS K h u from rfl]
  have := (dS_pos hK hh hu).ne'
  field_simp
  ring

/- `X(X + h) = K/u`. -/
public lemma dX_mul : dX K h u * (dX K h u + h) = K / u := by
  have h1 := dS_sq hK hh hu
  simp only [dX]
  rw [show (dS K h u - h) / 2 * ((dS K h u - h) / 2 + h) = (dS K h u ^ 2 - h ^ 2) / 4 by ring, h1]
  ring

public lemma dX_pos : 0 < dX K h u := by
  have h1 := dS_sq hK hh hu
  have h2 := dS_pos hK hh hu
  simp only [dX]
  have : h < dS K h u := by
    by_contra hc; push Not at hc
    have : dS K h u ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ h2.le hc 2
    have : 0 < 4 * K / u := by positivity
    linarith
  linarith

public lemma hasDerivAt_dX : HasDerivAt (dX K h) (dR1 K h (dX K h u)) u := by
  have := ((hasDerivAt_dS hK hh hu).sub_const h).div_const 2
  refine this.congr_deriv ?_
  have h1 := dS_pos hK hh hu
  have hm := dX_mul hK hh hu
  have hs : 2 * dX K h u + h = dS K h u := by simp only [dX]; ring
  simp only [dR1]
  rw [hm, hs]
  field_simp

/- The derivatives of `X`. -/
public lemma hasDerivAt_dR1_dX : HasDerivAt (fun u => dR1 K h (dX K h u)) (dR2 K h (dX K h
    u)) u := by
  have hx := dX_pos hK hh hu
  have hw : 0 < dX K h u * (dX K h u + h) := by positivity
  have hs : 0 < 2 * dX K h u + h := by linarith
  have h1 := (hasDerivAt_dR1 hK hx hh).comp u (hasDerivAt_dX hK hh hu)
  refine h1.congr_deriv ?_
  have hne : dR1 K h (dX K h u) ≠ 0 := by
    simp only [dR1]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hw.ne'))
      (mul_ne_zero hK.ne' hs.ne')
  field_simp

public lemma hasDerivAt_dR2_dX : HasDerivAt (fun u => dR2 K h (dX K h u)) (dR3 K h (dX K h
    u)) u := by
  have hx := dX_pos hK hh hu
  have hw : 0 < dX K h u * (dX K h u + h) := by positivity
  have hs : 0 < 2 * dX K h u + h := by linarith
  have h1 := (hasDerivAt_dR2 hK hx hh).comp u (hasDerivAt_dX hK hh hu)
  refine h1.congr_deriv ?_
  have hne : dR1 K h (dX K h u) ≠ 0 := by
    simp only [dR1]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hw.ne'))
      (mul_ne_zero hK.ne' hs.ne')
  field_simp

public lemma hasDerivAt_dR3_dX : HasDerivAt (fun u => dR3 K h (dX K h u)) (dR4 K h (dX K h
    u)) u := by
  have hx := dX_pos hK hh hu
  have hw : 0 < dX K h u * (dX K h u + h) := by positivity
  have hs : 0 < 2 * dX K h u + h := by linarith
  have h1 := (hasDerivAt_dR3 hK hx hh).comp u (hasDerivAt_dX hK hh hu)
  refine h1.congr_deriv ?_
  have hne : dR1 K h (dX K h u) ≠ 0 := by
    simp only [dR1]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hw.ne'))
      (mul_ne_zero hK.ne' hs.ne')
  field_simp

/- For `K, h, u > 0`, the dual phase `φ(u) = (K/h) log(1 + h/X(u)) + u X(u)` has derivative
`X(u)`. -/
public lemma hasDerivAt_dPhi (hh' : 0 < h) :
    HasDerivAt (fun u => K / h * Real.log (1 + h / dX K h u) + u * dX K h u) (dX K h u) u := by
  have hx := dX_pos hK hh hu
  have hX := hasDerivAt_dX hK hh hu
  have hm := dX_mul hK hh hu
  have h1 : HasDerivAt (fun u => 1 + h / dX K h u) (-(h * dR1 K h (dX K h u)) / dX K h u ^
      2) u := by
    have := (hX.inv hx.ne').const_mul h |>.const_add 1
    refine (this.congr_deriv (by field_simp)).congr_of_eventuallyEq ?_
    filter_upwards with v
    simp [div_eq_mul_inv]
  have hpos : 0 < 1 + h / dX K h u := by positivity
  have h2 := ((h1.log hpos.ne').const_mul (K / h)).add ((hasDerivAt_id u).mul hX)
  refine h2.congr_deriv ?_
  simp only [id, dR1]
  generalize dX K h u = x at hx hm ⊢
  have hs : 0 < 2 * x + h := by linarith
  have hu' : u = K / (x * (x + h)) := by
    rw [hm]; field_simp
  rw [hu']
  field_simp
  ring

end

/- For `K, u > 0`, `u ≤ ξ ≤ u + r`, `100 r ≤ u` and `m ∈ ℕ` with `m ≤ 10`: `√(K/ξ)^m` lies between
`(100/101)^5 √(K/u)^m` and `√(K/u)^m`. -/
private lemma b_ratio {K u ξ r : ℝ} (hK : 0 < K) (hu : 0 < u) (huξ : u ≤ ξ) (hξ : ξ ≤ u + r)
    (hru : 100 * r ≤ u) (m : ℕ) (hm : m ≤ 10) :
    (100 / 101 : ℝ) ^ 5 * Real.sqrt (K / u) ^ m ≤ Real.sqrt (K / ξ) ^ m ∧
      Real.sqrt (K / ξ) ^ m ≤ Real.sqrt (K / u) ^ m := by
  have hξ0 : 0 < ξ := lt_of_lt_of_le hu huξ
  set b := Real.sqrt (K / ξ) with hb
  set B := Real.sqrt (K / u) with hB
  have hB0 : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hbB : b ≤ B := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hK.le hu huξ)
  refine ⟨?_, pow_le_pow_left₀ hb0.le hbB m⟩
  set τ := b / B with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one hB0]; exact hbB
  have hτ2 : 100 / 101 ≤ τ ^ 2 := by
    rw [hτ, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      div_div_div_cancel_left' _ _ hK.ne', le_div_iff₀ hξ0]
    linarith
  have hτm : τ ^ 10 ≤ τ ^ m := pow_le_pow_of_le_one hτ0.le hτ1 hm
  have h10 : (100 / 101 : ℝ) ^ 5 ≤ τ ^ 10 := by
    rw [show τ ^ 10 = (τ ^ 2) ^ 5 by ring]
    exact pow_le_pow_left₀ (by norm_num) hτ2 5
  have hb_eq : b ^ m = τ ^ m * B ^ m := by rw [hτ, div_pow]; field_simp
  rw [hb_eq]
  exact mul_le_mul_of_nonneg_right (h10.trans hτm) (by positivity)

/- For `K, u, r > 0`, `h ≥ 0`, `100 r ≤ u` and `h² ≤ K/(100 (u + r))`: bounds for the differences
of `R₁(X)`, `R₂(X)` and `R₃(X)` between `u + r` and `u`; for `h > 0` these are the second, third
and fourth derivatives of the differenced dual phase (`DualDiff.lean`). -/
public lemma diff_bounds {K h u r : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (hu : 0 < u) (hr : 0 < r)
    (hru : 100 * r ≤ u) (hρ : h ^ 2 ≤ 1 / 100 * (K / (u + r))) :
    (9 / 10 * (r * (3 * Real.sqrt (K / u) ^ 5 / (4 * K ^ 2))) ≤
        dR1 K h (dX K h (u + r)) - dR1 K h (dX K h u) ∧
      dR1 K h (dX K h (u + r)) - dR1 K h (dX K h u) ≤
        21 / 20 * (r * (3 * Real.sqrt (K / u) ^ 5 / (4 * K ^ 2)))) ∧
    (9 / 10 * (r * (15 * Real.sqrt (K / u) ^ 7 / (8 * K ^ 3))) ≤
        -(dR2 K h (dX K h (u + r)) - dR2 K h (dX K h u)) ∧
      -(dR2 K h (dX K h (u + r)) - dR2 K h (dX K h u)) ≤
        21 / 20 * (r * (15 * Real.sqrt (K / u) ^ 7 / (8 * K ^ 3)))) ∧
    (9 / 10 * (r * (105 * Real.sqrt (K / u) ^ 9 / (16 * K ^ 4))) ≤
        dR3 K h (dX K h (u + r)) - dR3 K h (dX K h u) ∧
      dR3 K h (dX K h (u + r)) - dR3 K h (dX K h u) ≤
        21 / 20 * (r * (105 * Real.sqrt (K / u) ^ 9 / (16 * K ^ 4)))) := by
  have hur : u < u + r := by linarith
  -- the mean value theorem for `v ↦ R_k(X(v))`
  have mvt : ∀ (F G : ℝ → ℝ), (∀ v, 0 < v → HasDerivAt (fun v => F (dX K h v)) (G (dX K h v)) v) →
      ∃ ξ ∈ Set.Ioo u (u + r), F (dX K h (u + r)) - F (dX K h u) = r * G (dX K h ξ) := by
    intro F G hFG
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun v => F (dX K h v)) (fun v => G (dX K h v))
      hur (fun v hv => (hFG v (lt_of_lt_of_le hu hv.1)).continuousAt.continuousWithinAt)
      (fun v hv => hFG v (lt_trans hu hv.1))
    refine ⟨ξ, hξ, ?_⟩
    rw [e]; field_simp; ring
  -- the bounds at an intermediate point
  have at_ξ : ∀ ξ ∈ Set.Ioo u (u + r), h ^ 2 ≤ 1 / 100 * (dX K h ξ * (dX K h ξ + h)) ∧
      Real.sqrt (dX K h ξ * (dX K h ξ + h)) = Real.sqrt (K / ξ) := by
    intro ξ hξ
    have hξ0 : 0 < ξ := lt_trans hu hξ.1
    rw [dX_mul hK hh hξ0]
    refine ⟨hρ.trans ?_, rfl⟩
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hK.le hξ0 hξ.2.le) (by norm_num)
  have c0 : (9 / 10 : ℝ) ≤ (1 - 2 * (1 / 100)) * (100 / 101) ^ 5 := by norm_num
  have c1 : (1 + 2 * (1 / 100) : ℝ) ≤ 21 / 20 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ξ, hξ, e⟩ := mvt (dR1 K h) (dR2 K h) fun v hv => hasDerivAt_dR1_dX hK hh hv
    obtain ⟨hρξ, hAξ⟩ := at_ξ ξ hξ
    have hx := dX_pos hK hh (lt_trans hu hξ.1)
    have hb := (dR_bounds hK hh hx (by norm_num) (by norm_num) hρξ).2.1
    rw [hAξ] at hb
    have hr5 := b_ratio hK hu hξ.1.le hξ.2.le hru 5 (by norm_num)
    rw [e]
    have hB : 0 < Real.sqrt (K / u) ^ 5 := by positivity
    constructor
    · calc 9 / 10 * (r * (3 * Real.sqrt (K / u) ^ 5 / (4 * K ^ 2)))
          ≤ r * ((1 - 2 * (1 / 100)) * (3 * ((100 / 101) ^ 5 * Real.sqrt (K / u) ^ 5) / (4 * K ^
              2))) := by
            rw [show r * ((1 - 2 * (1 / 100)) * (3 * ((100 / 101) ^ 5 * Real.sqrt (K / u) ^ 5) /
              (4 * K ^ 2))) = (1 - 2 * (1 / 100)) * (100 / 101) ^ 5 *
              (r * (3 * Real.sqrt (K / u) ^ 5 / (4 * K ^ 2))) by ring]
            exact mul_le_mul_of_nonneg_right c0 (by positivity)
        _ ≤ r * ((1 - 2 * (1 / 100)) * (3 * Real.sqrt (K / ξ) ^ 5 / (4 * K ^ 2))) := by
            gcongr; exact hr5.1
        _ ≤ r * dR2 K h (dX K h ξ) := mul_le_mul_of_nonneg_left hb.1 hr.le
    · calc r * dR2 K h (dX K h ξ) ≤ r * ((1 + 2 * (1 / 100)) * (3 * Real.sqrt (K / ξ) ^ 5 / (4 * K
        ^ 2))) :=
            mul_le_mul_of_nonneg_left hb.2 hr.le
        _ ≤ r * (21 / 20 * (3 * Real.sqrt (K / u) ^ 5 / (4 * K ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul c1 (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr5.2 (by norm_num)) (by positivity)) (by positivity)
              (by norm_num)) hr.le
        _ = 21 / 20 * (r * (3 * Real.sqrt (K / u) ^ 5 / (4 * K ^ 2))) := by ring
  · obtain ⟨ξ, hξ, e⟩ := mvt (dR2 K h) (dR3 K h) fun v hv => hasDerivAt_dR2_dX hK hh hv
    obtain ⟨hρξ, hAξ⟩ := at_ξ ξ hξ
    have hx := dX_pos hK hh (lt_trans hu hξ.1)
    have hb := (dR_bounds hK hh hx (by norm_num) (by norm_num) hρξ).2.2.1
    rw [hAξ] at hb
    have hr7 := b_ratio hK hu hξ.1.le hξ.2.le hru 7 (by norm_num)
    rw [e, show -(r * dR3 K h (dX K h ξ)) = r * -dR3 K h (dX K h ξ) by ring]
    constructor
    · calc 9 / 10 * (r * (15 * Real.sqrt (K / u) ^ 7 / (8 * K ^ 3)))
          ≤ r * ((1 - 2 * (1 / 100)) * (15 * ((100 / 101) ^ 5 * Real.sqrt (K / u) ^ 7) / (8 * K ^
              3))) := by
            rw [show r * ((1 - 2 * (1 / 100)) * (15 * ((100 / 101) ^ 5 * Real.sqrt (K / u) ^ 7) /
              (8 * K ^ 3))) = (1 - 2 * (1 / 100)) * (100 / 101) ^ 5 *
              (r * (15 * Real.sqrt (K / u) ^ 7 / (8 * K ^ 3))) by ring]
            exact mul_le_mul_of_nonneg_right c0 (by positivity)
        _ ≤ r * ((1 - 2 * (1 / 100)) * (15 * Real.sqrt (K / ξ) ^ 7 / (8 * K ^ 3))) := by
            gcongr; exact hr7.1
        _ ≤ r * -dR3 K h (dX K h ξ) := mul_le_mul_of_nonneg_left hb.1 hr.le
    · calc r * -dR3 K h (dX K h ξ) ≤ r * ((1 + 2 * (1 / 100)) * (15 * Real.sqrt (K / ξ) ^ 7 / (8 *
        K ^ 3))) :=
            mul_le_mul_of_nonneg_left hb.2 hr.le
        _ ≤ r * (21 / 20 * (15 * Real.sqrt (K / u) ^ 7 / (8 * K ^ 3))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul c1 (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr7.2 (by norm_num)) (by positivity)) (by positivity)
              (by norm_num)) hr.le
        _ = 21 / 20 * (r * (15 * Real.sqrt (K / u) ^ 7 / (8 * K ^ 3))) := by ring
  · obtain ⟨ξ, hξ, e⟩ := mvt (dR3 K h) (dR4 K h) fun v hv => hasDerivAt_dR3_dX hK hh hv
    obtain ⟨hρξ, hAξ⟩ := at_ξ ξ hξ
    have hx := dX_pos hK hh (lt_trans hu hξ.1)
    have hb := (dR_bounds hK hh hx (by norm_num) (by norm_num) hρξ).2.2.2
    rw [hAξ] at hb
    have hr9 := b_ratio hK hu hξ.1.le hξ.2.le hru 9 (by norm_num)
    rw [e]
    constructor
    · calc 9 / 10 * (r * (105 * Real.sqrt (K / u) ^ 9 / (16 * K ^ 4)))
          ≤ r * ((1 - 2 * (1 / 100)) * (105 * ((100 / 101) ^ 5 * Real.sqrt (K / u) ^ 9) / (16 * K ^
              4))) := by
            rw [show r * ((1 - 2 * (1 / 100)) * (105 * ((100 / 101) ^ 5 * Real.sqrt (K / u) ^ 9) /
              (16 * K ^ 4))) = (1 - 2 * (1 / 100)) * (100 / 101) ^ 5 *
              (r * (105 * Real.sqrt (K / u) ^ 9 / (16 * K ^ 4))) by ring]
            exact mul_le_mul_of_nonneg_right c0 (by positivity)
        _ ≤ r * ((1 - 2 * (1 / 100)) * (105 * Real.sqrt (K / ξ) ^ 9 / (16 * K ^ 4))) := by
            gcongr; exact hr9.1
        _ ≤ r * dR4 K h (dX K h ξ) := mul_le_mul_of_nonneg_left hb.1 hr.le
    · calc r * dR4 K h (dX K h ξ) ≤ r * ((1 + 2 * (1 / 100)) * (105 * Real.sqrt (K / ξ) ^ 9 / (16 *
        K ^ 4))) :=
            mul_le_mul_of_nonneg_left hb.2 hr.le
        _ ≤ r * (21 / 20 * (105 * Real.sqrt (K / u) ^ 9 / (16 * K ^ 4))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul c1 (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr9.2 (by norm_num)) (by positivity)) (by positivity)
              (by norm_num)) hr.le
        _ = 21 / 20 * (r * (105 * Real.sqrt (K / u) ^ 9 / (16 * K ^ 4))) := by ring

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
