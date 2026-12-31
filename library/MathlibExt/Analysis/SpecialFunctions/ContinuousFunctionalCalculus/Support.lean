/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Positive support approximation by inverse square roots

The scalar function t²/(t+ε) differs from t by at most ε on nonnegative
inputs. The original continuous functional calculus carries its uniform
convergence to any positive element. Inverse-square-root sandwiches of the
square realize that same function. The exact square-root sandwich gives
the reverse square value. No support projection, polar decomposition or
representation is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set Filter
open scoped CStarAlgebra Topology

namespace CFC

private noncomputable def supportShift (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem supportShift_pos (n : ℕ) : 0 < supportShift n :=
  div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)

private theorem supportShift_tendsto : Tendsto supportShift atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private theorem regularizedSquare_error
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) : |t ^ 2 / (t + ε) - t| ≤ ε := by
  have hden : 0 < t + ε := add_pos_of_nonneg_of_pos ht hε
  have hformula : t ^ 2 / (t + ε) - t = -(ε * t / (t + ε)) := by
    field_simp [hden.ne']
    ring
  rw [hformula, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hε.le ht) hden.le)]
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg ε]

private theorem regularizedSquare_continuousOn
    {s : Set ℝ} (hs : ∀ t ∈ s, 0 ≤ t) (n : ℕ) :
    ContinuousOn (fun t => t ^ 2 / (t + supportShift n)) s :=
  (continuous_pow 2).continuousOn.div (continuous_id.add continuous_const).continuousOn
    (fun t ht => (add_pos_of_nonneg_of_pos (hs t ht) (supportShift_pos n)).ne')

private theorem inverseSqrt_continuousOn
    {s : Set ℝ} (hs : ∀ t ∈ s, 0 ≤ t) (n : ℕ) :
    ContinuousOn (fun t => Real.sqrt ((t + supportShift n)⁻¹)) s :=
  ((continuous_id.add continuous_const).continuousOn.inv₀
    (fun t ht => (add_pos_of_nonneg_of_pos (hs t ht) (supportShift_pos n)).ne')).sqrt

/-- The inverse square root functional-calculus sequence for positive support comparison. -/
noncomputable def inverseSqrtSequence
    {A : Type*} [CStarAlgebra A] (a : A) (n : ℕ) : A :=
  cfc (fun t : ℝ => Real.sqrt ((t + 1 / ((n : ℝ) + 1))⁻¹)) a

private theorem inverseSqrtSequence_sandwich_sq
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) (ha : 0 ≤ a) (n : ℕ) :
    star (inverseSqrtSequence a n) * a ^ 2 * inverseSqrtSequence a n =
      cfc (fun t : ℝ => t ^ 2 / (t + supportShift n)) a := by
  let f : ℝ → ℝ := fun t => Real.sqrt ((t + supportShift n)⁻¹)
  have hs : ∀ t ∈ spectrum ℝ a, 0 ≤ t := fun t ht => spectrum_nonneg_of_nonneg ha ht
  have hf : ContinuousOn f (spectrum ℝ a) := inverseSqrt_continuousOn hs n
  have hg : ContinuousOn (fun t : ℝ => t ^ 2) (spectrum ℝ a) := (continuous_pow 2).continuousOn
  have hself : star (cfc f a) = cfc f a := (IsSelfAdjoint.cfc (R := ℝ) (f := f) (a := a)).star_eq
  change star (cfc f a) * a ^ 2 * cfc f a = _
  rw [hself, ← cfc_pow_id (R := ℝ) a 2 (IsSelfAdjoint.of_nonneg ha)]
  calc
    cfc f a * cfc (fun t : ℝ => t ^ 2) a * cfc f a =
        cfc (fun t : ℝ => f t * t ^ 2 * f t) a := by
      rw [cfc_mul (fun t => f t * t ^ 2) f a (hf.mul hg) hf, cfc_mul f (fun t => t ^ 2) a hf hg]
    _ = cfc (fun t : ℝ => t ^ 2 / (t + supportShift n)) a := by
      apply cfc_congr
      intro t ht
      have hroot : (f t) ^ 2 = (t + supportShift n)⁻¹ :=
        Real.sq_sqrt (_root_.inv_nonneg.mpr (add_nonneg (hs t ht) (supportShift_pos n).le))
      calc
        f t * t ^ 2 * f t = t ^ 2 * (f t) ^ 2 := by ring
        _ = t ^ 2 * (t + supportShift n)⁻¹ := congrArg (fun z : ℝ => t ^ 2 * z) hroot
        _ = t ^ 2 / (t + supportShift n) := (div_eq_mul_inv _ _).symm

/-- The inverse square root sandwich of a positive square differs from the positive element by
at most `1 / (n + 1)` in norm. -/
theorem norm_inverseSqrtSequence_sandwich_sq_sub_le
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) (ha : 0 ≤ a) (n : ℕ) :
    ‖star (inverseSqrtSequence a n) * a ^ 2 * inverseSqrtSequence a n - a‖ ≤
      1 / ((n : ℝ) + 1) := by
  have hs (t : ℝ) (ht : t ∈ spectrum ℝ a) : 0 ≤ t := spectrum_nonneg_of_nonneg ha ht
  have h := cfc_sub (fun t : ℝ => t ^ 2 / (t + supportShift n)) (fun t => t) a
    (regularizedSquare_continuousOn hs n) continuous_id.continuousOn
  rw [cfc_id' ℝ a (IsSelfAdjoint.of_nonneg ha)] at h
  rw [inverseSqrtSequence_sandwich_sq a ha n, ← h]
  refine norm_cfc_le (show 0 ≤ 1 / ((n : ℝ) + 1) from (supportShift_pos n).le) ?_
  intro t ht
  rw [Real.norm_eq_abs]
  exact regularizedSquare_error (hs t ht) (supportShift_pos n)

/-- The inverse square root sandwiches of a positive square converge to the positive element. -/
theorem inverseSqrtSequence_sandwich_sq_tendsto
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) (ha : 0 ≤ a) :
    Tendsto (fun n => star (inverseSqrtSequence a n) * a ^ 2 * inverseSqrtSequence a n)
      atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by
      rw [dist_eq_norm]
      exact norm_inverseSqrtSequence_sandwich_sq_sub_le a ha n)
    supportShift_tendsto

/-- The exact square-root sandwich of a positive element is its original square. -/
theorem sqrt_sandwich_sq
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (a : A) (ha : 0 ≤ a) :
    star (sqrt a) * a * sqrt a = a ^ 2 := by
  rw [(sqrt_nonneg a).star_eq]
  calc
    sqrt a * a * sqrt a = sqrt a * (sqrt a * sqrt a) * sqrt a :=
      congrArg (fun z : A => sqrt a * z * sqrt a) (sqrt_mul_sqrt_self a ha).symm
    _ = (sqrt a * sqrt a) * (sqrt a * sqrt a) := by simp only [mul_assoc]
    _ = a ^ 2 := by rw [sqrt_mul_sqrt_self a ha, pow_two]

private theorem squareInverse_error
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    |(1 - t / (t + ε)) * t * (1 - t / (t + ε))| ≤ ε / 4 := by
  have hden : 0 < t + ε := add_pos_of_nonneg_of_pos ht hε
  have hRatio : 1 - t / (t + ε) = ε / (t + ε) := by
    field_simp [hden.ne']
    ring
  rw [hRatio]
  have hFormula : (ε / (t + ε)) * t * (ε / (t + ε)) = ε ^ 2 * t / (t + ε) ^ 2 := by
    calc
      _ = (ε / (t + ε)) ^ 2 * t := by ring
      _ = _ := by rw [div_pow, div_mul_eq_mul_div]
  rw [hFormula, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg ε) ht) (sq_nonneg (t + ε)))]
  apply (div_le_iff₀ (pow_pos hden 2)).mpr
  nlinarith only [mul_nonneg hε.le (sq_nonneg (t - ε))]

private theorem squareInverse_ratio_continuousOn
    {s : Set ℝ} (hs : ∀ t ∈ s, 0 ≤ t) (n : ℕ) :
    ContinuousOn (fun t => t / (t + supportShift n)) s :=
  continuous_id.continuousOn.div (continuous_id.add continuous_const).continuousOn
    (fun t ht => (add_pos_of_nonneg_of_pos (hs t ht) (supportShift_pos n)).ne')

private theorem squareInverse_continuousOn
    {s : Set ℝ} (hs : ∀ t ∈ s, 0 ≤ t) (n : ℕ) :
    ContinuousOn (fun t => (t + supportShift n)⁻¹) s :=
  (continuous_id.add continuous_const).continuousOn.inv₀
    (fun t ht => (add_pos_of_nonneg_of_pos (hs t ht) (supportShift_pos n)).ne')

/-- The actual left inverse-product sequence for an arbitrary element and its positive square. -/
noncomputable def leftSquareInverseSequence
    {A : Type*} [CStarAlgebra A] (a : A) (n : ℕ) : A :=
  a * cfc (fun t : ℝ => (t + 1 / ((n : ℝ) + 1))⁻¹) (star a * a)

/-- The left inverse-product approximation through the positive square has norm error at most
`√((1 / (n + 1)) / 4)`. -/
theorem norm_leftSquareInverseSequence_mul_sq_sub_le
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (a : A) (n : ℕ) :
    ‖leftSquareInverseSequence a n * (star a * a) - a‖ ≤
      Real.sqrt ((1 / ((n : ℝ) + 1)) / 4) := by
  let b : A := star a * a
  have hb : 0 ≤ b := star_mul_self_nonneg a
  have hSelf : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg hb
  have hs : ∀ t ∈ spectrum ℝ b, 0 ≤ t := fun t ht => spectrum_nonneg_of_nonneg hb ht
  let f : ℕ → ℝ → ℝ := fun n t => t / (t + supportShift n)
  let v : ℕ → A := fun n => cfc (f n) b
  let g : ℕ → A := fun n => cfc (fun t : ℝ => (t + supportShift n)⁻¹) b
  let d : ℕ → A := fun n => a - a * g n * b
  have hf (n : ℕ) : ContinuousOn (f n) (spectrum ℝ b) := squareInverse_ratio_continuousOn hs n
  have hg (n : ℕ) : ContinuousOn (fun t : ℝ => (t + supportShift n)⁻¹) (spectrum ℝ b) :=
    squareInverse_continuousOn hs n
  have hgb (n : ℕ) : g n * b = v n := by
    calc
      g n * b = g n * cfc (fun t : ℝ => t) b :=
        congrArg (fun z : A => g n * z) (cfc_id' ℝ b hSelf).symm
      _ = cfc (fun t : ℝ => (t + supportShift n)⁻¹ * t) b :=
        (cfc_mul (fun t : ℝ => (t + supportShift n)⁻¹) (fun t : ℝ => t) b
          (hg n) continuous_id.continuousOn).symm
      _ = v n := by
        apply cfc_congr
        intro t ht
        dsimp only [f]
        rw [div_eq_mul_inv, mul_comm]
  have hvStar (n : ℕ) : star (v n) = v n :=
    (IsSelfAdjoint.cfc (R := ℝ) (f := f n) (a := b)).star_eq
  have hOne (n : ℕ) : cfc (fun t : ℝ => 1 - f n t) b = 1 - v n := by
    rw [cfc_sub (fun _ : ℝ => 1) (f n) b continuous_const.continuousOn (hf n),
      cfc_const_one ℝ b hSelf]
  have hProduct (n : ℕ) : cfc (fun t : ℝ => (1 - f n t) * t * (1 - f n t)) b =
      (1 - v n) * b * (1 - v n) := by
    have hcont : ContinuousOn (fun t : ℝ => 1 - f n t) (spectrum ℝ b) :=
      continuous_const.continuousOn.sub (hf n)
    rw [cfc_mul (fun t : ℝ => (1 - f n t) * t) (fun t : ℝ => 1 - f n t) b
        (hcont.mul continuous_id.continuousOn) hcont,
      cfc_mul (fun t : ℝ => 1 - f n t) (fun t : ℝ => t) b hcont continuous_id.continuousOn,
      hOne n, cfc_id' ℝ b hSelf]
  have hd (n : ℕ) : d n = a * (1 - v n) := by
    calc
      d n = a - a * (g n * b) := by simp only [d, mul_assoc]
      _ = a - a * v n := congrArg (fun z : A => a - a * z) (hgb n)
      _ = a * (1 - v n) := by rw [mul_sub, mul_one]
  have hdd (n : ℕ) : star (d n) * d n = cfc (fun t : ℝ => (1 - f n t) * t * (1 - f n t)) b := by
    rw [hd n, star_mul, star_sub, star_one, hvStar n, hProduct n]
    dsimp only [b]
    simp only [mul_assoc]
  change ‖a * g n * b - a‖ ≤ Real.sqrt (supportShift n / 4)
  rw [norm_sub_rev]
  change ‖d n‖ ≤ Real.sqrt (supportShift n / 4)
  apply Real.le_sqrt_of_sq_le
  rw [pow_two, ← CStarRing.norm_star_mul_self, hdd n]
  refine norm_cfc_le (div_nonneg (supportShift_pos n).le (by norm_num)) fun t ht => ?_
  rw [Real.norm_eq_abs]
  exact squareInverse_error (hs t ht) (supportShift_pos n)

/-- Left products through the positive square converge to the original element. -/
theorem leftSquareInverseSequence_mul_sq_tendsto
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (a : A) :
    Tendsto (fun n => leftSquareInverseSequence a n * (star a * a)) atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hShift := supportShift_tendsto.div_const (4 : ℝ)
  rw [zero_div] at hShift
  have hSqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hShift
  change Tendsto (fun n => Real.sqrt (supportShift n / 4)) atTop (𝓝 (Real.sqrt 0)) at hSqrt
  rw [Real.sqrt_zero] at hSqrt
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by
      rw [dist_eq_norm]
      exact norm_leftSquareInverseSequence_mul_sq_sub_le a n)
    hSqrt

end CFC
