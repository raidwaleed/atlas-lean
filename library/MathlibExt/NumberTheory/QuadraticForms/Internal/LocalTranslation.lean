/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalSlope
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reusing local certificates after a translation and a unit scaling

The trial directions and Hensel data for a single linear coefficient vector can serve
many bordered matrices. Replace the three variables by `v + a x`. The new linear
coefficients need only agree modulo the precision of the local certificate. As in
`LocalSlope`, coefficients and derivatives are those of half of `A.value`.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal

local notation "Vec3" => Fin 3 → ℤ
local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ

/- A local solution certificate for a ternary quadratic polynomial with a linear term. -/
structure Probe where
  /- Approximate solution. -/
  x : Vec3
  /- Correction direction. -/
  u : Vec3
  /- Factor removed from the derivative. -/
  g : ℤ
  /- Factor multiplying the correction variable. -/
  e : ℤ
  /- Target residue. -/
  n : ℤ

namespace Probe

/- The local precision needed for this certificate. -/
def precision (R : Probe) (p : ℕ) : ℤ := R.g * R.e * p

/- The trial is valid for a linear coefficient `b` and every lift of its target. -/
def correct (R : Probe) (T : Gram3) (b : Vec3) (p : ℕ) (Q : ℤ) : Prop :=
  let B := Extension.mk T b 0
  R.precision p ∣ Q ∧ R.g * p ∣ Q ∧ 2 * R.g ∣ (R.u ⬝ᵥ T *ᵥ R.u) * R.e ∧
    R.g ∣ B.slope R.x R.u 1 ∧ ¬R.g * p ∣ B.slope R.x R.u 1 ∧
    2 * R.precision p ∣ B.value R.x 1 - 2 * R.n

private theorem lin {d : ℤ} {x y : Vec3} (h : ∀ i, d ∣ x i - y i) (z : Vec3) :
    d ∣ z ⬝ᵥ x - z ⬝ᵥ y := by
  rw [← dotProduct_sub]
  exact Finset.dvd_sum fun i _ => (h i).mul_left (z i)

private theorem slope_shift {A : Extension} {w a d : ℤ} {b v : Vec3}
    (h : ∀ i, d ∣ (A.T *ᵥ v) i + w * A.b i - a * b i) (x u : Vec3) :
    d ∣ A.slope (v + a • x) u w - a * (Extension.mk A.T b 0).slope x u 1 := by
  have hh := lin (x := A.T *ᵥ v + w • A.b) (y := a • b) h u
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm u A.b,
    dotProduct_comm u b] at hh
  convert hh using 1
  simp only [Extension.slope, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  ring

private theorem value_shift {A : Extension} (hs : A.T.IsSymm) {w a d : ℤ} {b v : Vec3}
    (h : ∀ i, d ∣ (A.T *ᵥ v) i + w * A.b i - a * b i) (x : Vec3) :
    2 * d ∣ A.value (v + a • x) w - A.value v w - a ^ 2 * (Extension.mk A.T b 0).value x 1 := by
  have hh := lin (x := A.T *ᵥ v + w • A.b) (y := a • b) h x
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm x A.b,
    dotProduct_comm x b] at hh
  convert mul_dvd_mul_left 2 (hh.mul_left a) using 1
  simp only [Extension.value, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hs.dotProduct_mulVec_comm (x := v) (y := x)]
  ring

/- Apply the same lifted witness to every congruent translated and scaled input. -/
theorem apply {R : Probe} {A : Extension} {p : ℕ} [Fact p.Prime] {b v : Vec3} {Q a w : ℤ}
    {m : ℕ} (hc : R.correct A.T b p Q) (hs : A.T.IsSymm) (hu : IsCoprime (p : ℤ) a)
    (hlin : ∀ i, Q ∣ (A.T *ᵥ v) i + w * A.b i - a * b i)
    (hm : 2 * Q ∣ A.value v w + 2 * a ^ 2 * R.n - 2 * m) : A.solubleAt p m w := by
  obtain ⟨h1,h2,hd,hg,hb,hv⟩ := hc
  have ht := h2.trans (slope_shift hlin R.x R.u)
  have ht' := (dvd_mul_right R.g (p : ℤ)).trans ht
  refine Extension.solubleAt_of_scaled_slope hs (v + a • R.x) R.u R.g R.e hd ?_ ?_ ?_
  · simpa only [sub_add_cancel] using dvd_add ht' (hg.mul_left a)
  · intro hbad
    have hh := dvd_sub hbad ht
    rw [sub_sub_cancel] at hh
    apply hb
    obtain ⟨c, d, he⟩ := hu
    convert dvd_add ((mul_dvd_mul_right hg (p : ℤ)).mul_left c) (hh.mul_left d) using 1
    linear_combination -(Extension.mk A.T b 0).slope R.x R.u 1 * he
  · have hh := (mul_dvd_mul_left 2 h1).trans (dvd_add (value_shift hs hlin R.x) hm)
    unfold precision at hh hv
    rw [← mul_assoc, ← mul_assoc] at hh hv
    convert dvd_add hh (hv.mul_left (a ^ 2)) using 1
    ring

end Probe

end NumberTheory.QuadraticForms.Internal
