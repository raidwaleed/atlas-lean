/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.MarkedTernary
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A one-coordinate local test for an integral extension

The equation is `A.value x w / 2 = m`. The derivative and the error below are those of this
equation, that is, half of those of `A.value x w = 2 * m`. The factor matters at two.

A trial vector need not have a unit derivative. If the selected derivative is `g` times
a unit and the error is a multiple of `p g²`, correcting the coordinate by `g t` leaves
a polynomial with a simple root at zero modulo `p`. We divide the equation, rather than
the coordinates, by the common factor. This works at two as well as at odd primes.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Extension

local notation "Vec3" => Fin 3 → ℤ

/- Half the linear coefficient of `A.value` for a displacement in direction `u`. -/
def slope (A : Extension) (x u : Vec3) (w : ℤ) : ℤ :=
  u ⬝ᵥ A.T *ᵥ x + w * (A.b ⬝ᵥ u)

private theorem simple_zero {p : ℕ} [Fact p.Prime] (a b c : ℤ) (hb : ¬ (p : ℤ) ∣ b)
    (hc : (p : ℤ) ∣ c) : ∃ t : ℤ_[p], (a : ℤ_[p]) * t ^ 2 + b * t + c = 0 := by
  have h1 : ‖(b : ℤ_[p])‖ = 1 := le_antisymm (PadicInt.norm_le_one _)
    (not_lt.mp (mt (PadicInt.norm_int_lt_one_iff_dvd b).mp hb))
  let f : Polynomial ℤ_[p] := .C (a : ℤ_[p]) * .X ^ 2 + .C (b : ℤ_[p]) * .X + .C (c : ℤ_[p])
  have hf : f.aeval (0 : ℤ_[p]) = c := by simp [f]
  have hdf : f.derivative.aeval (0 : ℤ_[p]) = b := by simp [f]
  obtain ⟨t, ht, -⟩ := hensels_lemma (F := f) (a := (0 : ℤ_[p])) (by
    rw [hf, hdf, h1, one_pow]; exact (PadicInt.norm_int_lt_one_iff_dvd c).mpr hc)
  exact ⟨t, by simpa [f] using ht⟩

private theorem line_eval {R : Type*} [CommRing R] {A : Extension} (hs : A.T.IsSymm)
    (x u : Vec3) (w : ℤ) (t : R) :
    let y := (fun i => (x i : R)) + t • (fun i => (u i : R))
    y ⬝ᵥ (A.T.map fun a => (a : R)) *ᵥ y + 2 * (w : R) * ((fun i => (A.b i : R)) ⬝ᵥ y) +
      2 * A.t * (w : R) ^ 2 =
      ((u ⬝ᵥ A.T *ᵥ u : ℤ) : R) * t ^ 2 + 2 * (A.slope x u w : R) * t + (A.value x w : R) := by
  let T := A.T.map fun a => (a : R)
  have hs' : T.IsSymm := hs.map fun a => (a : R)
  have coe (v z : Vec3) : ((v ⬝ᵥ A.T *ᵥ z : ℤ) : R) =
      (fun i => (v i : R)) ⬝ᵥ T *ᵥ (fun i => (z i : R)) := by
    simp only [T, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul]
  have pair (v : Vec3) : ((A.b ⬝ᵥ v : ℤ) : R) =
      (fun i => (A.b i : R)) ⬝ᵥ (fun i => (v i : R)) := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul]
  unfold T at hs' coe
  dsimp only
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, slope, value, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, coe, pair, hs'.dotProduct_mulVec_comm (x := fun i => (x i : R))
      (y := fun i => (u i : R))]
  ring

/- A displacement `e t` also works when the quadratic coefficient absorbs part of
 the scale of the derivative. For a radical direction we can often take `e = 1`. -/
theorem solubleAt_of_scaled_slope {A : Extension} (hs : A.T.IsSymm) {p : ℕ} [Fact p.Prime]
    {m : ℕ} {w : ℤ} (x u : Vec3) (g e : ℤ) (ha : 2 * g ∣ (u ⬝ᵥ A.T *ᵥ u) * e)
    (hg : g ∣ A.slope x u w) (hb : ¬g * p ∣ A.slope x u w)
    (hc : 2 * g * e * p ∣ A.value x w - 2 * m) : A.solubleAt p m w := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hg⟩ := hg
  obtain ⟨c,hc⟩ := hc
  have hunit : ¬ (p : ℤ) ∣ b := by
    intro hd
    exact hb (hg.symm ▸ mul_dvd_mul_left g hd)
  obtain ⟨t, ht⟩ := simple_zero a b ((p : ℤ) * c) hunit (dvd_mul_right _ _)
  refine ⟨(fun i => (x i : ℤ_[p])) + ((e : ℤ_[p]) * t) • (fun i => (u i : ℤ_[p])), ?_⟩
  have ha' := congrArg (fun z : ℤ => (z : ℤ_[p])) ha
  rw [line_eval hs, hg, sub_eq_iff_eq_add.mp hc]
  push_cast at ht ha' ⊢
  linear_combination 2 * (g : ℤ_[p]) * e * ht + (e : ℤ_[p]) * t ^ 2 * ha'

/- A sufficiently accurate integral root with a controlled derivative gives a local point. -/
private theorem solubleAt_of_slope {A : Extension} (hs : A.T.IsSymm) {p : ℕ} [Fact p.Prime]
    {m : ℕ} {w : ℤ} (x u : Vec3) (g : ℤ) (ha : 2 ∣ u ⬝ᵥ A.T *ᵥ u)
    (hg : g ∣ A.slope x u w) (hb : ¬g * p ∣ A.slope x u w)
    (hc : 2 * g ^ 2 * p ∣ A.value x w - 2 * m) : A.solubleAt p m w := by
  rw [sq, ← mul_assoc] at hc
  exact solubleAt_of_scaled_slope hs x u g g (mul_dvd_mul_right ha g) hg hb hc

/- The single-coordinate version used for testing residue classes. -/
theorem solubleAt_of_coordinate {A : Extension} (hs : A.T.IsSymm) (he : ∀ i, 2 ∣ A.T i i)
    {p : ℕ} [Fact p.Prime] {m : ℕ} {w : ℤ} (x : Vec3) (j : Fin 3) (g : ℤ)
    (hg : g ∣ (A.T *ᵥ x) j + w * A.b j) (hb : ¬g * p ∣ (A.T *ᵥ x) j + w * A.b j)
    (hc : 2 * g ^ 2 * p ∣ A.value x w - 2 * m) : A.solubleAt p m w := by
  refine solubleAt_of_slope hs x (Pi.single j 1) g ?_ ?_ ?_ hc
  · simpa using he j
  · simpa [slope] using hg
  · simpa [slope] using hb

end NumberTheory.QuadraticForms.Internal.Extension
