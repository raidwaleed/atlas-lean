/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.ReduceReceiver
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Neighbour moves as divisibility constraints

For an integral vector `y`, the rational move `P/p` is legal exactly when `P y` vanishes
modulo `p`. A divisor common to the coordinates therefore allows a direct move at
that denominator when a checked arrow to the target is available.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Vec3" => Fin 3 → ℤ

/- A move to the indicated vertex is represented by an integral numerator and a denominator. -/
structure Arrow (ι : Type) where
  /- The destination in the finite family of forms. -/
  dst : ι
  /- The positive denominator, also used as the modulus. -/
  p : ℤ
  /- The numerator of the change of coordinates. -/
  mat : Gram3

variable {ι : Type} {A : Extension} {m : ℕ} {w : ℤ} {B : Gram3}

/- Data retained through every move at an odd prime, even after the optional common factor is
consumed. After a move at two only `Dyadic.OddPoint` remains. -/
def Point (A : Extension) (m : ℕ) (w : ℤ) (B : Gram3) (y : Vec3) : Prop :=
  A.lifted w B y ∧ y ⬝ᵥ B *ᵥ y = -A.T.det * A.residual m w

/- A vector of the required norm carrying a transported residue has reached the target form. When
the mark is unique, `Extension.marked_of_return` corrects its residue to the mark itself. -/
def Returned (A : Extension) (m : ℕ) (w : ℤ) : Prop := ∃ y, Point A m w A.T y

/- The numerator implements a scaled isometry with denominator prime to the determinant. -/
def Arrow.valid (e : Arrow ι) (T : ι → Gram3) (B : Gram3) (d : ℤ) : Prop :=
  0 < e.p ∧ IsCoprime e.p d ∧ e.matᵀ * T e.dst * e.mat = e.p ^ 2 • B

/- The move can be made integrally at this vector. -/
def Arrow.usable (e : Arrow ι) (y : Vec3) : Prop := ∀ i, e.p ∣ (e.mat *ᵥ y) i

/- A valid move made at a vector in its kernel gives another vector with these data. -/
theorem Arrow.apply {e : Arrow ι} {T : ι → Gram3} {y : Vec3}
    (hv : e.valid T B A.T.det) (hy : Point A m w B y) (hu : e.usable y) :
    ∃ z : Vec3, e.mat *ᵥ y = e.p • z ∧ Point A m w (T e.dst) z := by
  choose z hz using hu
  have he : e.mat *ᵥ y = e.p • z := funext hz
  obtain ⟨hmark, hnorm⟩ := hy.1.step hv.1 hv.2.1 hv.2.2 he
  exact ⟨z, he, hmark, hnorm.trans hy.2⟩

/- A common divisor of all three coordinates makes every move with that denominator legal. -/
theorem Arrow.usable_of_divisor {e : Arrow ι} {y : Vec3} (h : ∀ i, e.p ∣ y i) :
    e.usable y := map_dvd e.mat h

/- The target can be reached immediately at a prime known to divide the integral vector. -/
theorem direct {e : Arrow ι} {T : ι → Gram3} {l : ℤ} (h : A.carries m w l B)
    (he : e.valid T B A.T.det) (hl : e.p = l) (ht : T e.dst = A.T) : Returned A m w := by
  obtain ⟨y, hy, hq, hd⟩ := h.2.2.2
  have hu : e.usable y := Arrow.usable_of_divisor fun i => hl.symm ▸ hd i
  obtain ⟨z, _, hz⟩ := Arrow.apply he (y := y) ⟨hy, hq⟩ hu
  rw [ht] at hz
  exact ⟨z,hz⟩

end NumberTheory.QuadraticForms.Internal.Neighbour
