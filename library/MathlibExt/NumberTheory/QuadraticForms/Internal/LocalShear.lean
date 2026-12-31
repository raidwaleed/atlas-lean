/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalPeriod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A local test for a progression of fourth coordinates

Write `w = h z`. For every such `z` translate by `z v`, where `T v + h b` has the
prescribed class modulo the local precision. Only the coefficient of `z²` in the new
constant term depends on the last diagonal entry of the bordered matrix.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal

local notation "Vec3" => Fin 3 → ℤ
local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ

/- A translation and scale for one branch of a local residue calculation. -/
structure Shear where
  /- Required divisor of the last coordinate. -/
  h : ℤ
  /- Translating vector, to be multiplied by the quotient. -/
  v : Vec3
  /- Unit scaling the linear coefficient, zero for the homogeneous table. -/
  a : ℤ
  /- Reduced period of the residue mask. -/
  r : ℕ

namespace Shear

/- The linear term disappears in the homogeneous branch, where unit scaling is unnecessary. -/
def scale (C : Shear) (z : ℤ) : ℤ := if C.a = 0 then 1 else z * C.a

/- The coefficient of the square of the quotient in half of `A.value`, after translating the
ternary form. -/
def cost (C : Shear) (A : Extension) : ℤ :=
  Receiver.val A.T C.v / 2 + C.h * Keys.dot A.b C.v + A.t * C.h ^ 2

/- All checks which do not depend on the target, quotient or final diagonal entry. -/
def check (C : Shear) (L : LocalTable) (T : Gram3) (b : Vec3) : Bool :=
  L.periodic C.r && decide (2 ∣ Receiver.val T C.v) && Receiver.every fun i =>
    decide ((L.modulus : ℤ) ∣ Receiver.row T C.v i + C.h * b i - C.a * L.b i) &&
      decide (C.a ≠ 0 ∨ L.b i = 0)

/- The only remaining conditions on the unit at the quotient in question. -/
def unit (C : Shear) (L : LocalTable) (z : ℤ) : Bool :=
  let a := C.scale z
  decide (IsCoprime (L.p : ℤ) a ∧ IsCoprime (L.modulus : ℤ) a ∧ (C.r : ℤ) ∣ a ^ 2 - 1)

/- Local solubility is read off by a single bit after the translation. -/
def hit (C : Shear) (L : LocalTable) (A : Extension) (m : ℕ) (z : ℤ) : Bool :=
  C.unit L z && L.mask.testBit (((m : ℤ) - C.cost A * z ^ 2) % C.r).toNat

private theorem cost_eq {C : Shear} {A : Extension} (h : 2 ∣ Receiver.val A.T C.v) (z : ℤ) :
    A.value (z • C.v) (C.h * z) = 2 * (C.cost A * z ^ 2) := by
  have hc := Receiver.val_eq A.T C.v
  have hd := Keys.dot_eq A.b C.v
  have he := Int.mul_ediv_cancel' h
  simp only [Extension.value, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    cost, hd, ← hc]
  linear_combination -z ^ 2 * he

/- Success of the scaled test supplies the original local solution. -/
theorem soluble {C : Shear} {L : LocalTable} [Fact L.p.Prime] {A : Extension}
    (hl : L.check A.T = true) (hs : A.T.IsSymm) (hc : C.check L A.T A.b = true)
    {m : ℕ} {z : ℤ} (h : C.hit L A m z = true) : A.solubleAt L.p m (C.h * z) := by
  simp only [check, Bool.and_eq_true, Receiver.every_iff, decide_eq_true_eq] at hc
  simp only [hit, unit, Bool.and_eq_true, decide_eq_true_eq] at h
  refine LocalTable.of_period hl hs hc.1.1 h.1.1 h.1.2.1 h.1.2.2 (v := z • C.v) ?_ ?_ h.2
  · intro i
    obtain ⟨hd, ha⟩ := hc.2 i
    rw [Receiver.row_eq] at hd
    have hm : C.scale z * L.b i = z * (C.a * L.b i) := by
      rw [scale]
      split
      next h0 => rw [ha.resolve_left (not_not.mpr h0)]; ring
      next => ring
    rw [hm, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    convert hd.mul_left z using 1
    ring
  · rw [cost_eq hc.1.2]
    ring

end Shear

end NumberTheory.QuadraticForms.Internal
