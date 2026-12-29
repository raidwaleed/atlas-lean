/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.FieldTheory.Finite.Basic

/-!
# A field with four binary coordinates

The coordinates are the coefficients in the basis `1, z, z², z³`, where `z⁴ = z + 1`.
Using separate Boolean coordinates lets us carry out the same multiplication on many entries
at once by operating on four bit planes.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.PackedElimination

/-- Binary coefficients of a polynomial of degree at most three, lowest degree first. -/
structure Scalar where
  /-- Constant term. -/
  a : Bool
  /-- Coefficient of `z`. -/
  b : Bool
  /-- Coefficient of `z²`. -/
  c : Bool
  /-- Coefficient of `z³`. -/
  d : Bool
  deriving DecidableEq

namespace Scalar

/-- Zero has all four coefficients equal to `false`. -/
instance instZero : Zero Scalar := ⟨⟨false, false, false, false⟩⟩

/-- One has constant coefficient `true` and all other coefficients `false`. -/
instance instOne : One Scalar := ⟨⟨true, false, false, false⟩⟩

/-- Each scalar is its own additive inverse. -/
instance instNeg : Neg Scalar := ⟨id⟩

/-- Add scalars by taking the exclusive or of corresponding coefficients. -/
instance instAdd : Add Scalar where
  add x y := ⟨x.a ^^ y.a, x.b ^^ y.b, x.c ^^ y.c, x.d ^^ y.d⟩

/-- Multiply binary polynomials and reduce the product using `z⁴ = z + 1`. -/
instance instMul : Mul Scalar where
  mul x y :=
    let t₀ := x.a && y.a
    let t₁ := (x.a && y.b) ^^ (x.b && y.a)
    let t₂ := (x.a && y.c) ^^ (x.b && y.b) ^^ (x.c && y.a)
    let t₃ := (x.a && y.d) ^^ (x.b && y.c) ^^ (x.c && y.b) ^^ (x.d && y.a)
    let t₄ := (x.b && y.d) ^^ (x.c && y.c) ^^ (x.d && y.b)
    let t₅ := (x.c && y.d) ^^ (x.d && y.c)
    let t₆ := x.d && y.d
    ⟨t₀ ^^ t₄, t₁ ^^ t₄ ^^ t₅, t₂ ^^ t₅ ^^ t₆, t₃ ^^ t₆⟩

/-- The inverse of `x` is `x² · x⁴ · x⁸`, so the inverse of zero is zero. -/
instance instInv : Inv Scalar where
  inv x :=
    let u := x * x
    let v := u * u
    u * v * (v * v)

private local instance instDecidableForall (p : Scalar → Prop) [DecidablePred p] :
    Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b c d : Bool, p ⟨a, b, c, d⟩)
    ⟨fun h ⟨a, b, c, d⟩ => h a b c d, fun h a b c d => h ⟨a, b, c, d⟩⟩

set_option maxHeartbeats 4000000 in
-- Check the ternary field identities on all 4096 triples.
/-- The field of sixteen elements represented by binary polynomials modulo `z⁴ + z + 1`. -/
instance instField : Field Scalar :=
  Field.ofMinimalAxioms Scalar (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨0, 1, by decide⟩

/-- The field of four-bit scalars has characteristic two. -/
instance instCharP : CharP Scalar 2 :=
  (CharP.charP_iff_prime_eq_zero (R := Scalar) Nat.prime_two).2 rfl

/-- Decode the low four bits of a natural number, with bit zero giving the constant term. -/
def decode (n : ℕ) : Scalar :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3⟩

/-- By `FiniteField.pow_card`, the eighth power is a square root of every scalar. -/
theorem sqrt_sq : ∀ x : Scalar, (x ^ 8) ^ 2 = x := by
  let _ : Fintype Scalar := Fintype.ofEquiv (Bool × Bool × Bool × Bool)
    ⟨fun (a, b, c, d) => ⟨a, b, c, d⟩, fun x => (x.a, x.b, x.c, x.d),
      fun _ => rfl, fun _ => rfl⟩
  intro x
  rw [← pow_mul, show 8 * 2 = Fintype.card Scalar by decide, FiniteField.pow_card]

end Scalar

end MathlibExt.LinearAlgebra.PackedElimination
