/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Arithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# Unary addresses in polynomial-time list constructions

Convert a unary counter to the canonical binary encoding and map a function of a unary
index over an initial segment. The map can also depend on the original input.
-/

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Polynomial

variable {α : Type} [BitstringEncoding α]

/-- A polynomial-time unary natural number can also be output in binary. -/
public theorem UPoly.binaryOutput {n : α → ℕ} (hn : UPoly n) : IsPolyTime n :=
  isPolyTime_congr (IsPolyTime.comp hn PolyRaw.length.isPolyTime) fun _ => List.length_replicate

variable [Inhabited α] [PolyDecode α]

/-- Suppose the input type `α` has a bitstring encoding, a default element and polynomial-time
recognition and decoding with that default. Evaluating a fixed natural polynomial at a unary
polynomial-time argument on `α` gives a unary polynomial-time result. -/
public theorem UPoly.evalPolynomial {n : α → ℕ} (hn : UPoly n) (p : Polynomial ℕ) :
    UPoly fun a => p.eval (n a) := by
  induction p using Polynomial.induction_on with
  | C c => simpa only [eval_C] using (upoly_const (α := α) c)
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial c i hi => simpa only [pow_succ, ← mul_assoc, eval_mul, eval_X] using hi.mul hn

/-- Suppose the input type `α` and output element type `β` each have a bitstring encoding,
a default element and polynomial-time recognition and decoding with that default. Mapping a
function polynomial-time jointly in the input and a unary index over the range of a unary
polynomial-time bound produces a list of elements of `β` in polynomial time. -/
public theorem isPolyTime_map_unary_range {β : Type} [BitstringEncoding β] [Inhabited β]
    [PolyDecode β] {n : α → ℕ} {f : α → ℕ → β} (hn : UPoly n)
    (hf : IsPolyTime fun q : α × List Unit => f q.1 q.2.length) :
    IsPolyTime fun a => (List.range (n a)).map (f a) := by
  refine isPolyTime_congr (isPolyTime_map (g := fun a u => f a u.length)
    (isPolyTime_urange hn) hf) (fun a => ?_)
  simp only [List.map_map, Function.comp_def, List.length_replicate]

end Cslib.Complexity.PolynomialEncoding
