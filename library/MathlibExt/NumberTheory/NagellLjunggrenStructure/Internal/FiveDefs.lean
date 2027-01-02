/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
open scoped NumberField ComplexConjugate
open NumberField IsCyclotomicExtension

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal
@[expose] public section

abbrev K := CyclotomicField 5 ℚ
abbrev R := 𝓞 K

structure Frame where
  z : R
  root : IsPrimitiveRoot z 5
  σ : R ≃+* R
  sq : σ z = z ^ 2
  f : R →+* ℂ
  inj : Function.Injective f
  cj : ∀ t, f (σ (σ t)) = conj (f t)
  prod : ∀ t, (((Algebra.norm ℤ t).natAbs : ℕ) : ℝ) = ‖f t‖ ^ 2 * ‖f (σ t)‖ ^ 2
  ram : ((Algebra.norm ℤ (z - 1)).natAbs : ℕ) = 5
  diff : ∀ t, z - 1 ∣ t - σ (σ t)

def ratio (c : ℕ) (w : ℂ) : ℂ := (if c = 1 then w else -w) / conj w

structure Split (F : Frame) (W : ℕ) (b : R) : Prop where
  nb : b ≠ 0
  norm : (Algebra.norm ℤ b).natAbs = W
  first : IsCoprime b (F.σ b)
  second : IsCoprime b (F.σ (F.σ b))
  third : IsCoprime b (F.σ (F.σ (F.σ b)))

structure Angles (X l : ℕ) (z u v : ℂ) : Prop where
  hz : IsPrimitiveRoot z 5
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  pow : ∃ m : ℕ, (l = 5 ∨ m = 0) ∧
    u ^ l = z ^ m * (((X : ℂ) - z) / ((X : ℂ) - conj z)) ∧
    v ^ l = (z ^ 2) ^ m * (((X : ℂ) - z ^ 2) / ((X : ℂ) - conj (z ^ 2)))

def mono (i : ℕ) (a b : ℤ) (z u v : ℂ) := z ^ i * u ^ a * v ^ b - 1

def det (i j k : ℕ) (z u v : ℂ) :=
  (1 + z ^ k) * (z ^ i * u ^ 3 * v - 1) - (z ^ j * u * v ^ 2 - 1)

def SmallMono (c W : ℕ) (z u v : ℂ) : Prop :=
  ∃ (i : ℕ) (a b : ℤ), (a ≠ 0 ∨ b ≠ 0) ∧
    (c : ℝ) * W ^ (a.natAbs + b.natAbs) * ‖mono i a b z u v‖ ^ 2 *
      ‖mono i a b (z ^ 2) v (conj u)‖ ^ 2 < 5

def SmallDet (c W : ℕ) (z u v : ℂ) : Prop :=
  ∃ i j k : ℕ, (c : ℝ) * W ^ 5 * ‖det i j k z u v‖ ^ 2 *
    ‖det i j k (z ^ 2) v (conj u)‖ ^ 2 < 5

end
end MetaMathlibExt.NagellLjunggrenStructure.Internal
