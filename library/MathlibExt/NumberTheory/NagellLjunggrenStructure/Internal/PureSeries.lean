/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section
open Finset PowerSeries

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {ι K : Type*} [Field K] [CharZero K]

-- The branch of (1 − zT)^(e/l) with constant term 1.
@[expose] public def atom (l : ℕ) (z : K) (e : ℤ) : PowerSeries K :=
  PowerSeries.mk fun n ↦ Ring.choose ((e : K) / l) n * (-z) ^ n

public theorem coeff_atom (l : ℕ) (z : K) (e : ℤ) (n : ℕ) :
    coeff n (atom l z e) = Ring.choose ((e : K) / l) n * (-z) ^ n := by
  rw [atom, coeff_mk]

-- The falling-product formula in the coefficient field.
public theorem factorial_choose (z : K) (n : ℕ) :
    (n.factorial : K) * Ring.choose z n = ∏ j ∈ range n, (z - j) := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    ← descPochhammer_eval_eq_prod_range, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval,
    descPochhammer_eval_eq_ascPochhammer]

public theorem scaled_atom {l : ℕ} (hl : l ≠ 0) (z : K) (e : ℤ) (n : ℕ) :
    (l : K) ^ n * n.factorial * coeff n (atom l z e) =
      (∏ j ∈ range n, ((e : K) - j * (l : K))) * (-z) ^ n := by
  rw [coeff_atom, ← mul_assoc, mul_assoc ((l : K) ^ n), factorial_choose]
  congr 1
  rw [show (l : K) ^ n = ∏ _j ∈ range n, (l : K) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hl), mul_comm]

variable [Fintype ι]

-- Product of the branches (1 − zᵢT)^(eᵢ/l), for integers eᵢ.
@[expose] public def F (l : ℕ) (z : ι → K) (e : ι → ℤ) : PowerSeries K :=
  ∏ i, atom l (z i) (e i)

@[expose] public def value (l : ℕ) (z : ι → ℂ) (e : ι → ℤ) (t : ℂ) : ℂ :=
  ∏ i, (1 - z i * t) ^ ((e i : ℂ) / l)

public theorem value_pow {l : ℕ} (hl : l ≠ 0) (z : ι → ℂ) (e : ι → ℤ) (t : ℂ) :
    value l z e t ^ l = ∏ i, (1 - z i * t) ^ e i := by
  rw [value, ← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← Complex.cpow_mul_nat, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hl), Complex.cpow_intCast]

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
