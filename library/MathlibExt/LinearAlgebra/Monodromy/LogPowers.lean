/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Kernels and images of powers of the monodromy logarithm

`Module.End.ker_range_pow_monodromy_log` compares the powers of the logarithm with the
corresponding powers of the difference from the identity.
-/

namespace Module.End

/-- Let `T` act on a rational vector space of arbitrary dimension, and put `A = T - 1`.
If `b ≥ 1` and `A ^ b = 0`, let `N` be the logarithm of `T` truncated to degrees `1` through
`b - 1`. For every natural number `r`, including zero, `N ^ r` and `A ^ r` have the same
kernel and the same range. The identity on the original space induces a linear equivalence
between the quotients by these ranges. -/
public theorem ker_range_pow_monodromy_log {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : Module.End ℚ V) :
    let A := T - 1
    ∀ b : ℕ, 1 ≤ b → A ^ b = 0 →
      let N := ∑ i ∈ Finset.range b, if i = 0 then 0 else ((-1 : ℚ) ^ (i + 1) / i) • A ^ i
      ∀ r : ℕ, LinearMap.ker (N ^ r) = LinearMap.ker (A ^ r) ∧
        LinearMap.range (N ^ r) = LinearMap.range (A ^ r) ∧
        ∃ e : (V ⧸ LinearMap.range (N ^ r)) ≃ₗ[ℚ] V ⧸ LinearMap.range (A ^ r),
          ∀ v : V, e (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := by
  intro A b hb hnil
  obtain _ | k := b
  · cases hb
  intro N r
  let c (i : ℕ) := (-1 : ℚ) ^ (i + 1) / i
  let B := ∑ i ∈ Finset.range k, c (i + 1 + 1) • A ^ i
  have hN : N = A * (1 + A * B) := by
    -- Appending the vanishing term of degree `k + 1` also covers the cutoff `b = 1`.
    let f (i : ℕ) := if i = 0 then 0 else c i • A ^ i
    have he : N = ∑ i ∈ Finset.range (k + 1 + 1), f i := by
      rw [Finset.sum_range_succ]
      simp [f, hnil, N, c]
    rw [he, Finset.sum_range_succ', Finset.sum_range_succ' _ k, mul_add, add_comm (A * 1)]
    simp [f, B, c, Finset.mul_sum, mul_smul_comm, ← pow_succ']
  have hB : Commute A B :=
    Commute.sum_right _ _ _ fun i _ ↦ (Commute.self_pow A i).smul_right _
  have hu := (hB.isNilpotent_mul_right ⟨k + 1, hnil⟩).isUnit_one_add
  have hbij := (Module.End.isUnit_iff _).mp (hu.pow r)
  have hc := (Commute.one_right A).add_right ((Commute.refl A).mul_right hB)
  have hr : LinearMap.range (N ^ r) = LinearMap.range (A ^ r) := by
    rw [hN, hc.mul_pow, Module.End.mul_eq_comp]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hbij.surjective)
  refine ⟨?_, hr, Submodule.quotEquivOfEq _ _ hr, Submodule.quotEquivOfEq_mk _ _ hr⟩
  rw [hN, hc.eq, hc.symm.mul_pow, Module.End.mul_eq_comp]
  exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hbij.injective)

end Module.End
