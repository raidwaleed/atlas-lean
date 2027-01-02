/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureSeries

open scoped ComplexConjugate
open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {ι : Type*} [Fintype ι] {l : ℕ} {z : ι → ℂ} {t : ℂ}

private theorem slit {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])

public theorem value_ne_zero (l : ℕ) (e : ι → ℤ) (ht : ∀ i, ‖z i * t‖ < 1) :
    value l z e t ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.mem_slitPlane_iff_arg.mp (slit (ht i))).2)

-- Adding exponent vectors and then removing integer carries preserves the chosen branches.
public theorem value_carry {a b e c : ι → ℤ} (hl : l ≠ 0) (ht : ∀ i, ‖z i * t‖ < 1)
    (hc : ∀ i, a i + b i = e i + (l : ℤ) * c i) :
    value l z a t * value l z b t = value l z e t * ∏ i, (1 - z i * t) ^ c i := by
  unfold value
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hw := (Complex.mem_slitPlane_iff_arg.mp (slit (ht i))).2
  have h : (a i : ℂ) + b i = e i + (l : ℂ) * c i := by exact_mod_cast hc i
  rw [← Complex.cpow_add _ _ hw, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ hw,
    ← add_div, h, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hl)]

-- The small evaluation parameters keep each base off the branch cut.
public theorem value_conj (l : ℕ) (e : ι → ℤ) (ht : ∀ i, ‖z i * t‖ < 1) :
    value l (fun i ↦ conj (z i)) e (conj t) = conj (value l z e t) := by
  unfold value
  rw [map_prod]
  apply prod_congr rfl
  intro i _
  simpa only [map_sub, map_mul, map_one, map_div₀, map_intCast, map_natCast] using
    Complex.conj_cpow (1 - z i * t) ((e i : ℂ) / l) (Complex.slitPlane_arg_ne_pi (slit (ht i)))

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
