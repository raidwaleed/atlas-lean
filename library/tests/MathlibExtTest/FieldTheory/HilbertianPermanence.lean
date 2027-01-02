/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.FieldTheory.Hilbertian.ThinSetPermanence
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Tests for permanence of Hilbert irreducibility

Test a finite extension of the rationals, an extension of positive transcendence degree,
and the thin-set implication for the equation `t - X²` with finite exclusions.
-/

open Polynomial MathlibExt
open scoped nonZeroDivisors
open MathlibExt.NumberTheory.OdoniArborealConjectureAMR126Problem0008Wanted (IsHilbertian)

namespace MathlibExtTest.HilbertianPermanence

example (K : Type*) [Field K] [NumberField K] : IsHilbertian K :=
  (hilbertian_of_fg (IntermediateField.fg_top ℚ K)).isHilbertian

example {k : Type*} [Field k] [CharZero k] (hk : Hilbertian k) : Hilbertian (RatFunc k) := by
  have : Algebra.EssFiniteType k[X] (RatFunc k) := .of_isLocalization _ k[X]⁰
  have : Algebra.EssFiniteType k (RatFunc k) := .comp k k[X] (RatFunc k)
  exact hk.of_fg (IntermediateField.fg_top k (RatFunc k))

example {K L : Type*} [Field K] [Field L] (e : K ≃+* L) : Hilbertian K ↔ Hilbertian L :=
  ⟨Hilbertian.of_equiv e, Hilbertian.of_equiv e.symm⟩

example {k : Type*} [Field k] [CharZero k] (hk : Hilbertian k) (E : Finset k) :
    ∃ a : k, a ∉ E ∧ ∀ x : k, a ≠ x ^ 2 := by
  let P : k[X][X] := C X - X ^ 2
  have hp : Irreducible P := by
    have h := (irreducible_X_sub_C ((X : k[X]) ^ 2)).map Bivariate.swap
    rw [map_sub, Bivariate.swap_Y, Bivariate.swap_C, Polynomial.map_pow, Polynomial.map_X] at h
    exact h
  have hd : 2 ≤ P.natDegree := by
    unfold P
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X_pow]
  obtain ⟨a, ha, h⟩ := hk.isHilbertian {P} (by simpa using And.intro hp hd) E
  refine ⟨a, ha, fun x ↦ ?_⟩
  simpa [P, sub_ne_zero] using h P (Finset.mem_singleton_self _) x

end MathlibExtTest.HilbertianPermanence
