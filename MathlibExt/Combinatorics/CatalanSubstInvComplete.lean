/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Catalan generating function via compositional inversion

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.Combinatorics.CatalanSubstInv` — `substInv_X_sub_X_sq_eq_catalan`
(manifest `manifests/problems/substInv_X_sub_X_sq_eq_catalan.toml`, rev 1,
submitter Kim Morrison, status archived) — distributed under the Apache License,
Version 2.0. lean-eval ships no `NOTICE` file. Changes made: proved the theorem and
placed the declarations in the `MathlibExt.Combinatorics.CatalanSubstInvWanted`
namespace. Mathematical statements are unchanged. Source: E. Catalan, Note sur une
équation aux différences finies, 1838; J.-L. Lagrange, Nouvelle méthode pour
résoudre les équations littérales, 1770.
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic.NormNum

namespace MathlibExt.Combinatorics.CatalanSubstInvWanted
namespace Combinatorics

open PowerSeries

/-!
The Catalan generating function via compositional inversion.

The Catalan numbers `C_n = (2n choose n) / (n + 1)` arise as the coefficients of the
compositional inverse of the power series `X - X²`. This is one of the most classical
applications of Lagrange inversion in enumerative combinatorics: the generating function
`C(x) = ∑ C_n x^{n+1}` satisfies `C(x) - C(x)² = x`, so `C` is the compositional inverse
of the polynomial `P(x) = x - x²`.

Equivalently, `C(x) = (1 - √(1 - 4x)) / 2`.

This identity connects formal power series inversion (`substInv`) to the enumeration of
Dyck paths, binary trees, triangulations of polygons, and many other combinatorial structures.
-/

@[expose] public section

set_option linter.dupNamespace false in
set_option linter.flexible false in
public theorem substInv_X_sub_X_sq_eq_catalan (n : ℕ) :
    haveI : Invertible (coeff 1 ((X : ℚ⟦X⟧) - X ^ 2)) := by
      simp [coeff_X, coeff_X_pow]; exact invertibleOne
    coeff (n + 1) (substInv ((X : ℚ⟦X⟧) - X ^ 2)) =
      (Nat.choose (2 * n) n : ℚ) / (↑n + 1) := by
  let : Invertible (coeff 1 ((X : ℚ⟦X⟧) - X ^ 2)) := by
    simp only [map_sub, coeff_one_X, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, sub_zero]
    exact invertibleOne
  let P : ℚ⟦X⟧ := X - X ^ 2
  let g : ℚ⟦X⟧ := substInv P
  have hP0 : constantCoeff P = 0 := by simp [P]
  have hsubst : P.subst g = X := subst_substInv_right P hP0
  have hg_has : HasSubst g := HasSubst.substInv P
  have hg_eq : g - g ^ 2 = X := by
    have h1 : P.subst g = g - g ^ 2 := by
      simp [P, subst_sub hg_has, subst_X hg_has, subst_pow hg_has]
    exact h1.symm.trans hsubst
  have hg0 : coeff 0 g = 0 := by
    rw [coeff_zero_eq_constantCoeff]
    exact constantCoeff_substInv P
  have hcat : ∀ k : ℕ, coeff (k + 1) g = (catalan k : ℚ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        have hc := congrArg (coeff 1) hg_eq
        rw [map_sub, coeff_one_X, sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ] at hc
        simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hg0, zero_mul, mul_zero,
          add_zero, sub_zero] at hc
        simp [g, P, catalan_zero]
      | succ m =>
        have hc := congrArg (coeff (m + 2)) hg_eq
        have hX0 : coeff (m + 2) (X : ℚ⟦X⟧) = 0 := by
          rw [coeff_X]
          exact ite_eq_right_iff.mpr fun h => by omega
        rw [map_sub, hX0, sub_eq_zero, sq, coeff_mul] at hc
        have hsum :
            ∑ p ∈ Finset.antidiagonal (m + 2), coeff p.1 g * coeff p.2 g =
            ∑ p ∈ Finset.antidiagonal m, coeff (p.1 + 1) g * coeff (p.2 + 1) g := by
          rw [Finset.Nat.sum_antidiagonal_succ, hg0, zero_mul, zero_add]
          rw [Finset.Nat.sum_antidiagonal_succ', hg0, mul_zero, zero_add]
        rw [hsum] at hc
        rw [catalan_succ', Nat.cast_sum]
        refine hc.trans (Finset.sum_congr rfl fun p hp => ?_)
        have hp1 : p.1 < m + 1 := by
          have := Finset.mem_antidiagonal.mp hp
          omega
        have hp2 : p.2 < m + 1 := by
          have := Finset.mem_antidiagonal.mp hp
          omega
        rw [Nat.cast_mul, ih p.1 hp1, ih p.2 hp2]
  change coeff (n + 1) g = _
  rw [hcat n]
  have hmul : ((n + 1 : ℕ) : ℚ) * (catalan n : ℚ) = (Nat.choose (2 * n) n : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hne]
  push_cast at hmul
  linarith

end

end Combinatorics

end MathlibExt.Combinatorics.CatalanSubstInvWanted
