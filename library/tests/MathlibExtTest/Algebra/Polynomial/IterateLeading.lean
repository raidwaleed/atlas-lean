/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.IterateLeading
import Mathlib.Algebra.Field.ZMod

open MathlibExt Polynomial

/-- The first iterate has the original degree and leading coefficient. -/
example {K : Type*} [Field K] (p : K[X]) (hd : 2 ≤ p.natDegree) (hK : (p.natDegree : K) ≠ 0) :
    (p.comp^[1] X).natDegree = p.natDegree ∧ (p.comp^[1] X).leadingCoeff = p.leadingCoeff := by
  obtain ⟨hdeg, hlc, _⟩ := leadingCoeff_iterate_degree p 1 hd hK le_rfl
  simpa only [pow_one, Nat.div_self (Nat.sub_pos_of_lt (show 1 < p.natDegree from hd))] using
    And.intro hdeg hlc

/-- In characteristic five the degree six is nonzero but its predecessor vanishes.
The third iterate still has exponent `43 = (6³ - 1) / 5` in the natural numbers. -/
example :
    let p : (ZMod 5)[X] := C 2 * X ^ 6
    let q := p.comp^[3] X
    q.natDegree = 216 ∧ q.leadingCoeff = 3 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro p q
  have hd : p.natDegree = 6 := natDegree_C_mul_X_pow _ _ (by decide)
  obtain ⟨hdeg, hlc, _⟩ := leadingCoeff_iterate_degree p 3 (by rw [hd]; decide)
    (by rw [hd]; decide) (by decide)
  rw [hd] at hdeg hlc
  refine ⟨hdeg, hlc.trans ?_⟩
  rw [show p.leadingCoeff = 2 from leadingCoeff_C_mul_X_pow _ _]
  decide
