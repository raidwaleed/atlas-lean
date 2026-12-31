/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.PeriodicOrbit.RuelleProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.NormNum

/-! # Primitive periods and the sign of the Ruelle factors -/

namespace MathlibExtTest.Dynamics.RuelleProduct

open MathlibExt.Dynamics Matrix

example (s : ℂ) : untwistedProduct (fun _ : Empty => 1) s 1 :=
  ruelleProduct_trivial_iff.mp (ruelleProduct_empty _ _ _)

-- A single period of length one gives 1/2 at log 2, not its reciprocal 2.
example : untwistedProduct (fun _ : Fin 1 => 1) (Complex.log 2) (1 / 2) := by
  rw [← ruelleProduct_trivial_iff, ruelleProduct_fintype_iff]
  norm_num [ruelleFactor, Fin.prod_univ_one, Complex.exp_neg, Complex.exp_log]

-- Distinct primitive orbits with the same length both contribute.
example : untwistedProduct (fun _ : Fin 2 => 1) (Complex.log 2) (1 / 4) := by
  rw [← ruelleProduct_trivial_iff, ruelleProduct_fintype_iff]
  norm_num [ruelleFactor, Fin.prod_univ_two, Complex.exp_neg, Complex.exp_log]

-- With period two and holonomy 3 the factor at log 2 is 1 - 3/4.
example : ruelleProduct (fun _ : Fin 1 => 2) (fun _ => !![(3 : ℂ)])
    (Complex.log 2) (1 / 4) := by
  rw [ruelleProduct_fintype_iff]
  have he : Complex.exp (-(Complex.log 2 * (2 : ℂ))) = 1 / 4 := by
    rw [Complex.exp_neg, mul_two, Complex.exp_add, Complex.exp_log (by norm_num)]
    norm_num
  norm_num [Fin.prod_univ_one, ruelleFactor, he]

-- The top and bottom diagonal entries and the off-diagonal entry all move.
example (s v : ℂ) :
    ruelleProduct (fun _ : Unit => 1) (fun _ => !![2, 1; 0, 3]) s v ↔
    ruelleProduct (fun _ : Unit => 1) (fun _ => !![3, 0; 1, 2]) s v := by
  let S := !![(0 : ℂ), 1; 1, 0]
  have hS : S * S = 1 := by simp [S, Matrix.one_fin_two]
  refine ruelleProduct_congr fun _ => ⟨⟨S, S, hS, hS⟩, ?_⟩
  change S * !![2, 1; 0, 3] = !![3, 0; 1, 2] * S
  simp [S]

-- A nonpositive period is excluded even for a finite product.
example (s v : ℂ) : ¬ untwistedProduct (fun _ : Unit => 0) s v := by
  intro h
  exact lt_irrefl _ (h.1 ())

-- A zero factor can force a product limit even when absolute summability fails.
example : HasProd (fun _ : ℕ => 1 - Complex.exp (-(0 : ℂ) * 1)) 0 ∧
    ¬ untwistedProduct (fun _ : ℕ => 1) 0 0 := by
  refine ⟨hasProd_zero_of_exists_eq_zero ⟨0, by simp⟩, ?_⟩
  intro h
  simpa [summable_const_iff] using h.2.1

end MathlibExtTest.Dynamics.RuelleProduct
