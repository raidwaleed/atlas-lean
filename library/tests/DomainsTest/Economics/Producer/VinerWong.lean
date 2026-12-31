/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Producer.VinerWong
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# A quadratic family of short-run costs

With all real plant sizes, short-run cost $y^2+(y-k)^2$ and positive output, fixing the plant
at one gives the same average-cost derivative at output one as the envelope $y^2$.
-/

open Set MathlibExt.Economics.Producer

example : deriv (fun y : ℝ => y ^ 2 / y) 1 =
    deriv (fun y : ℝ => (y ^ 2 + (y - 1) ^ 2) / y) 1 := by
  let C := fun y k : ℝ => y ^ 2 + (y - k) ^ 2
  have hm (y : ℝ) (_ : y ∈ Ioi (0 : ℝ)) : IsLeast (C y '' univ) (C y y) := by
    refine ⟨⟨y, trivial, rfl⟩, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    simp [C, sq_nonneg]
  have hl (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : y ^ 2 = sInf (C y '' univ) := by
    rw [(hm y hy).csInf_eq]; simp [C]
  have h := viner_wong_cost_envelope isOpen_Ioi (Subset.refl (Ioi (0 : ℝ))) C
    (fun y => y ^ 2) id (fun _ _ => trivial) hm hl
  exact (h.2 1 zero_lt_one (by fun_prop) (by unfold C; fun_prop)).2.2.2.2.1
