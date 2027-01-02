/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.PneqEXP

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

/-- A deterministic multi-tape machine decides satisfiability in exponential time. -/
example : ∃ d, langOf muCalculusSatDec ∈ Cslib.Turing.MultiTapeTM.DTIME fun n => 2 ^ (n ^ d) :=
  mu_calculus_sat_exp_complete.1

/-- Each problem in `EXP` is satisfiability after a polynomial-time map of the instances. -/
example (L : DecisionProblem) (hL : L ∈ EXP) :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, L x = muCalculusSatDec (f x) :=
  mu_calculus_sat_exp_complete.2 L hL

/-- Satisfiability is not decidable in polynomial time. -/
example : muCalculusSatDec ∉ MetaMathlibExt.ComplexityTheory.P := fun h =>
  let ⟨L, hL, hP⟩ := PneqEXP.p_ne_exp
  hP ((mu_calculus_sat_exp_complete.2 L hL).mem_P h)

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete
