/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMECompleteDefs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal.Hardness
import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal.Membership

/-!
# Satisfiability of the modal μ-calculus is EXPTIME-complete

Satisfiability of the modal μ-calculus (`muCalculusSatDec`) asks whether a closed formula, given by
its tokens, holds at some world of some Kripke model. It is `EXP`-complete: it is in `EXP`, and
every problem in `EXP` has a polynomial-time many-one reduction to it.

## Outline

The modules in `MuCalculusEXPTIMEComplete/Internal` hold the two halves of the proof.

* Membership in `EXP`: labels of worlds that certify the truth of a formula (`Labels`), labels with
  ordinal ranks in every model (`Stages`), bounded natural ranks in place of well-founded ones
  (`Compression`), satisfiability by a closed set of codes of labels (`Codes`), a search for such a
  set (`Elimination`), the nodes of a formula from its tokens (`Parsing`), exponential time by
  padding (`Padding`), and the result (`Membership`).
* Hardness: formulas about binary numbers (`Formulas`), the formula of a succinctly described
  circuit (`Reduction`), and the reduction from Succinct Circuit Value (`Hardness`).
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete

open Cslib.Complexity.Classes

/-- **Satisfiability of a modal μ-calculus formula is EXPTIME-complete.** Sources:
D. Kozen, "Results on the propositional μ-calculus", Theoretical Computer Science 27
(1983), 333-354; E. A. Emerson and C. S. Jutla, "Tree automata, μ-calculus and
determinacy", FOCS 1991, 368-377. -/
public theorem mu_calculus_sat_exp_complete :
    muCalculusSatDec ∈ EXP ∧ ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ EXP → Cslib.CookLevin.PolyManyOneRed L muCalculusSatDec :=
  ⟨Internal.muCalculusSatDec_mem_EXP, fun _ hL => Internal.polyManyOneRed_muCalculusSatDec hL⟩

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete
