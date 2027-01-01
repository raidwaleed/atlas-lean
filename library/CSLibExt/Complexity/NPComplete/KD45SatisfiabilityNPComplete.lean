/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KD45SatisfiabilityDefs
import CSLibExt.Complexity.NPComplete.KD45SatisfiabilityKd45SatisfiabilityMemNP
import CSLibExt.Complexity.NPComplete.KD45SatisfiabilitySatDecPolyManyOneRedKd45Satisfiability
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# KD45 SATISFIABILITY is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability

/-- **KD45 SATISFIABILITY is NP-complete:** the decision problem on bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a number $n$ and a formula $\varphi$ of propositional modal logic with one box operator,
built from the atoms $u_0, \dots, u_{n-1}$ by conjunction, negation and box (given in postfix
notation). Question: is $\varphi$ true at some world of some Kripke model whose accessibility
relation is serial (every world has a successor), transitive and Euclidean (if $w R v$ and $w R v'$
then $v R v'$)?

Source: J. Y. Halpern and Y. Moses, "A guide to completeness and complexity for modal logics of
knowledge and belief", Artificial Intelligence 54 (1992), 319-379, doi:10.1016/0004-3702(92)90049-4
(not read; unverified). Preliminary version: Proc. IJCAI-85, 480-490, Theorems 14 and 15 (not read;
unverified). J. Y. Halpern and L. C. Rêgo, "Characterizing the NP-PSPACE gap in the satisfiability
problem for modal logic", Journal of Logic and Computation 17 (2007), 795-806,
doi:10.1093/logcom/exm029 (not read; unverified). -/
public theorem kd45Satisfiability_npComplete :
    Cslib.Complexity.NPComplete kd45SatisfiabilityDec :=
  Cslib.Complexity.NPComplete.mk kd45Satisfiability_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_kd45Satisfiability)

end MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability
