/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackDefs
import CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackHardness
import CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# CONTINUOUS MULTIPLE CHOICE KNAPSACK is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack

/-- **CONTINUOUS MULTIPLE CHOICE KNAPSACK is NP-complete:** the decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: $m \ge 0$ blocks $U_1, \dots, U_m$, each a nonempty finite list of elements $u$, each
with a positive integer size $s(u)$ and a positive integer value $v(u)$, and positive integers $B$
and $K$, numbers in binary. Question: can one choose one element $u_i$ in each block $U_i$ and
rational numbers $0 \le r_i \le 1$ such that $\sum_i r_i s(u_i) \le B$ and $\sum_i r_i v(u_i) \ge
K$?

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [MP11] CONTINUOUS MULTIPLE CHOICE KNAPSACK (not
read; unverified). T. Ibaraki, "Approximate algorithms for the multiple-choice continuous knapsack
problems", Journal of the Operations Research Society of Japan 23 (1980), 28-63,
doi:10.15807/jorsj.23.28 (not read; unverified). -/
public theorem continuousMultipleChoiceKnapsack_npComplete :
    Cslib.Complexity.NPComplete continuousMultipleChoiceKnapsackDec :=
  Cslib.Complexity.NPComplete.mk continuousMultipleChoiceKnapsack_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_continuousMultipleChoiceKnapsack)

end MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack
