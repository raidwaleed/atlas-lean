/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackDefs
import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackMemNP
import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackSatDecPolyManyOneRedPartiallyOrderedKnapsack
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTIALLY ORDERED KNAPSACK is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack

/-- **PARTIALLY ORDERED KNAPSACK is NP-complete:** the decision problem on bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a finite list of elements $u_0, \dots, u_{n-1}$ ($n \ge 0$), each with a positive integer
size $s(u)$ and a positive integer value $v(u)$; a strict partial order $<$ on them (irreflexive
and transitive), given as the list of its pairs; and positive integers $B$ and $K$, numbers in
binary. Question: is there a subset $U'$ such that $u \in U'$ and $u' < u$ imply $u' \in U'$, with
$\sum_{u \in U'} s(u) \le B$ and $\sum_{u \in U'} v(u) \ge K$?

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [MP12] PARTIALLY ORDERED KNAPSACK (not read;
unverified). D. S. Johnson and K. A. Niemi, "On knapsacks, partitions, and a new dynamic
programming technique for trees", Mathematics of Operations Research 8 (1983), 1-14,
doi:10.1287/moor.8.1.1 (not read; unverified). -/
public theorem partiallyOrderedKnapsack_npComplete :
    Cslib.Complexity.NPComplete partiallyOrderedKnapsackDec :=
  Cslib.Complexity.NPComplete.mk partiallyOrderedKnapsack_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partiallyOrderedKnapsack)

end MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack
