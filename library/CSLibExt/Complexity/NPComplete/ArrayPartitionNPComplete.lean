/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ArrayPartitionDefs
import CSLibExt.Complexity.NPComplete.ArrayPartitionMemNP
import CSLibExt.Complexity.NPComplete.ArrayPartitionSatDecPolyManyOneRedArrayPartition
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# ARRAY PARTITION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ArrayPartition

/-- **ARRAY PARTITION is NP-complete:** the decision problem on bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Instance: an $n \times n$ array $A$ of non-negative integers ($n \ge 0$), a positive integer $p$
and a non-negative integer $K$, numbers in binary. Question: are there integers $0 = h_0 < h_1 <
\dots < h_p = n$ and $0 = v_0 < v_1 < \dots < v_p = n$ such that for all $0 \le i, j < p$ the sum
of the entries $A[r, c]$ ($0 \le r, c < n$) with $h_i \le r < h_{i+1}$ and $v_j \le c < v_{j+1}$ is
at most $K$?

Source: M. Grigni and F. Manne, "On the complexity of the generalized block distribution", in
*Parallel Algorithms for Irregularly Structured Problems (IRREGULAR '96)*, Lecture Notes in
Computer Science 1117, Springer (1996), 319-326, doi:10.1007/BFb0030123, Theorem 2 (NP-completeness
of GBD; the reduction from BALANCED COMPLETE BIPARTITE SUBGRAPH builds a square zero-one array with
`p = q` and `K = 1`, and the conclusion notes that GBD stays NP-complete for derived cost
functions, such as the sum over a block) (not read; unverified). P. Crescenzi and V. Kann, *A
compendium of NP optimization problems* (2000), problem MINIMUM ARRAY PARTITION (not read;
unverified). -/
public theorem arrayPartition_npComplete :
    Cslib.Complexity.NPComplete arrayPartitionDec :=
  Cslib.Complexity.NPComplete.mk arrayPartition_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_arrayPartition)

end MetaMathlibExt.Complexity.NPComplete.ArrayPartition
