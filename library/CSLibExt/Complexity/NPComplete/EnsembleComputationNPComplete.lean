/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EnsembleComputationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.EnsembleComputation.Hardness
import CSLibExt.Complexity.NPComplete.EnsembleComputation.Membership
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-!
# ENSEMBLE COMPUTATION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.EnsembleComputation

/-- **ENSEMBLE COMPUTATION is NP-complete.** This decision problem over bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it. An instance is a
number `m`, a collection `C` of subsets of `A = {0, …, m - 1}`, each listed as a strictly
increasing list of elements of `A` and none listed twice, and a positive bound `J`; the question
is whether some sequence of at most `J` unions `zᵢ ← xᵢ ∪ yᵢ`, each operand a singleton `{a}`
with `a ∈ A` or an earlier result `zₖ` with `k < i`, the two operands of each union disjoint, has
every member of `C` among its results. The problem rejects a bitstring that does not decode to a
triple `(m, C, J)`, and one that decodes to a triple in which a member of `C` is not strictly
increasing or has an entry `≥ m`, a member is listed twice, or `J = 0`.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [PO9] ENSEMBLE COMPUTATION; the proof is
Theorem 3.6 in Section 3.2.2 of the book (local replacement, a transformation from VERTEX COVER)
(not read; unverified). -/
public theorem ensembleComputation_npComplete :
    Cslib.Complexity.NPComplete ensembleComputationDec :=
  Cslib.Complexity.NPComplete.mk ensembleComputation_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.vertexCoverDec_npComplete.2
      vertexCoverDec_polyManyOneRed_ensembleComputation)

end MetaMathlibExt.Complexity.NPComplete.EnsembleComputation
