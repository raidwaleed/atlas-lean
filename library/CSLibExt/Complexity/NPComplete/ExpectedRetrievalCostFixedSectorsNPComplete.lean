/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectorsMemNP
import CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectorsSatDecPolyManyOneRedExpectedRetrievalCostFixedSectors
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors

/-- **EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors is NP-complete.** For every
natural number `m` with `2 ≤ m`, the decision problem `expectedRetrievalCostFixedSectorsDec m`
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

An instance is a list of records, each with a probability given as a pair `(a, b)` of natural
numbers with `0 < b` and `a ≤ b` (meaning `a / b`), the probabilities summing to `1`, and a bound
`K` given as a pair `(a, b)` of natural numbers with `0 < b` and `0 < a` (meaning `a / b`). The
question is whether some allocation of the records to the `m` sectors, with every sector
nonempty, has expected retrieval cost at most `K`. Bit strings that do not decode, and bit strings
that decode to an instance violating one of these conditions, are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SR4] EXPECTED RETRIEVAL COST, p. 227, comment,
and problem [SP19] MINIMUM SUM OF SQUARES, p. 225, comment (not read; unverified); R. A. Cody and
E. G. Coffman, Jr., *Record allocation for minimizing expected retrieval costs on drum-like
storage devices*, Journal of the ACM 23 (1976), 103-115, doi:10.1145/321921.321933 (not read;
unverified). -/
public theorem expectedRetrievalCostFixedSectors_npComplete (m : ℕ) (hm : 2 ≤ m) :
    Cslib.Complexity.NPComplete (expectedRetrievalCostFixedSectorsDec m) :=
  Cslib.Complexity.NPComplete.mk (expectedRetrievalCostFixedSectors_mem_NP m hm)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_expectedRetrievalCostFixedSectors m hm))

end MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors
