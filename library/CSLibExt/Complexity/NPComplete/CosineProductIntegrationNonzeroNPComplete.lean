/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CosineProductIntegrationDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Complexity.NPComplete.CosineProductIntegrationMemNP
import CSLibExt.Complexity.NPComplete.CosineProductIntegrationPartitionDecPolyManyOneRedCosineProductIntegrationNonzero

/-!
# COSINE PRODUCT INTEGRATION (nonzero form) is NP-complete

Membership in NP and the polynomial-time many-one reduction from PARTITION, both proved in
neighbouring modules, combine with the NP-completeness of PARTITION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration

/-- **COSINE PRODUCT INTEGRATION (nonzero form) is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [AN14], stated there with `= 0` (not read;
unverified); D. A. Plaisted, *Some polynomial and integer divisibility problems are NP-hard*,
Proc. 17th Annual Symposium on Foundations of Computer Science (1976), 264–267 (not read;
unverified). -/
public theorem cosineProductIntegrationNonzero_npComplete :
    Cslib.Complexity.NPComplete cosineProductIntegrationNonzeroDec :=
  Cslib.Complexity.NPComplete.mk cosineProductIntegrationNonzero_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Partition.partition_npComplete.2
      partitionDec_polyManyOneRed_cosineProductIntegrationNonzero)

end MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration
