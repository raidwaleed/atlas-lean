/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.CancerGenomics.ConnectedKSetLogRank
public import Domains.Biology.CancerGenomics.ConnectedKSetLogRankMaxConnectedKSetLogRankNpHardOfExistsDegreeLe

/-!
# NP-hardness of the max connected k-set log-rank problem

Theorems 1 and 2 of Altieri, Hansen and Vandin on the problems of finding a set of `k` genes,
connected in a gene interaction graph or not, whose mutations are most associated with survival
by the log-rank score `w(S) = V(xˢ) / √(m₁ (m - m₁))` of
`Domains.Biology.CancerGenomics.ConnectedKSetLogRank`:

1. the max `k`-set log-rank problem is NP-hard (`maxKSetLogRank_npHard`);
2. the max connected `k`-set log-rank problem is NP-hard on graphs with at least one node of
   degree `O(n^{1/c})`, for a constant `c > 1`
   (`maxConnectedKSetLogRank_npHard_of_exists_degree_le`); it is NP-hard on general graphs
   (`maxConnectedKSetLogRank_npHard`), as on the complete graph it is the max `k`-set problem
   (`maxConnectedKSetLogRankDec_completeEdges`).

An optimization problem is NP-hard here through its threshold decision version: is there a
feasible set `S` of `k` genes with `w(S) ≥ B`, for a rational threshold `B`? These decision
problems are `maxKSetLogRankDec`, `maxConnectedKSetLogRankDec` and
`maxConnectedKSetLogRankVertexDegreeDec`.

Encoding: instances are decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

NP-hardness is `Cslib.Complexity.NPHard`: every decision problem in canonical NP has a
polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) to the problem.
Membership in NP is not claimed.

## References

* F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated
  subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10
  (2019), 265, <https://doi.org/10.3389/fgene.2019.00265>, PMCID PMC6468148, Section 2.1:
  Theorems 1 and 2, and the remark between them on the complete graph.

Proved targets (`maxConnectedKSetLogRank_npHard_of_exists_degree_le`) are re-exported via
the module header above.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted

open Domains.Biology.CancerGenomics.ConnectedKSetLogRank

end WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted
