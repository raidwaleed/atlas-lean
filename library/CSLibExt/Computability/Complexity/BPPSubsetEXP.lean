/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.BPPSubsetPSPACE
import CSLibExt.Computability.Complexity.SpaceInclusions

/-!
# BPP is contained in EXP

Every bounded-error probabilistic polynomial-time language is decidable in exponential time. The
proof goes through polynomial space: it composes `BPP ⊆ PSPACE` with `PSPACE ⊆ EXP`.
-/

namespace Cslib.Complexity.Classes

open MetaMathlibExt.Complexity.KeyTheorems

/-- **Bounded-error probabilistic polynomial time is contained in exponential time.** Every
binary language decided in polynomial time with independent fair random bits and error at
most $1/3$ on each input is decidable deterministically in time $2^{n^{O(1)}}$, where $n$ is
the input length.

Source: B. Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
Theorem 20.7, pp. 567–568.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, online version of
8 January 2007, Chapter 7, p. 117 (enumeration of random choices). -/
public theorem bpp_subset_exp : BPP ⊆ EXP :=
  BPPSubsetPSPACE.bpp_subset_pspace.trans PSPACESubsetEXP.pspace_subset_exp

end Cslib.Complexity.Classes
