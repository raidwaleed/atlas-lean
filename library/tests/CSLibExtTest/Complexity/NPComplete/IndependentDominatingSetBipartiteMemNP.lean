/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentDominatingSetBipartiteMemNP

/-!
# Tests for the NP verifier of INDEPENDENT DOMINATING SET on bipartite graphs

The instances are the path `0 - 1 - 2 - 3` with a bound. The decoded certificate `good` gives
`{1, 3}` as one colour class and lists the vertices `0` and `2` outside the set `{1, 3}`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet

private abbrev path (K : ℕ) : IndependentDominatingSetInstance := (4, [(0, 1), (1, 2), (2, 3)], K)

private abbrev good : Witness := ([1, 3], [0, 2])

-- With bound `2` the set `{1, 3}` meets the bound exactly, and the certificate is accepted.
private theorem accepted : checks (path 2, good) = true := by
  decide +kernel

-- The accepted certificate gives a well-formed instance with an independent dominating set.
example : DominatingSetBipartite.WellFormed (path 2) ∧
    IndependentDominatingSetFeasible (path 2) :=
  sound _ _ accepted

-- With bound `1` the same certificate is rejected.
example : checks (path 1, good) = false := by
  decide +kernel

-- Listing `0` twice is rejected.
example : checks (path 2, [1, 3], [0, 0, 2]) = false := by
  decide +kernel

-- With bound `3`, the set `{0, 1, 3}` meets the bound but contains the edge `(0, 1)`.
example : checks (path 3, [1, 3], [2]) = false := by
  decide +kernel

-- Giving both endpoints of the edge `(2, 3)` the same colour is rejected.
example : checks (path 2, [1], [0, 2]) = false := by
  decide +kernel

-- A certificate that does not decode is rejected.
example : (bitDecode (delimit (bitEncode (path 2)) ++ [true])).elim false checks = false := by
  decide +kernel

example : independentDominatingSetBipartiteDec ∈ Cslib.Complexity.NP :=
  independentDominatingSetBipartite_mem_NP

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite
