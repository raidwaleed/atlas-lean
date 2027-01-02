/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.InducedPathDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.InducedPathBipartiteHardness

/-!
# SAT reduces to INDUCED PATH

The reduction from undirected Hamiltonian path already used for bipartite INDUCED PATH
subdivides every edge once, adds isolated vertices and asks for an induced path on at least
`2 * n - 1` vertices on a well-formed input with `n` vertices. Its outputs are well-formed
bipartite instances or the empty string, so dropping the bipartiteness check on those outputs
preserves the decision. This is not true on arbitrary input graphs.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.InducedPath

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode)

/-- **SAT reduces to INDUCED PATH.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT23]; Yannakakis (1978),
Theorem 4. -/
public theorem satDec_polyManyOneRed_inducedPath :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec inducedPathDec := by
  apply InducedPathBipartite.satDec_polyManyOneRed_of_agree
  · simp [inducedPathDec, show bitDecode (α := InducedPathInstance) [] = none from rfl]
  · intro i hi
    simp [inducedPathDec, InducedPathBipartite.inducedPathBipartiteDec, bitDecode_bitEncode,
      hi, hi.1]

end MetaMathlibExt.Complexity.NPComplete.InducedPath
