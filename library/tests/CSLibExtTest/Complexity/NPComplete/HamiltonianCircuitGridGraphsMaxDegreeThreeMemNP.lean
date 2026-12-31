/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianCircuitGridGraphsMaxDegreeThreeMemNP
meta import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanDefs

/-! # Tests for the subcubic grid graph circuit verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGridGraphsMaxDegreeThree

example : hamiltonianCircuitGridGraphsMaxDegreeThreeDec ∈ Cslib.Complexity.NP :=
  hamiltonianCircuitGridGraphsMaxDegreeThree_mem_NP

private abbrev a := ((0, 1), (0, 0))
private abbrev b := ((0, 0), (0, 0))
private abbrev c := ((0, 0), (1, 0))
private abbrev d := ((0, 1), (1, 0))
private abbrev square : Inst := [a, c, b, d]

-- A square crossing from x = -1 to x = 0. The tour uses another representation of a.
#guard verify (square, [((1, 2), (1, 1)), b, c, d])

-- A diagonal is not a grid edge; returning twice to b misses d.
#guard !verify (square, square)
#guard !verify (square, [a, b, c, b])

-- This closed walk covers the square but is too long to be a permutation.
#guard !verify (square, [a, b, a, b, c, d])

-- This closed walk visits b twice, using two encodings of the same site.
private abbrev repeated : Inst := [a, b, c, ((1, 1), (0, 0))]
#guard !verify (repeated, repeated)

-- A two-by-three grid allows the two vertices of degree three. A tour of a three-by-four
-- rectangle also closes, but the interior vertices have degree four.
private abbrev ladder : Inst := [a, b, ((1, 0), (0, 0)), ((1, 0), (1, 0)), c, d]
#guard verify (ladder, ladder)

private def rectangle : Inst :=
  [(0, 0), (0, 1), (0, 2), (1, 2), (1, 1), (2, 1), (2, 2), (3, 2), (3, 1), (3, 0),
    (2, 0), (1, 0)].map fun (x, y) => ((x, 0), (y, 0))
#guard around rectangle
#guard !verify (rectangle, rectangle)

-- Two adjacent vertices do not form a circuit.
#guard !verify ([a, b], [a, b])

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGridGraphsMaxDegreeThree
