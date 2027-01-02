/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LinearOrderingTournamentMemNP

/-!
# Tests for LINEAR ORDERING (TOURNAMENTS) membership in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.LinearOrderingTournamentMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament

example : linearOrderingTournamentDec ∈ Cslib.Complexity.NP := linearOrderingTournament_mem_NP

private abbrev cycle : LinearOrderingTournamentInstance := (3, [(0, 1), (1, 2), (2, 0)], 2)

-- Ranks [1, 2, 0] give order [2, 0, 1]. The two forward arcs are supplied in reverse input order.
example : check (cycle, [1, 2, 0], [(2, 0), (0, 1)]) = true := by decide

-- Repeating the same forward arc cannot meet the threshold.
example : check (cycle, [1, 2, 0], [(2, 0), (2, 0)]) = false := by decide

-- The arc (1, 2) goes backwards for this rank table.
example : check (cycle, [1, 2, 0], [(0, 1), (1, 2)]) = false := by decide

-- The one-vertex tournament has a certificate for K = 0; zero vertices are not allowed.
example : check ((1, [], 0), [0], []) = true := by decide
example : check ((0, [], 0), [], []) = false := by decide

-- Neither zero nor two orientations for a pair give a tournament, even with threshold zero.
example : check ((2, [], 0), [1, 0], []) = false := by decide
example : check ((2, [(0, 1), (1, 0)], 0), [1, 0], []) = false := by decide

-- The shared verifier rejects an unterminated instance or certificate when decoding the pair.
example : (bitDecode (delimit [true] ++ [])).elim false check = false := by decide +kernel
example : (bitDecode (delimit (bitEncode cycle) ++ [true])).elim false check = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.LinearOrderingTournamentMemNP
