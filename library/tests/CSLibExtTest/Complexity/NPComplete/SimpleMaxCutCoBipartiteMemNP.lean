/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteMemNP

/-!
# Tests for SIMPLE MAX CUT on co-bipartite graphs

A single edge and an isolated vertex need different colorings for the cut and the complement.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite

example : simpleMaxCutCoBipartiteDec ∈ Cslib.Complexity.NP := simpleMaxCutCoBipartite_mem_NP

-- The complement is the path 0–2–1. Its endpoints can have the same color.
example : Check (3, [(1, 0)], 1) [(true, false), (false, false), (false, true)] := by decide

-- All three vertices cannot have the same color in the complement.
example : ¬ Check (3, [(1, 0)], 1) [(true, false), (false, false), (false, false)] := by decide

-- A table without a row for the isolated vertex is rejected.
example : ¬ Check (3, [(1, 0)], 1) [(true, false), (false, false)] := by decide

-- The two ends of the edge must lie on different sides of the cut.
example : ¬ Check (3, [(1, 0)], 1) [(true, false), (true, false), (false, true)] := by decide

-- Separate directions are not two distinct edges of the cut.
example : ¬ Check (2, [(1, 0), (0, 1)], 2) [(false, false), (true, false)] := by decide

-- The empty table is rejected.
example : ¬ Check (3, [(1, 0)], 1) [] := by decide

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite
