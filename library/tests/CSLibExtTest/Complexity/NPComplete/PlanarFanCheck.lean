/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarFanCheck

/-!
# Tests for the planarity checker on edge lists
-/

open MetaMathlibExt.Complexity.NPComplete.PlanarFanCheck

example : check 0 [] [] = true := by decide
example : check 2 [] [(0, 0)] = false := by decide
example : check 2 [] [(0, 1), (0, 0)] = false := by decide
example : check 2 [] [(0, 0), (1, 0)] = false := by decide

-- The same two edges fail the fan condition in one position order, but pass in another.
example : check 4 [(2, 0), (1, 3)] [(0, 0), (1, 1), (2, 2), (3, 3)] = false := by
  decide
example : check 4 [(2, 0), (1, 3)] [(0, 0), (1, 2), (2, 1), (3, 3)] = true := by
  decide
