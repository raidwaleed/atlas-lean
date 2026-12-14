/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DelannoyConstructionsRelations

/-! # Tests for `genDelannoyLower_relations`

Positive nonzero evaluation of all four generalized Delannoy identities at $(k, m, n) = (1, 2, 3)$
together with a genuine negative boundary check at $(k, m, n) = (1, 1, 1)$ showing that the
strict inequality $k < n$ in the fourth identity cannot be dropped.
-/

namespace MetaMathlibExt.DelannoyConstructions.Test

/-- Positive nonzero test: at $(k, m, n) = (1, 2, 3)$, all four identities of
`genDelannoyLower_relations` hold with strictly positive Delannoy values
($D_1(2, 3) = 18$, $D_1(2, 4) = 32$, $D_0(2, 3) = 25$, $D_1(3, 3) = 38$,
$D_2(3, 4) = 56$, $D_0(1, 3) = 7$, $D_2(3, 3) = 20$). -/
example :
    genDelannoyLower 1 2 3 = 18 ∧
    genDelannoyLower 1 2 3 ≠ 0 ∧
    genDelannoyLower 1 2 3 + genDelannoyLower 1 2 4 = 2 * genDelannoyLower 0 2 3 ∧
    genDelannoyLower 1 2 3 + genDelannoyLower 1 3 3 = genDelannoyLower 2 3 4 ∧
    (genDelannoyLower 1 2 4 : ℤ) - genDelannoyLower 1 2 3 = 2 * genDelannoyLower 0 1 3 ∧
    (genDelannoyLower 1 3 3 : ℤ) - genDelannoyLower 1 2 3 = genDelannoyLower 2 3 3 := by
  have h := genDelannoyLower_relations 1 2 3 (by omega) (by omega) (by omega)
  exact ⟨by decide, by decide, h.1, h.2.1, h.2.2.1, h.2.2.2 (by omega)⟩

/-- Negative boundary test: dropping only $k < n$ in the fourth identity at $(k, m, n) = (1, 1, 1)$
(where $1 \le k$, $k \le m$, and $k \le n$ all hold) gives
$D_1(2, 1) - D_1(1, 1) = 0 \ne 2 = D_2(2, 1)$. -/
example :
    1 ≤ 1 ∧ 1 ≤ 1 ∧ 1 ≤ 1 ∧
    (genDelannoyLower 1 2 1 : ℤ) - genDelannoyLower 1 1 1 ≠ genDelannoyLower 2 2 1 := by
  decide

end MetaMathlibExt.DelannoyConstructions.Test
