/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Matrix.Mul

/-!
# Von Neumann's minimax theorem over every linearly ordered field

A finite matrix game `M` over a linearly ordered field `K`, in which the row player pays `M i j`
to the column player, has a value in `K`, attained by mixed strategies with entries in `K`; the
value is unique, and against any mixed strategy of one player the other has a pure strategy doing
at least as well as the value. Main's `matrixGame_minimax` states the minimax equality over `ℝ`;
main's `exists_isSymmetricZeroSumSolution` gives solutions of symmetric games over every linearly
ordered field.

## Main statement

* `matrixGame_exists_unique_value`.

## References

* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Annalen 100 (1928), 295–320
  (not read; unverified).
-/

@[expose] public section

open Matrix Convexity

namespace MathlibExt.GameTheory

/-- **Von Neumann's minimax theorem over every linearly ordered field.** Let `K` be a linearly
ordered field and `M` an `I × J` matrix over `K` with `I` and `J` finite and nonempty, the row
player paying `M i j` to the column player. Call `v ∈ K` a *value* of the game if there is a
mixed strategy `p` of the row player (`StdSimplex K I`: weights `p i ≥ 0` with `∑ i, p i = 1`)
with `∑ i, p i * M i j ≤ v` for every column `j`, and a mixed strategy `q` of the column player
with `∑ j, M i j * q j ≥ v` for every row `i`. Then the game has a value and it is unique; the
optimal strategies in the definition have entries in `K` (so a game with rational payoffs has a
rational value and rational optimal strategies, the case `K = ℚ`). Moreover, for a value `v`,
against any mixed strategy `p` of the row player the column player has a pure strategy `j` with
`∑ i, p i * M i j ≥ v`, and against any mixed strategy `q` of the column player the row player
has a pure strategy `i` with `∑ j, M i j * q j ≤ v`. -/
theorem_wanted matrixGame_exists_unique_value {K I J : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (M : Matrix I J K) :
    let IsValue : K → Prop := fun v =>
      (∃ p : StdSimplex K I, ∀ j, (p.weights ᵥ* M) j ≤ v) ∧
        ∃ q : StdSimplex K J, ∀ i, v ≤ (M *ᵥ q.weights) i
    (∃! v, IsValue v) ∧
      ∀ v, IsValue v →
        (∀ p : StdSimplex K I, ∃ j, v ≤ (p.weights ᵥ* M) j) ∧
          ∀ q : StdSimplex K J, ∃ i, (M *ᵥ q.weights) i ≤ v

end MathlibExt.GameTheory
