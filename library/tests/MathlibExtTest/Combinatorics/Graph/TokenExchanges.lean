/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.TokenExchanges

/-! # Tests for monomial edge moves -/

open Matrix SimpleGraph Relation

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Moving one occurrence of a repeated variable leaves another at its original vertex. -/
example {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) (hd : 1 ≤ d) (i j : Fin d) :
    G.MonomialEquiv (single i x 1 + single i x 1 + single j y 1)
      (single i x 1 + single i y 1 + single j x 1) :=
  (G.monomialEquiv_iff_edge_moves d hd _ _).mpr (.single ⟨_, i, j, x, y, hxy, rfl, rfl⟩)

/-- In an edgeless graph the component conditions force entrywise equality. -/
example (hd : 1 ≤ d) (m n : Matrix (Fin d) V ℕ) :
    (⊥ : SimpleGraph V).MonomialEquiv m n ↔ m = n := by
  rw [monomialEquiv_iff_edge_moves _ d hd]
  constructor
  · intro p
    cases p with
    | refl => rfl
    | tail _ step =>
      obtain ⟨_, _, _, x, y, hxy, _, _⟩ := step
      exact ((bot_adj x y).mp hxy).elim
  · rintro rfl
    exact .refl

/-- The constant monomial is equivalent to itself even though its occupied graph is empty. -/
example (G : SimpleGraph V) (hd : 1 ≤ d) : G.MonomialEquiv (0 : Matrix (Fin d) V ℕ) 0 :=
  (G.monomialEquiv_iff_edge_moves d hd _ _).mpr .refl
