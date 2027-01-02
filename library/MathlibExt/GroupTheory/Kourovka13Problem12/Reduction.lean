/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.GraphAction

/-!
# Splittings over finite subgroups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Subgroup MulAction CerednikDrinfeld.Mumford

universe u

/- A nontrivial splitting over finite groups, expressed by an action on a simplicial tree. -/
def SplitsOverFinite (G : Type u) [Group G] : Prop :=
  ∃ (X : Type u) (_ : MulAction G X) (T : SimpleGraph X) (_ : GraphAction G T),
    T.IsTree ∧ (∀ x : X, ∃ g : G, g • x ≠ x) ∧
      (∀ x y : X, T.Adj x y → ∀ g : G, g • x = y → g • y ≠ x) ∧
      (∀ x y : X, T.Adj x y → Finite (stabilizer G x ⊓ stabilizer G y : Subgroup G))

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
