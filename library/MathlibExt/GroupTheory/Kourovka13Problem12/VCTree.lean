/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Reduction
public import MathlibExt.GroupTheory.Kourovka13Problem12.TreeCut

/-!
# Relative trees with virtually cyclic edge stabilizers
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Subgroup MulAction CerednikDrinfeld.Mumford

universe u

/- A nontrivial splitting over virtually cyclic (possibly finite) groups relative to a family of
subgroups: an action on a simplicial tree without a global fixed vertex and without inversions,
with virtually cyclic edge stabilizers, in which every group of the family fixes a vertex. -/
structure VCTree (V : Type u) [Group V] {J : Type*} (E : J → Subgroup V) where
  /- The vertices. -/
  X : Type u
  [act : MulAction V X]
  /- The tree. -/
  T : SimpleGraph X
  [graph : GraphAction V T]
  tree : T.IsTree
  nofix : ∀ x : X, ∃ g : V, g • x ≠ x
  noinv : ∀ x y : X, T.Adj x y → ∀ g : V, g • x = y → g • y ≠ x
  vc : ∀ x y : X, T.Adj x y →
    Group.IsVirtuallyCyclic (stabilizer V x ⊓ stabilizer V y : Subgroup V)
  rel : ∀ j, ∃ x : X, E j ≤ stabilizer V x

attribute [instance] VCTree.act VCTree.graph

/- Some nontrivial splitting over a virtually cyclic group relative to the family. -/
def SplitsRelative (V : Type u) [Group V] {J : Type*} (E : J → Subgroup V) : Prop :=
  Nonempty (VCTree V E)

/- No relative splitting has only finite edge stabilizers. -/
def OneEndedRel (V : Type u) [Group V] {J : Type*} (E : J → Subgroup V) : Prop :=
  ¬ ∃ S : VCTree V E, ∀ x y : S.X, S.T.Adj x y →
    Finite (stabilizer V x ⊓ stabilizer V y : Subgroup V)

/- Some relative splitting exists, and each one has an edge stabilizer which fixes no vertex of
some other relative splitting. -/
def FullyFlexible (V : Type u) [Group V] {J : Type*} (E : J → Subgroup V) : Prop :=
  SplitsRelative V E ∧ ∀ S : VCTree V E, ∃ (S' : VCTree V E) (x y : S.X), S.T.Adj x y ∧
    ∀ z : S'.X, ¬ (stabilizer V x ⊓ stabilizer V y : Subgroup V) ≤ stabilizer V z

/- Minimality of a tree action: every orbit meets both sides of every edge. -/
def TreeMinimal (G : Type*) [Group G] {X : Type*} [MulAction G X] (T : SimpleGraph X) : Prop :=
  ∀ x y, T.Adj x y → ∀ z : X, ∃ g : G, g • z ∈ TreeSides.half T x y

/- An isomorphism of trees intertwining their actions through a group automorphism. -/
def TreeIsomorphism {G : Type*} [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y]
    (φ : MulAut G) (T : SimpleGraph X) (U : SimpleGraph Y) : Prop :=
  ∃ f : T ≃g U, ∀ (g : G) x, f (g • x) = φ g • f x

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
