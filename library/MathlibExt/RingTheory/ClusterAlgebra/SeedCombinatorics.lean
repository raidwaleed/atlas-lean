/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Int.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# Acyclic seeds and standard monomials

For a single BFZ seed the acyclicity test uses only its sign-skew-symmetric exchange matrix.
The standardness test uses only the formal exponents on its exchange pairs, not the values
of the generators. Neither test requires mutation to other seeds.
-/

@[expose] public section

namespace MathlibExt.RingTheory.ClusterAlgebra

variable {ι : Type*}

/-- The digraph of the chosen exchange matrix, with an arrow from row `i` to column `j`
exactly when `B i j` is positive. -/
def exchangeDigraph (B : Matrix ι ι ℤ) : Digraph ι where
  Adj i j := 0 < B i j

/-- A BFZ seed is acyclic when the digraph of its sign-skew-symmetric exchange matrix has
no directed cycle. The same test makes sense for any square integer matrix. -/
def IsAcyclicSeed (B : Matrix ι ι ℤ) : Prop :=
  (exchangeDigraph B).IsAcyclic

/-- A seed is acyclic exactly when no arrow admits a directed walk back to its source. -/
theorem isAcyclicSeed_iff_no_return (B : Matrix ι ι ℤ) :
    IsAcyclicSeed B ↔ ∀ i j, 0 < B i j → ¬ Relation.ReflTransGen (exchangeDigraph B).Adj j i := by
  simp only [IsAcyclicSeed, Digraph.IsAcyclic, Relation.TransGen.head'_iff, not_exists, not_and,
    exchangeDigraph]

/-- Evaluate the formal monomial with exponents `u` on the cluster variables `x` and `v`
on their respective one-step exchange partners `x'`. -/
def exchangeMonomial [Fintype ι] {R : Type*} [CommMonoid R] (x x' : ι → R) (u v : ι → ℕ) : R :=
  ∏ j, x j ^ u j * x' j ^ v j

/-- A formal monomial in a seed's exchange pairs is standard if at each index at least one
of the two exponents is zero, irrespective of the value of `exchangeMonomial`. -/
def IsStandardMonomial (u v : ι → ℕ) : Prop :=
  ∀ j, u j = 0 ∨ v j = 0

/-- A monomial is standard exactly when the cluster variables and exchange partners used
in it have disjoint index sets. -/
theorem isStandardMonomial_iff_disjoint (u v : ι → ℕ) :
    IsStandardMonomial u v ↔ Disjoint (Function.support u) (Function.support v) := by
  simp only [IsStandardMonomial, Function.disjoint_support_iff, Set.EqOn, Function.mem_support,
    Pi.zero_apply, or_iff_not_imp_left]

end MathlibExt.RingTheory.ClusterAlgebra
