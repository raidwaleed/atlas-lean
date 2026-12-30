/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.TransitiveTense
public import CSLibExt.MachineLearning.NeuralNetworks.NGraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Ineq

/-!
# Local modal formulas with two-hop Presburger quantifiers

Each summand chooses one or two directed steps. A two-step summand counts ordered
pairs of intermediate and final vertices, testing the subformula at the final vertex.
-/

@[expose] public section

namespace Cslib.MachineLearning.AggregateCombineGNN.LocalTwoHop

open Cslib.Modal.Tense (Direction directionRel)

/-- The directions for a single summand, chosen independently in the two-step case.
`future` follows the edge relation and `past` follows its converse.

Source: [M. Benedikt, C.-H. Lu, B. Motik and T. Tan, *Decidability of Graph Neural Networks
via Logical Characterizations* (§2, Definitions 1 and 6, and §4.1, Definition 40 and the
semantics on pp. 127:12–13)][benedikt2024decidability] (not read; unverified). -/
inductive Guard where
  | one (d : Direction)
  | two (d e : Direction)

/-- Local two-hop Presburger formulas over `n` colors. Each of the `m` terms in a
comparison carries its own integer coefficient, guard and subformula. The flag
`negated` selects the complement of the indicated comparison when true.

Source: [M. Benedikt, C.-H. Lu, B. Motik and T. Tan, *Decidability of Graph Neural Networks
via Logical Characterizations* (§2, Definitions 1 and 6, and §4.1, Definition 40 and the
semantics on pp. 127:12–13)][benedikt2024decidability] (not read; unverified). -/
inductive Formula (n : ℕ) where
  | top
  | color (i : Fin n)
  | neg (φ : Formula n)
  | conj (φ ψ : Formula n)
  | count (m : ℕ) (coeff : Fin m → ℤ) (guard : Fin m → Guard) (φ : Fin m → Formula n)
      (op : Mathlib.Ineq) (negated : Bool) (bound : ℤ)

/-- Compare two integers by equality, weak order or strict order, or by the respective
complement (disequality, strict reverse order or weak reverse order).

Source: [M. Benedikt, C.-H. Lu, B. Motik and T. Tan, *Decidability of Graph Neural Networks
via Logical Characterizations* (§2, Definitions 1 and 6, and §4.1, Definition 40 and the
semantics on pp. 127:12–13)][benedikt2024decidability] (not read; unverified). -/
def compareCounts (op : Mathlib.Ineq) (negated : Bool) (a b : ℤ) : Prop :=
  match op, negated with
  | .eq, false => a = b
  | .le, false => a ≤ b
  | .lt, false => a < b
  | .eq, true => a ≠ b
  | .le, true => a > b
  | .lt, true => a ≥ b

variable {n : ℕ} {V : Type*} [Fintype V]

open scoped Classical in
/-- Count vertices `y` for one step and ordered pairs `(z, y)` for two steps starting
at `x`. The predicate `P` is tested only at `y`. Vertices may coincide.

Source: [M. Benedikt, C.-H. Lu, B. Motik and T. Tan, *Decidability of Graph Neural Networks
via Logical Characterizations* (§2, Definitions 1 and 6, and §4.1, Definition 40 and the
semantics on pp. 127:12–13)][benedikt2024decidability] (not read; unverified). -/
noncomputable def Guard.count (g : Guard) (G : NGraph n V) (x : V) (P : V → Prop) : ℕ :=
  match g with
  | .one d => (Finset.univ.filter fun y => directionRel G.Adj d x y ∧ P y).card
  | .two d e => (Finset.univ.filter fun zy : V × V =>
      directionRel G.Adj d x zy.1 ∧ directionRel G.Adj e zy.1 zy.2 ∧ P zy.2).card

/-- Truth at a vertex of a finite nonempty `n`-graph. A counting formula compares
the integer sum of its weighted guard counts with the given bound. We keep the
nonempty domain required by the logic even though the evaluation vertex witnesses it.

Source: [M. Benedikt, C.-H. Lu, B. Motik and T. Tan, *Decidability of Graph Neural Networks
via Logical Characterizations* (§2, Definitions 1 and 6, and §4.1, Definition 40 and the
semantics on pp. 127:12–13)][benedikt2024decidability] (not read; unverified). -/
def Formula.Holds [_hV : Nonempty V] (G : NGraph n V) : Formula n → V → Prop
  | .top, _ => True
  | .color i, x => x ∈ G.color i
  | .neg φ, x => ¬ φ.Holds G x
  | .conj φ ψ, x => φ.Holds G x ∧ ψ.Holds G x
  | .count _ a g φ op negated b, x =>
      compareCounts op negated (∑ i, a i * ((g i).count G x ((φ i).Holds G) : ℤ)) b

/-- Two distinct intermediates leading from `x` to the same endpoint satisfying `P`
contribute at least two to the count for the chosen directions.

Source: [M. Benedikt, C.-H. Lu, B. Motik and T. Tan, *Decidability of Graph Neural Networks
via Logical Characterizations* (§2, Definitions 1 and 6, and §4.1, Definition 40 and the
semantics on pp. 127:12–13)][benedikt2024decidability] (not read; unverified). -/
theorem two_le_count_of_ne {G : NGraph n V} {x z w y : V} {d e : Direction} {P : V → Prop}
    (hne : z ≠ w) (hz : directionRel G.Adj d x z ∧ directionRel G.Adj e z y)
    (hw : directionRel G.Adj d x w ∧ directionRel G.Adj e w y) (hy : P y) :
    2 ≤ (Guard.two d e).count G x P := by
  classical
  rw [Guard.count]
  exact Finset.one_lt_card.mpr ⟨(z, y), by simp [hz.1, hz.2, hy],
    (w, y), by simp [hw.1, hw.2, hy], by simp [hne]⟩

end Cslib.MachineLearning.AggregateCombineGNN.LocalTwoHop
