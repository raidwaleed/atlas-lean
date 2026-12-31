/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PartialMonitoring.MinimaxRegret
public import MathlibExt.Analysis.Convex.ConstrainedOptimization
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Cells and neighbours in partial monitoring

Which action of a partial-monitoring game is best depends on the law of the outcomes. Each action
has a cell: the outcome laws at which that action has the least expected loss. Two cells meet at
the outcome laws where both actions have the least expected loss. Which actions matter, and which
pairs of actions meet along a common face?

* `Game.cell`: the cell $C_a$ of action $a$, the outcome laws $u$ at which
  $\langle \ell_a, u \rangle \le \langle \ell_b, u \rangle$ for every action $b$.
* `Game.IsDominated`, `Game.IsParetoOptimal`, `Game.IsDegenerate`, `Game.IsDuplicate`: an action
  with empty cell, with a nonempty cell of affine dimension $d - 1$, with another nonempty cell,
  and two distinct actions with the same loss row.
* `Game.AreNeighbours`, `Game.incident`: two Pareto-optimal actions whose cells meet in a nonempty
  set of affine dimension $d - 2$, and the actions $N_{ab}$ whose cell contains that set.
* `Game.finrank_vectorSpan_cell_le`: for $d \ge 1$, every cell has affine dimension at most
  $d - 1$.
* `Game.cell_eq_of_loss_eq`: two actions with the same loss row have the same cell.
* `Game.not_areNeighbours_of_card_eq_one`, `Game.not_areNeighbours_of_loss_eq`: with one outcome
  there are no neighbours, and two actions with the same loss row are not neighbours.
* `Game.left_mem_incident`, `Game.right_mem_incident`: both actions of a pair are incident to it.

**Reading.** For $d \ge 1$, a cell lies in the simplex, whose affine dimension is $d - 1$;
Pareto-optimal actions are those whose cell is nonempty and of that dimension, and neighbours share
a face of one dimension less.

## Conventions

Outcome laws are vectors of $\mathbb R^d$, indexed by the outcomes $0, \dots, d - 1$, with
nonnegative entries summing to $1$, and $\langle \cdot, \cdot \rangle$ is the dot product. The
affine dimension of a set is the dimension of the span of the differences of its points. The
dimensions are compared in the integers, so that $d - 2 = -1$ for $d = 1$.

## References

* [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1)][lattimore2020banditonline],
  authors’ free online edition.
* [G. Bartók, D. Foster, D. Pál, A. Rakhlin and C. Szepesvári, *Partial monitoring:
  classification, regret bounds, and algorithms* (§2)][bartok2014partialmonitoringms], authors’
  manuscript.
-/

@[expose] public section

namespace Cslib.MachineLearning.PartialMonitoring

open Matrix MathlibExt.Analysis.Convex.ConstrainedOptimization

namespace Game

variable {k d : ℕ} {Sig : Type}

/-- **The cell of an action in a partial-monitoring game: for a game with $k$ actions, $d$
outcomes and loss rows $\ell_b \in \mathbb R^d$, the cell of action $a$ is
$C_a = \{u \in \Delta_d : \langle \ell_a, u \rangle \le \langle \ell_b, u \rangle$ for every action
$b\}$, the outcome laws at which $a$ has the least expected loss, where $\Delta_d$ is the set of
vectors of $\mathbb R^d$ with nonnegative entries summing to $1$ and the brackets denote the dot
product.**

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1)][lattimore2020banditonline].
-/
def cell (G : Game k d Sig) (a : Fin k) : Set (Fin d → ℝ) :=
  {u | u ∈ simplex d ∧ ∀ b, G.loss a ⬝ᵥ u ≤ G.loss b ⬝ᵥ u}

/-- **A dominated action of a partial-monitoring game: an action whose cell is empty, so that at
no law of the outcomes it has the least expected loss.**

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1)][lattimore2020banditonline].
-/
def IsDominated (G : Game k d Sig) (a : Fin k) : Prop :=
  G.cell a = ∅

/-- **A Pareto-optimal action of a partial-monitoring game with $d$ outcomes: an action whose cell
is nonempty and has affine dimension $d - 1$, the dimension of the span of the differences of its
points.** For $d \ge 1$, the dimension $d - 1$ is that of the simplex of outcome laws itself, and
the comparison is in the integers.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1)][lattimore2020banditonline].
-/
def IsParetoOptimal (G : Game k d Sig) (a : Fin k) : Prop :=
  (G.cell a).Nonempty ∧ (Module.finrank ℝ (vectorSpan ℝ (G.cell a)) : ℤ) = d - 1

/-- **A degenerate action of a partial-monitoring game with $d$ outcomes: an action whose cell is
nonempty and has affine dimension other than $d - 1$, the affine dimension being the dimension of
the span of the differences of its points.** The comparison is in the integers.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1)][lattimore2020banditonline].
-/
def IsDegenerate (G : Game k d Sig) (a : Fin k) : Prop :=
  (G.cell a).Nonempty ∧ (Module.finrank ℝ (vectorSpan ℝ (G.cell a)) : ℤ) ≠ d - 1

/-- **Duplicate actions of a partial-monitoring game: two distinct actions $a \ne b$ with the same
loss row, $\ell_a = \ell_b$, whatever their signals.**

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1)][lattimore2020banditonline].
-/
def IsDuplicate (G : Game k d Sig) (a b : Fin k) : Prop :=
  a ≠ b ∧ G.loss a = G.loss b

/-- **Neighbours in a partial-monitoring game with $d$ outcomes: two Pareto-optimal actions $a$ and
$b$ whose cells meet in a nonempty set $C_a \cap C_b$ of affine dimension $d - 2$, the dimension of
the span of the differences of its points.** The subtraction is in the integers, so that for
$d = 1$ there are no neighbours: an affine dimension is never $-1$.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1)][lattimore2020banditonline].
-/
def AreNeighbours (G : Game k d Sig) (a b : Fin k) : Prop :=
  G.IsParetoOptimal a ∧ G.IsParetoOptimal b ∧ (G.cell a ∩ G.cell b).Nonempty ∧
    (Module.finrank ℝ (vectorSpan ℝ (G.cell a ∩ G.cell b)) : ℤ) = d - 2

/-- **The actions incident to a pair of actions in a partial-monitoring game: for actions $a$ and
$b$ with cells $C_a$ and $C_b$, the set $N_{ab} = \{c : C_a \cap C_b \subseteq C_c\}$ of the
actions whose cell contains the common part of the two cells.**

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1)][lattimore2020banditonline].
-/
def incident (G : Game k d Sig) (a b : Fin k) : Set (Fin k) :=
  {c | G.cell a ∩ G.cell b ⊆ G.cell c}

/-- **In a partial-monitoring game with $d \ge 1$ outcomes, every cell has affine dimension at most
$d - 1$: the span of the differences of the points of a cell has dimension at most $d - 1$.** A
cell lies in the simplex of outcome laws, whose differences sum to $0$.

Source: derived here. -/
theorem finrank_vectorSpan_cell_le [NeZero d] (G : Game k d Sig) (a : Fin k) :
    Module.finrank ℝ (vectorSpan ℝ (G.cell a)) ≤ d - 1 := by
  set φ : (Fin d → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ fun _ ↦ (1 : ℝ) with hφ
  have hle : vectorSpan ℝ (G.cell a) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, Fintype.linearCombination_apply, smul_eq_mul,
      mul_one, vsub_eq_sub, Pi.sub_apply, Finset.sum_sub_distrib, hu.1.2, hv.1.2, sub_self]
  have hsurj : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun r ↦ ⟨Pi.single ⟨0, Nat.pos_of_neZero d⟩ r, ?_⟩
    simp [hφ, Fintype.linearCombination_apply]
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrank
  have := Submodule.finrank_mono hle
  omega

/-- **A partial-monitoring game with a single outcome has no neighbours: for $d = 1$, no two
actions $a$ and $b$ are neighbours.** The common part of two cells would need affine dimension
$d - 2 = -1$, while an affine dimension is a natural number.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1)][lattimore2020banditonline].
-/
theorem not_areNeighbours_of_card_eq_one (G : Game k d Sig) (hd : d = 1) (a b : Fin k) :
    ¬ G.AreNeighbours a b := by
  rintro ⟨-, -, -, h⟩
  subst hd
  omega

/-- **In a partial-monitoring game, two actions $a$ and $b$ with the same loss row,
$\ell_a = \ell_b$, have the same cell: $C_a = C_b$.** So two Pareto-optimal duplicates share a cell
of affine dimension $d - 1$.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1)][lattimore2020banditonline].
-/
theorem cell_eq_of_loss_eq (G : Game k d Sig) {a b : Fin k} (hab : G.loss a = G.loss b) :
    G.cell a = G.cell b := by
  simp only [cell, hab]

/-- **In a partial-monitoring game, two actions $a$ and $b$ with the same loss row,
$\ell_a = \ell_b$, are not neighbours.** Their cells are equal, so the common part of two
Pareto-optimal duplicates is their cell, of affine dimension $d - 1$ and not $d - 2$.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1)][lattimore2020banditonline].
-/
theorem not_areNeighbours_of_loss_eq (G : Game k d Sig) {a b : Fin k}
    (hab : G.loss a = G.loss b) : ¬ G.AreNeighbours a b := by
  rintro ⟨-, ⟨-, hb⟩, -, h⟩
  rw [G.cell_eq_of_loss_eq hab, Set.inter_self, hb] at h
  omega

/-- **In a partial-monitoring game, the first action $a$ of a pair is incident to the pair:
$a \in N_{ab}$, since $C_a \cap C_b \subseteq C_a$.**

Source: derived here. -/
theorem left_mem_incident (G : Game k d Sig) (a b : Fin k) : a ∈ G.incident a b :=
  Set.inter_subset_left

/-- **In a partial-monitoring game, the second action $b$ of a pair is incident to the pair:
$b \in N_{ab}$, since $C_a \cap C_b \subseteq C_b$.**

Source: derived here. -/
theorem right_mem_incident (G : Game k d Sig) (a b : Fin k) : b ∈ G.incident a b :=
  Set.inter_subset_right

end Game

end Cslib.MachineLearning.PartialMonitoring
