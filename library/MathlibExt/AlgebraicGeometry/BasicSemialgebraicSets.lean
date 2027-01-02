/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic

/-!
# Basic semialgebraic sets

A subset of $\mathbb{R}^n$ is basic semialgebraic when finitely many real polynomials describe
it, the first few by strict inequalities $p_i(x) < 0$ and the others by weak inequalities
$p_j(x) \le 0$. This module defines the collection of these subsets.

## Implementation notes

The collection `basicSemialgebraicSets n hn` consists of the sets
`{x | (∀ i, i.val < ℓ → eval x (p i) < 0) ∧ (∀ j, ℓ ≤ j.val → eval x (p j) ≤ 0)}` for
`ℓ ≤ m` and `p : Fin m → MvPolynomial (Fin n) ℝ`. Its specification, membership of `S` exactly
when such a presentation describes the points of `S`, follows by set extensionality. The
construction does not use the hypothesis `1 ≤ n`.

Every basic semialgebraic set is semialgebraic in the sense of `TauCeti.IsSemialgebraic`; the
tests check this.
-/

@[expose] public section

namespace WantedExt.Dynamics.BasicSemialgebraicSetsWanted

/-- **Basic semialgebraic sets.** Let $n \ge 1$. A subset $S$ of $\mathbb{R}^n$ is basic
semialgebraic when there are integers $0 \le \ell \le m$ and real polynomials
$p_1, \dots, p_m$ in $n$ variables such that $x \in S$ exactly when $p_i(x) < 0$ for
every $1 \le i \le \ell$ and $p_j(x) \le 0$ for every $\ell < j \le m$; a condition over
an empty index range is vacuous. This is the collection of all such subsets of $\mathbb{R}^n$.

Source: A. Arbieto and C. Matheus, "Decidability of chaos for some families of dynamical
systems", Foundations of Computational Mathematics 4 (2004), no. 3,
doi:10.1007/s10208-003-0085-y; arXiv:math/0212101v2, Section 2, Computational Results,
paragraph preceding Proposition 2.5 (p. 5). -/
def basicSemialgebraicSets (n : ℕ) (hn : 1 ≤ n) :
    { C : Set (Set (Fin n → ℝ)) //
      ∀ S : Set (Fin n → ℝ), S ∈ C ↔
        ∃ (m ℓ : ℕ) (_ : ℓ ≤ m) (p : Fin m → MvPolynomial (Fin n) ℝ),
          ∀ x : Fin n → ℝ, x ∈ S ↔
            (∀ i : Fin m, i.val < ℓ → MvPolynomial.eval x (p i) < 0) ∧
            (∀ j : Fin m, ℓ ≤ j.val → MvPolynomial.eval x (p j) ≤ 0) } :=
  ⟨{S | ∃ (m ℓ : ℕ) (_ : ℓ ≤ m) (p : Fin m → MvPolynomial (Fin n) ℝ),
      S = {x | (∀ i : Fin m, i.val < ℓ → MvPolynomial.eval x (p i) < 0) ∧
        (∀ j : Fin m, ℓ ≤ j.val → MvPolynomial.eval x (p j) ≤ 0)}},
    fun S => by
      -- The dimension hypothesis is not needed by the construction.
      have _ := hn
      simp only [Set.mem_ofPred_eq, Set.ext_iff]⟩

end WantedExt.Dynamics.BasicSemialgebraicSetsWanted
