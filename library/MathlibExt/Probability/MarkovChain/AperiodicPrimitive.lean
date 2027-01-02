/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.NumberTheory.FrobeniusNumber

import MathlibExt.Combinatorics.Digraph.CyclicClasses

/-!
# Irreducible aperiodic matrices are primitive

A square matrix $P$ with nonnegative real entries is irreducible, in the sense of Markov chains,
when every index $j$ can be reached from every index $i$: $(P^n)_{ij} > 0$ for some $n \ge 0$.
It is aperiodic when, for every index $i$, the times $n \ge 1$ with $(P^n)_{ii} > 0$ have
greatest common divisor $1$. This file shows that such a matrix is primitive: some positive
power of $P$ has all entries positive. For the transition matrix of a finite Markov chain, these
are the irreducibility and the aperiodicity of the chain, and primitivity is the hypothesis of
the convergence theorem `MathlibExt.Probability.FiniteMarkovChainConvergence.tendsto_pow_apply`.

* `MathlibExt.Probability.AperiodicPrimitive.isPrimitive_of_irreducible_of_aperiodic`: the
  statement.

The proof reads the entries of the powers of $P$ as walks in the graph of its positive entries,
with Mathlib's `Matrix.pow_apply_pos_iff_nonempty_path`. The cyclic classes of
`MathlibExt.Combinatorics.Digraph.CyclicClasses` show that the period of that graph divides
every return time (`Quiver.CyclicClasses.walk_phase`), so the period is $1$, and the criterion for
primitive digraphs `Quiver.CyclicClasses.primitive_iff` gives one length of walks between all
pairs of states.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019),
  Lemma 5.6.5, p. 313.
-/

@[expose] public section

open Matrix Quiver

namespace MathlibExt.Probability.AperiodicPrimitive

/-- **Irreducible aperiodic matrices are primitive. Let $S$ be a finite set with decidable equality
and $P$ a real $S \times S$ matrix with nonnegative entries. Assume that $P$ is irreducible, that
is, for all $i, j \in S$ there is $n \ge 0$ with $(P^n)_{ij} > 0$, and aperiodic, that is, for every
$i \in S$ the integers $n \ge 1$ with $(P^n)_{ii} > 0$ have greatest common divisor $1$. Then $P$ is
primitive: there is $k > 0$ such that every entry of $P^k$ is positive.** Here $P^0$ is the identity
matrix.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press
(2019), Lemma 5.6.5, p. 313, in substance, for one state; the extension to all pairs of states
is derived here. -/
theorem isPrimitive_of_irreducible_of_aperiodic {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (hirr : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j)
    (haper : ∀ i, Nat.setGcd {n | 1 ≤ n ∧ 0 < (P ^ n) i i} = 1) : P.IsPrimitive := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨r⟩⟩
  · exact ⟨hP, 1, one_pos, fun i ↦ isEmptyElim i⟩
  let _ : Quiver S := toQuiver P
  have hpath : ∀ n i j, 0 < (P ^ n) i j ↔ n ∈ CyclicClasses.spectrum i j := by
    intro n i j
    rw [pow_apply_pos_iff_nonempty_path hP]
    exact ⟨fun ⟨p⟩ ↦ ⟨p.1, p.2⟩, fun ⟨p, hp⟩ ↦ ⟨⟨p, hp⟩⟩⟩
  have hconn : IsStronglyConnected S := fun i j ↦ by
    obtain ⟨n, hn⟩ := hirr i j
    obtain ⟨p, -⟩ := (hpath n i j).1 hn
    exact ⟨p⟩
  have hdvd : ∀ n ∈ {n | 1 ≤ n ∧ 0 < (P ^ n) r r}, CyclicClasses.period r ∣ n := by
    rintro n ⟨-, hn⟩
    obtain ⟨p, rfl⟩ := (hpath n r r).1 hn
    have h := CyclicClasses.walk_phase hconn r p
    have h0 : ((p.length : ℕ) : ZMod (CyclicClasses.period r)) = 0 := by simpa using h
    exact (ZMod.natCast_eq_zero_iff _ _).1 h0
  have hper : CyclicClasses.period r = 1 := Nat.dvd_one.1 (haper r ▸ Nat.dvd_setGcd_iff.2 hdvd)
  obtain ⟨B, hB⟩ := (CyclicClasses.primitive_iff hconn r).1 hper
  exact ⟨hP, B + 1, Nat.succ_pos B, fun i j ↦ (hpath _ i j).2 (hB _ (Nat.le_succ B) i j)⟩

end MathlibExt.Probability.AperiodicPrimitive
