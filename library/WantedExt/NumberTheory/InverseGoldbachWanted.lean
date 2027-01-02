/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic

/-!
# Reductions for Ostmann's inverse Goldbach problem

The cutoff criterion puts both cases of the problem in terms of eventual agreement.
For the finite case, take $A$ finite by symmetry. For each $a \in A$, choose
$d_a \in A$ different from $a$. Choose pairwise distinct primes $q_a$ larger than every
element of $A$. The congruences $p \equiv a-d_a \pmod{q_a}$ specify a reduced residue
class modulo the product of the $q_a$. If a sufficiently large prime $p$ in this class
is written as $a+b$ with $a \in A$ and $b \in B$, then $d_a+b$ is a multiple of $q_a$
greater than $q_a$, contradicting eventual primality of the sums.

The arithmetic inputs are Mathlib's `Nat.chineseRemainder` and
`Nat.infinite_setOfPred_prime_and_modEq`.
-/

open scoped Pointwise symmDiff

namespace Set

/-- **Finite symmetric difference and eventual agreement.** For any sets $S,T$ of natural
numbers (including the empty set), the set of numbers belonging to exactly one of $S$ and $T$
is finite if and only if there is a natural number $N$ such that for every natural number
$n \ge N$, $n \in S$ if and only if $n \in T$. The cutoff $N$ may be zero. -/
public theorem_wanted finite_symmDiff_iff_exists_forall_ge (S T : Set ℕ) :
    (S ∆ T).Finite ↔ ∃ N : ℕ, ∀ n ≥ N, n ∈ S ↔ n ∈ T

/-- **No eventual prime sumset with a finite summand.** Let $A,B$ be sets of natural numbers,
each with at least two distinct elements. Either set may contain zero. If at least one of the
sets is finite (possibly both), there is no natural number $N$ such that for every natural
number $n \ge N$, membership in $A+B=\{a+b:a\in A,\ b\in B\}$ is equivalent to primality
of $n$. -/
public theorem_wanted not_eventually_prime_sumset_of_finite (A B : Set ℕ)
    (hA : A.Nontrivial) (hB : B.Nontrivial) (hfin : A.Finite ∨ B.Finite) :
    ¬ ∃ N : ℕ, ∀ n ≥ N, n ∈ A + B ↔ Nat.Prime n

end Set
