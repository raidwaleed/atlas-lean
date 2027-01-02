/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.CatalyticLogspace
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Machines.Turing.MultiTape.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A random catalytic content gives expected running time $2^{O(s)}$

The target statement that a catalytic machine with free space $s \ge \log n$ and catalytic space
$c \le 2^{O(s)}$ runs, on every input, in expected time $2^{O(s)}$ over a uniformly random initial
catalytic content, and that $\mathsf{CL} \subseteq \mathsf{ZPP}$.
-/

public section

namespace Cslib.Complexity.Catalytic

open _root_.Turing

/-- **A random catalytic content gives expected running time $2^{O(s)}$, hence
$\mathsf{CL} \subseteq \mathsf{ZPP}$.** Let $M$ be a deterministic catalytic machine with free
space $s : \mathbb{N} \to \mathbb{N}$, $s(n) \ge \log_2 n$, and catalytic space
$c : \mathbb{N} \to \mathbb{N}$ (`Cslib.Complexity.Catalytic.CatalyticallyComputes`), and let
$T_M(x, \tau)$ be its running time on input $x$ with initial catalytic content $\tau$: the step at
which $M$, started from its catalytic start configuration for $x$ and $\tau$, halts
(`Turing.MultiTapeTM.HaltsAt`). Then:

1. if $c \le 2^{O(s)}$, there is $D$ such that for every input $x$ of length $n$,
   $\mathbb{E}_{\tau \in \{0,1\}^{c(n)}}[T_M(x, \tau)] \le 2^{D s(n) + D}$;
2. without the bound on $c$, if $c(n) \ge 1$ for every $n$, there is $D$ such that the average
   running time is at most $c(n) \cdot 2^{D s(n) + D}$;
3. $\mathsf{CL} \subseteq \mathsf{ZPP}$ (`Cslib.Complexity.Catalytic.CL`,
   `Cslib.Complexity.Classes.ZPP`).

The expectation over the $2^{c(n)}$ contents is stated through the sum
$\sum_\tau T_M(x, \tau) \le 2^{c(n)} \cdot 2^{D s(n) + D}$, and $O(s)$ as $D s + D$. The hypothesis
$c(n) \ge 1$ of the second bound is introduced here: the page leaves it implicit, and for
$c(n) = 0$ the bound $c(n) \cdot 2^{O(s)}$ is $0$, while every run takes at least one step.

Source: as stated on the repository page
`graph/roadmap/TheoryOfComputation/complexity-classes/catalytic-space-and-tree-evaluation/`
`catalytic-randomness-and-time/random-catalytic-content-expected-runtime.md`,
which credits Harry Buhrman, Richard Cleve, Michal Koucký, Bruno Loff and Florian Speelman,
*Computing with a Full Memory: Catalytic Space*, STOC (2014), ECCC TR14-053
(not read; unverified).

The page also credits [James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of
Catalytic Space: Capturing Randomness and Time via Compression*][cook2025catalytic] (not read;
unverified). -/
public theorem_wanted sum_haltsAt_le_and_cl_subset_zpp :
    (∀ {k : ℕ} {State : Type} [Finite State] (tm : MultiTapeTM (k + 1) Bool State)
        (s c : ℕ → ℕ) (f : List Bool → List Bool), CatalyticallyComputes tm s c f →
        (∀ n : ℕ, Real.logb 2 n ≤ s n) → (∃ C : ℕ, ∀ n, c n ≤ 2 ^ (C * s n + C)) →
        ∃ D : ℕ, ∀ x : List Bool, ∃ T : (Fin (c x.length) → Bool) → ℕ,
          (∀ τ, tm.HaltsAt (catalyticStart tm.q₀ x (List.ofFn τ)) (T τ)) ∧
            ∑ τ, T τ ≤ 2 ^ c x.length * 2 ^ (D * s x.length + D)) ∧
    (∀ {k : ℕ} {State : Type} [Finite State] (tm : MultiTapeTM (k + 1) Bool State)
        (s c : ℕ → ℕ) (f : List Bool → List Bool), CatalyticallyComputes tm s c f →
        (∀ n : ℕ, Real.logb 2 n ≤ s n) → (∀ n : ℕ, 0 < c n) →
        ∃ D : ℕ, ∀ x : List Bool, ∃ T : (Fin (c x.length) → Bool) → ℕ,
          (∀ τ, tm.HaltsAt (catalyticStart tm.q₀ x (List.ofFn τ)) (T τ)) ∧
            ∑ τ, T τ ≤ 2 ^ c x.length * (c x.length * 2 ^ (D * s x.length + D))) ∧
    CL ⊆ Cslib.Complexity.Classes.ZPP

end Cslib.Complexity.Catalytic
