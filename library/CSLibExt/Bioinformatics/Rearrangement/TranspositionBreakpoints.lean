/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Rearrangement.SortingByReversals
public import CSLibExt.Complexity.NPComplete.SortingByTranspositionsDefs

/-!
# Breakpoints of a framed permutation

A framed permutation `π` of `⟦0 ; n⟧`, with `n ≥ 1`, `π(0) = 0` and `π(n) = n`, is the list
`[π(0), …, π(n)]` of `SortingByTranspositions.WellFormed`. A pair of positions `(x - 1, x)` with
`1 ≤ x ≤ n` is an adjacency (`IsAdjacency`) when `π(x) = π(x - 1) + 1` and a breakpoint
(`IsBreakpoint`) otherwise; `breakpointCount` counts the breakpoints, as the directed gap count
`SortingByReversals.dirGapCount` of the list.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.TranspositionBreakpoints

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

/-- **Adjacency of a framed permutation.** Let $n \ge 1$ and let $\pi$ be a permutation of
$\{0, \ldots, n\}$ with $\pi(0) = 0$ and $\pi(n) = n$, given as the list
$[\pi(0), \ldots, \pi(n)]$ of a well-formed SORTING BY TRANSPOSITIONS instance with move bound
$0$; the bound plays no role. For $1 \le x \le n$, the pair of positions $(x - 1, x)$ is an
adjacency if $\pi(x) = \pi(x - 1) + 1$.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/transposition-distances/breakpoints-of-a-framed-permutation.md`, which
credits L. Bulteau, G. Fertin and I. Rusu, *Sorting by Transpositions is Difficult*, author-hosted
manuscript for *SIAM Journal on Discrete Mathematics* (2012) (§1.1, opening permutation
convention and Definition 1.4) (not read; unverified); [L. Bulteau, G. Fertin and
I. Rusu, *Sorting by Transpositions is Difficult* (§1.1, permutation convention on p. 2 and
Definition 2 on p. 3)][bulteau2010sorting] (not read; unverified); and [L. Bulteau, G. Fertin
and I. Rusu, *Sorting by Transpositions is Difficult*][bulteau2012sorting] (not read;
unverified). -/
def IsAdjacency (π : {l : List ℕ // WellFormed (l, 0)}) (x : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ π.1.length - 1 ∧ π.1.getD x 0 = π.1.getD (x - 1) 0 + 1

/-- **Breakpoint of a framed permutation.** Let $n \ge 1$ and let $\pi$ be a permutation of
$\{0, \ldots, n\}$ with $\pi(0) = 0$ and $\pi(n) = n$, given as the list
$[\pi(0), \ldots, \pi(n)]$ of a well-formed SORTING BY TRANSPOSITIONS instance with move bound
$0$; the bound plays no role. For $1 \le x \le n$, the pair of positions $(x - 1, x)$ is a
breakpoint if $\pi(x) \ne \pi(x - 1) + 1$, that is, if it is not an adjacency.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/transposition-distances/breakpoints-of-a-framed-permutation.md`, which
credits L. Bulteau, G. Fertin and I. Rusu, *Sorting by Transpositions is Difficult*, author-hosted
manuscript for *SIAM Journal on Discrete Mathematics* (2012) (§1.1, opening permutation
convention and Definition 1.4) (not read; unverified); [L. Bulteau, G. Fertin and
I. Rusu, *Sorting by Transpositions is Difficult* (§1.1, permutation convention on p. 2 and
Definition 2 on p. 3)][bulteau2010sorting] (not read; unverified); and [L. Bulteau, G. Fertin
and I. Rusu, *Sorting by Transpositions is Difficult*][bulteau2012sorting] (not read;
unverified). -/
def IsBreakpoint (π : {l : List ℕ // WellFormed (l, 0)}) (x : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ π.1.length - 1 ∧ π.1.getD x 0 ≠ π.1.getD (x - 1) 0 + 1

/-- **Breakpoint count of a framed permutation.** Let $n \ge 1$ and let $\pi$ be a permutation
of $\{0, \ldots, n\}$ with $\pi(0) = 0$ and $\pi(n) = n$, given as the list
$[\pi(0), \ldots, \pi(n)]$ of a well-formed SORTING BY TRANSPOSITIONS instance with move bound
$0$; the bound plays no role. Its breakpoint count is
$d_b(\pi) = \lvert\{x \in \{1, \ldots, n\} : \pi(x) \ne \pi(x - 1) + 1\}\rvert$, the number
of pairs of consecutive entries $(a, b)$ of the list with $b - a \ne 1$: its directed gap count
(`SortingByReversals.dirGapCount`).

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/transposition-distances/breakpoints-of-a-framed-permutation.md`, which
credits L. Bulteau, G. Fertin and I. Rusu, *Sorting by Transpositions is Difficult*, author-hosted
manuscript for *SIAM Journal on Discrete Mathematics* (2012) (§1.1, opening permutation
convention and Definition 1.4) (not read; unverified); [L. Bulteau, G. Fertin and
I. Rusu, *Sorting by Transpositions is Difficult* (§1.1, permutation convention on p. 2 and
Definition 2 on p. 3)][bulteau2010sorting] (not read; unverified); and [L. Bulteau, G. Fertin
and I. Rusu, *Sorting by Transpositions is Difficult*][bulteau2012sorting] (not read;
unverified). -/
def breakpointCount (π : {l : List ℕ // WellFormed (l, 0)}) : ℕ :=
  SortingByReversals.dirGapCount (π.1.map ((↑) : ℕ → ℤ))

end Cslib.Bioinformatics.Rearrangement.TranspositionBreakpoints
