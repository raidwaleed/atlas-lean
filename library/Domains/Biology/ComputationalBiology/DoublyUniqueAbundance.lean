/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.UniqueLmerAbundance

/-!
# Abundance from unique and doubly-unique substrings under uniform coverage

Reference genomes `G : κ → List β` are indexed by shortest unique substrings and shortest
doubly-unique substrings (words found in exactly two reference genomes). Under uniform coverage
of reads of length `L`, a substring of length `ℓ` of a genome with abundance `p` is expected in
`(L - ℓ + 1) / L * p * (1 - err) ^ ℓ` reads, and abundances are chosen by an integer program
that fits these expected counts to the observed counts.

## Main definitions

* `IsDoublyUniqueTo`, `IsShortestWith`: doubly-unique words and shortest words with a property.
* `SubstringIndex`: per genome, a set of shortest unique and of shortest doubly-unique substrings.
* `expectedCount`, `coverageObjective`: the expected counts and the objective of the program.
* `IsFeasibleAbundance`, `IsOptimalAbundance`: its constraints and its optimal solutions.

## References

* [K. Zhu et al., *Strain level microbial detection and quantification with applications to
  single cell metagenomics*][zhu2022strain] (not read; unverified)
-/

@[expose] public section

open Finset
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (IsUniqueTo)

namespace Domains.Biology.ComputationalBiology.DoublyUniqueAbundance

variable {β κ : Type*}

/-- **Word doubly unique to a reference genome.** For reference genomes $G : \kappa \to$ words over
$\beta$, a word $w$ is doubly unique to $G_k$ with partner $G_j$ when $j \ne k$, $w$ is an infix
(contiguous substring) of both $G_k$ and $G_j$, and $w$ is an infix of no other $G_{k'}$; that is,
$w$ occurs in exactly one reference genome besides $G_k$.

Source: the repository page *Uniform-coverage integer program for abundance with doubly-unique
substrings*
(`uniform-coverage-ilp-for-abundance-with-doubly-unique-substrings.md` in
`strain-level-quantification-from-unique-and-doubly-unique-substrings` under
`graph/roadmap/Biology/bioinformatics/string-indexes-sketches-and-sequence-complexity`), which
credits [K. Zhu et al., *Strain level microbial detection and quantification with applications
to single cell metagenomics* (Methods, query processing stage 2 (constraints (1)–(6)) and the
discussion of query types $A_2$ and $A_3$)][zhu2022strain] (not read; unverified). -/
def IsDoublyUniqueTo (G : κ → List β) (w : List β) (k j : κ) : Prop :=
  j ≠ k ∧ w <:+: G k ∧ w <:+: G j ∧ ∀ k', k' ≠ k → k' ≠ j → ¬ w <:+: G k'

/-- For finitely many reference words and decidable equality on letters and indices, double
uniqueness is decidable. -/
instance decidableIsDoublyUniqueTo [DecidableEq β] [Fintype κ] [DecidableEq κ] (G : κ → List β)
    (w : List β) (k j : κ) : Decidable (IsDoublyUniqueTo G w k j) :=
  inferInstanceAs
    (Decidable (j ≠ k ∧ w <:+: G k ∧ w <:+: G j ∧ ∀ k', k' ≠ k → k' ≠ j → ¬ w <:+: G k'))

/-- **Shortest word with a property.** A word $w$ is a shortest word with a property $P$ of words
when $P(w)$ holds and no proper infix $v$ of $w$ (a contiguous substring $v \ne w$) satisfies
$P$. For the empty word only $P$ itself is required.

Source: the repository page *Uniform-coverage integer program for abundance with doubly-unique
substrings*
(`uniform-coverage-ilp-for-abundance-with-doubly-unique-substrings.md` in
`strain-level-quantification-from-unique-and-doubly-unique-substrings` under
`graph/roadmap/Biology/bioinformatics/string-indexes-sketches-and-sequence-complexity`), which
credits [K. Zhu et al., *Strain level microbial detection and quantification with applications
to single cell metagenomics* (Methods, query processing stage 2 (constraints (1)–(6)) and the
discussion of query types $A_2$ and $A_3$)][zhu2022strain] (not read; unverified). -/
def IsShortestWith (P : List β → Prop) (w : List β) : Prop :=
  P w ∧ ∀ v, v <:+: w → v ≠ w → ¬ P v

/-- **Index of shortest unique and doubly-unique substrings.** For reference genomes
$G : \kappa \to$ words over $\beta$, an index keeps, for each genome $G_i$, a finite set of
shortest words unique to $G_i$ (infixes of $G_i$ and of no other reference genome, with no proper
infix of that kind) and a finite set of pairs $(d, j)$ where $d$ is a shortest word doubly unique
to $G_i$ with partner $G_j$ (`IsDoublyUniqueTo`). Either set may be empty.

Source: the repository page *Uniform-coverage integer program for abundance with doubly-unique
substrings*
(`uniform-coverage-ilp-for-abundance-with-doubly-unique-substrings.md` in
`strain-level-quantification-from-unique-and-doubly-unique-substrings` under
`graph/roadmap/Biology/bioinformatics/string-indexes-sketches-and-sequence-complexity`), which
credits [K. Zhu et al., *Strain level microbial detection and quantification with applications
to single cell metagenomics* (Methods, query processing stage 2 (constraints (1)–(6)) and the
discussion of query types $A_2$ and $A_3$)][zhu2022strain] (not read; unverified). -/
structure SubstringIndex (G : κ → List β) where
  /-- The kept shortest unique substrings $u_{i,l}$ of each genome $G_i$. -/
  uniq : κ → Finset (List β)
  /-- The kept shortest doubly-unique substrings $d_{i,l}$ of each $G_i$, with partner index. -/
  doubly : κ → Finset (List β × κ)
  /-- Each kept word of $G_i$ is a shortest word unique to $G_i$. -/
  uniq_shortest : ∀ i, ∀ u ∈ uniq i, IsShortestWith (fun v => IsUniqueTo G v i) u
  /-- Each kept pair $(d, j)$ of $G_i$ has $d$ a shortest word doubly unique to $G_i$ with partner
  $G_j$. -/
  doubly_shortest : ∀ i, ∀ d ∈ doubly i, IsShortestWith (fun v => IsDoublyUniqueTo G v i d.2) d.1

/-- **Expected count of a substring under uniform coverage.** For reads of length $L$, a
substring of length $\ell$ of a genome (or pair of genomes) of total abundance $p$ and a per-base
substitution error rate $\mathrm{err}$, the expected count is
$\frac{L - \ell + 1}{L}\, p\, (1 - \mathrm{err})^{\ell}$, computed in the reals. For $L = 0$, with
$x / 0$ read as $0$, the expected count is $0$. The page considers lengths $\ell \le L$; applying
the formula to every length, so that the factor $L - \ell + 1$ is negative for $\ell > L + 1$, is
introduced here.

Source: the repository page *Uniform-coverage integer program for abundance with doubly-unique
substrings*
(`uniform-coverage-ilp-for-abundance-with-doubly-unique-substrings.md` in
`strain-level-quantification-from-unique-and-doubly-unique-substrings` under
`graph/roadmap/Biology/bioinformatics/string-indexes-sketches-and-sequence-complexity`), which
credits [K. Zhu et al., *Strain level microbial detection and quantification with applications
to single cell metagenomics* (Methods, query processing stage 2 (constraints (1)–(6)) and the
discussion of query types $A_2$ and $A_3$)][zhu2022strain] (not read; unverified). -/
noncomputable def expectedCount (L len : ℕ) (p err : ℝ) : ℝ :=
  ((L : ℝ) - len + 1) / L * p * (1 - err) ^ len

/-- **Objective of the uniform-coverage program.** For reads of length $L$, an index $I$ of
shortest unique substrings $u_{i,l}$ and shortest doubly-unique substrings $d_{i,l}$ with
partners $j(i,l)$ (`SubstringIndex`), observed read counts $c(w)$ of the indexed substrings, an
error rate $\mathrm{err}$ and abundances $p$, the objective is
$\sum_i \bigl(\frac{1}{n_{u_i}} \sum_l |c(u_{i,l}) - e(u_{i,l})| + \frac{1}{n_{d_i}} \sum_l
|c(d_{i,l}) - e(d_{i,l})|\bigr)$, where $n_{u_i}$ and $n_{d_i}$ are the numbers of indexed
substrings of $G_i$, $e(u_{i,l})$ is the expected count (`expectedCount`) of $u_{i,l}$ with
abundance $p_i$ and $e(d_{i,l})$ that of $d_{i,l}$ with abundance $p_i + p_{j(i,l)}$. A genome with
no indexed substring of a kind contributes $0$ for that kind.

Source: the repository page *Uniform-coverage integer program for abundance with doubly-unique
substrings*
(`uniform-coverage-ilp-for-abundance-with-doubly-unique-substrings.md` in
`strain-level-quantification-from-unique-and-doubly-unique-substrings` under
`graph/roadmap/Biology/bioinformatics/string-indexes-sketches-and-sequence-complexity`), which
credits [K. Zhu et al., *Strain level microbial detection and quantification with applications
to single cell metagenomics* (Methods, query processing stage 2 (constraints (1)–(6)) and the
discussion of query types $A_2$ and $A_3$)][zhu2022strain] (not read; unverified). -/
noncomputable def coverageObjective [Fintype κ] {G : κ → List β} (L : ℕ) (I : SubstringIndex G)
    (c : List β → ℕ) (err : ℝ) (p : κ → ℝ) : ℝ :=
  ∑ i, ((∑ u ∈ I.uniq i, |(c u : ℝ) - expectedCount L u.length (p i) err|) / (I.uniq i).card +
    (∑ d ∈ I.doubly i, |(c d.1 : ℝ) - expectedCount L d.1.length (p i + p d.2) err|) /
      (I.doubly i).card)

/-- **Constraints of the uniform-coverage program.** For reference genomes $G$, reads of length
$L$, $n$ reads, an index $I$ (`SubstringIndex`) with observed counts $c$, a cap $p_{\max}$, a
noise threshold $\tau$ and lower bounds $b_i$, presence indicators $\delta$ and abundances $p$ are
feasible when, for every genome $G_i$: $\delta_i \in \{0, 1\}$, $0 \le p_i \le \delta_i\,p_{\max}$,
$\delta_i = 0$ when the total count of its indexed unique substrings and the total count of its
indexed doubly-unique substrings are both below $\tau$, and $p_i \ge b_i$ when $\delta_i = 1$; and
the read budget $\sum_i |G_i|\,p_i \le n L$ holds. The lower bounds $b_i$ are supplied with the
problem; no formula for them is fixed.

Source: the repository page *Uniform-coverage integer program for abundance with doubly-unique
substrings*
(`uniform-coverage-ilp-for-abundance-with-doubly-unique-substrings.md` in
`strain-level-quantification-from-unique-and-doubly-unique-substrings` under
`graph/roadmap/Biology/bioinformatics/string-indexes-sketches-and-sequence-complexity`), which
credits [K. Zhu et al., *Strain level microbial detection and quantification with applications
to single cell metagenomics* (Methods, query processing stage 2 (constraints (1)–(6)) and the
discussion of query types $A_2$ and $A_3$)][zhu2022strain] (not read; unverified). -/
def IsFeasibleAbundance [Fintype κ] {G : κ → List β} (L n : ℕ) (I : SubstringIndex G)
    (c : List β → ℕ) (pmax τ : ℝ) (b : κ → ℝ) (δ p : κ → ℝ) : Prop :=
  (∀ i, (δ i = 0 ∨ δ i = 1) ∧ 0 ≤ p i ∧ p i ≤ δ i * pmax ∧
    ((∑ u ∈ I.uniq i, (c u : ℝ)) < τ ∧ (∑ d ∈ I.doubly i, (c d.1 : ℝ)) < τ → δ i = 0) ∧
    (δ i = 1 → b i ≤ p i)) ∧
  ∑ i, ((G i).length : ℝ) * p i ≤ n * L

/-- **Uniform-coverage integer program for abundance with doubly-unique substrings.** Let
$G : \kappa \to$ words over $\beta$ be finitely many reference genomes, $L$ the read length and $n$
the number of reads. For each genome $G_i$ keep a set of shortest unique substrings $u_{i,l}$
(infixes of $G_i$ and of no other reference genome, with no proper infix of that kind) and a set
of shortest doubly-unique substrings $d_{i,l}$ (infixes of $G_i$ and of exactly one other genome
$G_{j(i,l)}$, with no proper infix of that kind) (`SubstringIndex`), and let $c(w)$ be the
observed read count of each indexed substring. Presence indicators $\delta$ and abundances $p$
are optimal when they satisfy the constraints (`IsFeasibleAbundance`) and minimize, among all
$\delta'$, $p'$ satisfying them, the objective (`coverageObjective`)
$\sum_i \bigl(\frac{1}{n_{u_i}} \sum_l |c(u_{i,l}) - e(u_{i,l})| + \frac{1}{n_{d_i}} \sum_l
|c(d_{i,l}) - e(d_{i,l})|\bigr)$ with
$e(u_{i,l}) = \frac{L - |u_{i,l}| + 1}{L}\, p_i\, (1 - \mathrm{err})^{|u_{i,l}|}$ and
$e(d_{i,l}) = \frac{L - |d_{i,l}| + 1}{L}\, (p_i + p_{j(i,l)})\, (1 - \mathrm{err})^{|d_{i,l}|}$
for the estimated error rate $\mathrm{err}$. The constraints are $\delta_i \in \{0, 1\}$,
$0 \le p_i \le \delta_i\,p_{\max}$, $\delta_i = 0$ when both counts of $G_i$ (totals over its
indexed unique and over its indexed doubly-unique substrings) are below a noise threshold
$\tau$, $p_i \ge b_i$ when $\delta_i = 1$ for given lower bounds $b_i$, and
$\sum_i |G_i|\,p_i \le n L$. The counts $c$ are data: the page describes them as the numbers of
conflict-free reads of the query that contain each indexed substring.

Source: the repository page *Uniform-coverage integer program for abundance with doubly-unique
substrings*
(`uniform-coverage-ilp-for-abundance-with-doubly-unique-substrings.md` in
`strain-level-quantification-from-unique-and-doubly-unique-substrings` under
`graph/roadmap/Biology/bioinformatics/string-indexes-sketches-and-sequence-complexity`), which
credits [K. Zhu et al., *Strain level microbial detection and quantification with applications
to single cell metagenomics* (Methods, query processing stage 2 (constraints (1)–(6)) and the
discussion of query types $A_2$ and $A_3$)][zhu2022strain] (not read; unverified). -/
def IsOptimalAbundance [Fintype κ] {G : κ → List β} (L n : ℕ) (I : SubstringIndex G)
    (c : List β → ℕ) (err pmax τ : ℝ) (b : κ → ℝ) (δ p : κ → ℝ) : Prop :=
  IsFeasibleAbundance L n I c pmax τ b δ p ∧
    ∀ δ' p', IsFeasibleAbundance L n I c pmax τ b δ' p' →
      coverageObjective L I c err p ≤ coverageObjective L I c err p'

end Domains.Biology.ComputationalBiology.DoublyUniqueAbundance
