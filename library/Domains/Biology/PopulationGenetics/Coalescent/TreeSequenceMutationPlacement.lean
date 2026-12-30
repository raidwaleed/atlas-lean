/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Coalescent.TreeSequenceTables
public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability

/-!
# Continuous mutation placement on a tree sequence

Mutations are placed on a tree sequence, given as valid tables
(`TreeSequenceTables.Tables.IsValid`), with continuous genomic positions and times. The mutation
rate is piecewise constant along the genome (`RateMap`), and the interval of each edge is split
at its change points (`RateMap.pieces`). On each piece of each edge a Poisson number of mutations
is placed, each at an independent uniform position and time (`piecePlacement`), and the draws
are independent across edges and pieces (`placementLaw`).

## Implementation notes

The Poisson count of a piece is drawn from `ProbabilityTheory.poissonMeasureKernel`. The outcome
of a piece is the count `N` together with its `N` pairs of position and time, a point of
`Σ n : ℕ, Fin n → ℝ × ℝ`. For comparison, the infinite-sites mutation kernel
`MathlibExt.Biology.PopulationGenetics.Coalescent.branchMutationKernel` draws only independent
Poisson counts on the branches of a genealogy, without positions or times.
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.TreeSequenceMutationPlacement

open MeasureTheory ProbabilityTheory TreeSequenceTables
open scoped NNReal

/-- **Piecewise constant mutation rate.** A mutation rate along the genome, per unit of genomic
length per unit of time, that changes only at finitely many positions: a finite set $P$ of change
points and a rate $\mu(x) \ge 0$ at each genomic position $x$, with $\mu(x) = \mu(y)$ whenever
$x \le y$ and no change point lies in $(x, y]$.

Source: as defined on the repository page `graph/roadmap/Biology/coalescent-theory/`
`site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/`
`mutation-placement-on-local-trees/continuous-mutation-placement-on-a-tree-sequence.md`, which
credits [F. Baumdicker et al., *Efficient ancestry and mutation simulation with msprime 1.0*
(Appendix, “Mutation generation”, first two paragraphs)][baumdicker2022msprime] (not read;
unverified). -/
structure RateMap where
  /-- The finite set of change points. -/
  breaks : Finset ℝ
  /-- The mutation rate at each genomic position. -/
  rate : ℝ → ℝ≥0
  /-- The rate is constant between change points. -/
  rate_eq : ∀ x y, x ≤ y → (∀ z ∈ breaks, z ∉ Set.Ioc x y) → rate x = rate y

/-- **Rate pieces of a genomic interval.** For a piecewise constant mutation rate with change
points $P$ and a genomic interval $[a, b)$, split $[a, b)$ at the change points of the rate: the
pieces are the intervals $[c_{i-1}, c_i)$ for $1 \le i \le m$, where $a = c_0$, $c_m = b$ and
$c_1 < \cdots < c_{m-1}$ are the change points in $(a, b)$. Splitting at every listed change
point, including one where the rate takes the same value on both sides, is introduced here; the
page splits at the changes of the rate.

Source: as defined on the repository page `graph/roadmap/Biology/coalescent-theory/`
`site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/`
`mutation-placement-on-local-trees/continuous-mutation-placement-on-a-tree-sequence.md`, which
credits [F. Baumdicker et al., *Efficient ancestry and mutation simulation with msprime 1.0*
(Appendix, “Mutation generation”, first two paragraphs)][baumdicker2022msprime] (not read;
unverified). -/
def RateMap.pieces (R : RateMap) (a b : ℝ) : List (ℝ × ℝ) :=
  -- The rate is constant on each piece, by `RateMap.rate_eq`.
  let c := a :: (R.breaks.filter fun z ↦ a < z ∧ z < b).sort ++ [b]
  c.zip c.tail

/-- **Mutation placement on a rate piece of an edge.** Let an edge connect a child at time $s$ to
a parent at time $t > s$, times measured backwards, and let $[u, v)$ with $u < v$ be a piece of
its genomic interval, with mutation rate $\mu \ge 0$ per unit of genomic length per unit of time.
The placement law on the piece: draw a count $N \sim \operatorname{Poisson}(\mu (v - u)(t - s))$;
given $N$, draw $N$ independent pairs of genomic position and mutation time, each with the
product of the uniform laws on $[u, v)$ and $[s, t)$. The outcome is $N$ with its $N$ pairs. The
page takes $u < v$ and $s < t$; the definition does not require them: if $u \ge v$ or $s \ge t$,
the mean is read as $0$ and no mutation is placed.

Source: as defined on the repository page `graph/roadmap/Biology/coalescent-theory/`
`site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/`
`mutation-placement-on-local-trees/continuous-mutation-placement-on-a-tree-sequence.md`, which
credits [F. Baumdicker et al., *Efficient ancestry and mutation simulation with msprime 1.0*
(Appendix, “Mutation generation”, first two paragraphs)][baumdicker2022msprime] (not read;
unverified). -/
def piecePlacement (μ : ℝ≥0) (u v s t : ℝ) : Measure (Σ n : ℕ, Fin n → ℝ × ℝ) :=
  (poissonMeasureKernel (μ * (v - u).toNNReal * (t - s).toNNReal)).bind fun n ↦
    (Measure.pi fun _ : Fin n ↦
      (cond volume (Set.Ico u v)).prod (cond volume (Set.Ico s t))).map (Sigma.mk n)

/-- **Continuous mutation placement on a tree sequence.** Fix a tree sequence with real genomic
positions, given as valid tables, and a piecewise constant mutation rate. Each edge connects a
child at time $s$ to a parent at time $t > s$, times measured backwards, over a genomic interval
$[a, b)$ with $a < b$; split $[a, b)$ at the change points of the rate. The placement law draws,
independently across edges and rate pieces, the mutations on each piece $[u, v)$ of each edge:
a count $N \sim \operatorname{Poisson}(\mu (v - u)(t - s))$, with $\mu$ the rate on the piece,
and given $N$, $N$ independent pairs of genomic position and mutation time, each with the product
of the uniform laws on $[u, v)$ and $[s, t)$. This specifies positions and times, not the
ancestral or derived alleles.

Source: as defined on the repository page `graph/roadmap/Biology/coalescent-theory/`
`site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/`
`mutation-placement-on-local-trees/continuous-mutation-placement-on-a-tree-sequence.md`, which
credits [F. Baumdicker et al., *Efficient ancestry and mutation simulation with msprime 1.0*
(Appendix, “Mutation generation”, first two paragraphs)][baumdicker2022msprime] (not read;
unverified). -/
def placementLaw {S : Type*} (T : {T : Tables S // T.IsValid}) (R : RateMap) :
    Measure ((e : Fin T.1.edges.length) →
      Fin (R.pieces T.1.edges[e].left T.1.edges[e].right).length → Σ n : ℕ, Fin n → ℝ × ℝ) :=
  Measure.pi fun e ↦ Measure.pi fun j ↦
    piecePlacement (R.rate (R.pieces T.1.edges[e].left T.1.edges[e].right)[j].1)
      (R.pieces T.1.edges[e].left T.1.edges[e].right)[j].1
      (R.pieces T.1.edges[e].left T.1.edges[e].right)[j].2
      (T.1.time T.1.edges[e].child) (T.1.time T.1.edges[e].parent)

end Domains.Biology.PopulationGenetics.Coalescent.TreeSequenceMutationPlacement
