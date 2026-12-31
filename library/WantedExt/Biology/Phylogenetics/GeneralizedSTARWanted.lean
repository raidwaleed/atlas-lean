/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.AhoTreeCharacterization
public import Domains.Biology.PopulationGenetics.InternodeDistanceVarianceModel

/-! # Generalized STAR species-tree estimation -/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.Phylogenetics.GeneralizedSTAR

open Filter Finset Topology
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open WantedExt.Biology.AhoTreeCharacterizationWanted (lcaCluster)
open WantedExt.Biology.InternodeDistanceVarianceWanted (WellFormed geneSampleProb)

/-- **Taxon cluster families.** A finite set of subsets of the `n` taxon labels, not
necessarily a hierarchy. -/
abbrev Clusters (n : ℕ) := Finset (Finset (Fin n))

/-- **Taxon tables.** A real entry for each ordered pair of the `n` labels, with no
symmetry, sign or diagonal condition built into the type. -/
abbrev Table (n : ℕ) := Fin n → Fin n → ℝ

variable {n : ℕ}

/-- **Species-tree clusters after contraction.** Keep each singleton leaf cluster and each
internal cluster that is the full taxon set or has a positive stored length. -/
def topology : SpeciesTree n → Clusters n
  | .leaf i => {{i}}
  | .node l r t =>
    let C := l.taxa ∪ r.taxa
    let H := topology l ∪ topology r
    if C = univ ∨ 0 < t then insert C H else H

/-- **Generalized STAR distance.** For distinct labels, count the clusters other than the
full set containing both. Return twice the height at that depth, or zero if the depth is
outside the numbering. Diagonal entries are zero. -/
def distance (a : Fin n → ℝ) (G : Clusters n) (x y : Fin n) : ℝ :=
  let k := ((G.erase univ).filter fun C => x ∈ C ∧ y ∈ C).card
  if x = y then 0 else if hk : k < n then 2 * a ⟨k, hk⟩ else 0

/-- **Mean generalized STAR table.** Sum the distance tables over all cluster families,
weighting each by its multispecies coalescent mass for `T`. The weights need not be
probabilities if branch lengths are negative. -/
def expected (a : Fin n → ℝ) (T : SpeciesTree n) : Table n := fun x y =>
  ∑ G : Clusters n, geneTreeProb T (· = G) * distance a G x y

/-- **Ultrametric fit with a prescribed height relation.** The clusters form a hierarchy
on all labels with real heights, zero at singletons. For each strict inclusion the smaller
and larger heights satisfy `R`, and each entry of `d` is twice the height of the smallest
cluster containing the pair. Strict and weak inequalities give strong and weak fit. -/
def Fits (R : ℝ → ℝ → Prop) (H : Clusters n) (d : Table n) : Prop :=
  IsHierarchy univ H ∧ ∃ h : Finset (Fin n) → ℝ, (∀ x, h {x} = 0) ∧
    (∀ C ∈ H, ∀ D ∈ H, C ⊂ D → R (h C) (h D)) ∧
    ∀ x y, d x y = 2 * h (lcaCluster H x y)

/-- **Rooted tree selector.** A function taking any real taxon table to a hierarchy on all
labels. The selector need not return a binary hierarchy on arbitrary input. -/
abbrev Selector (n : ℕ) := Table n → {H : Clusters n // IsHierarchy univ H}

/-- **Local recovery of binary trees.** At each table strongly fitting a binary hierarchy,
the selector returns that hierarchy throughout some neighbourhood restricted to symmetric,
nonnegative tables with zero diagonal. -/
def Recovers (select : Selector n) : Prop :=
  ∀ H, IsBinaryHierarchy univ H → ∀ d, Fits (· < ·) H d →
    ∀ᶠ d' in 𝓝 d, (∀ x, d' x x = 0) → (∀ x y, d' x y = d' y x ∧ 0 ≤ d' x y) →
      (select d').val = H

/-- **Generalized STAR recovery probability.** Sum the product weights of the `m`-gene
samples whose average distance table selects the contracted topology of `T`. For nonnegative
lengths these weights give the independent sample law. At `m = 0` the average is zero. -/
def successProb (a : Fin n → ℝ) (T : SpeciesTree n) (select : Selector n) (m : ℕ) : ℝ :=
  ∑ sample : Fin m → Clusters n,
    let avg : Table n := fun x y => (∑ j, distance a (sample j) x y) / (m : ℝ)
    if (select avg).val = topology T then geneSampleProb T sample else 0

/-- **Changing designated branch lengths.** At each internal node whose taxon cluster
belongs to `I`, replace its stored length by `s` if the original length is positive.
All other lengths, including zero lengths used for contractions, stay fixed. -/
def grow (I : Clusters n) (s : ℝ) : SpeciesTree n → SpeciesTree n
  | .leaf i => .leaf i
  | .node l r t => .node (grow I s l) (grow I s r)
      (if 0 < t ∧ l.taxa ∪ r.taxa ∈ I then s else t)

/-- **Boundary mean of generalized STAR distances.** The mean table converges to `d` as
the common replacement length for the designated positive lengths tends to infinity.
With no such lengths, this is convergence of the constant mean table. -/
def BoundaryMean (a : Fin n → ℝ) (T : SpeciesTree n) (I : Clusters n) (d : Table n) : Prop :=
  Tendsto (fun s => expected a (grow I s T)) atTop (𝓝 d)

/-- **Consistency of generalized STAR node numberings.** For $N=n+1$ taxa, take a nonincreasing
sequence $a_0,\ldots,a_{N-1}=0$ with a strict drop between consecutive internal depths
$i,i+1$ with $i+1<N-1$ (so $N\ge 3$). A drop only to the final leaf value does not count:
constant internal heights give a constant off-diagonal table.
Sample one lineage per taxon under the multispecies coalescent. In a rooted gene tree the
distance between distinct leaves is twice $a_i$ at the depth $i$ of their most recent common
ancestor, counting edges from the root; diagonal entries are zero.

For any rooted species tree with positive finite internal lengths in coalescent units, the
probability-weighted mean of these tables strongly fits its topology: it is realised by an
ultrametric tree of that topology with positive edge lengths. Zero-length edges of a binary
resolution are contracted, not counted as species-tree edges. For a binary topology, any
selector recovering each binary topology on all tables strongly fitting it and continuous
there returns the true topology from the average of $m$ independent gene tables with
probability tending to one as $m$ tends to infinity.

Allow also infinite internal lengths, taking the mean in the limit as the designated lengths
tend to infinity together. For a strictly decreasing sequence this mean strongly fits every
species-tree topology. Otherwise some binary species tree has a mean fitting only weakly:
nonnegative edge lengths suffice but positive ones do not.

The internal-drop requirement is the corrected numbering condition.

Source: [E. S. Allman, J. H. Degnan and J. A. Rhodes, *Species tree inference by the STAR
method, and generalizations* (arXiv:1204.4413, Theorems 3.2 and 3.5, Corollary 3.3)
(not read; unverified)][allman2012star]. -/
theorem_wanted generalizedSTAR_consistency (a : Fin (n + 1) → ℝ) (ha : Antitone a)
    (hleaf : a (Fin.last n) = 0) (hdrop : ∃ i : Fin n, i.val + 1 < n ∧ a i.succ < a i.castSucc) :
    (∀ T : SpeciesTree (n + 1), WellFormed T → T.NonnegLengths →
      Fits (· < ·) (topology T) (expected a T) ∧
      (IsBinaryHierarchy univ (topology T) → ∀ select, Recovers select →
        Tendsto (successProb a T select) atTop (𝓝 1)) ∧
      (StrictAnti a → ∀ I, ∃ d, BoundaryMean a T I d ∧ Fits (· < ·) (topology T) d)) ∧
    (¬ StrictAnti a → ∃ T : SpeciesTree (n + 1), ∃ I d, WellFormed T ∧ T.NonnegLengths ∧
      IsBinaryHierarchy univ (topology T) ∧ BoundaryMean a T I d ∧
      Fits (· ≤ ·) (topology T) d ∧ ¬ Fits (· < ·) (topology T) d)

end WantedExt.Biology.Phylogenetics.GeneralizedSTAR
