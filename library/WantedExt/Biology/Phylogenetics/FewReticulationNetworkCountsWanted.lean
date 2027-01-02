/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Domains.Biology.Phylogenetics.FewReticulationNetworkCountsLeafLabelledCountEq
public import Domains.Biology.Phylogenetics.FewReticulationNormalGeneratingFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Domains.Biology.Phylogenetics.NormalNetworkCount
public import Domains.Biology.Phylogenetics.FewReticulationNetworkCountsCardOfIsNetwork
public import Domains.Biology.Phylogenetics.FewReticulationNetworkCountsExistsCardDivFactorialEq

/-!
# Exact counts of tree-child and normal networks with few reticulations

Fuchs, Gittenberger and Mansouri give, for $k = 1, 2, 3$ reticulation vertices, the exponential
generating functions of the vertex-labelled tree-child and normal networks,

$$\star_k(z) = z\,\frac{\tilde a_k^{[\star]}(z^2) - \tilde b_k^{[\star]}(z^2)\sqrt{1 - 2z^2}}
{(1 - 2z^2)^{2k - 1/2}}, \qquad \star \in \{T, N\},$$

the explicit counts they yield,

$$\star_{k,2n+1} = (2n+1)!\Bigl(2^{-n}\binom{2n}{n}\tilde r_k^{[\star]}(n)
- 2^n\,\tilde p_k^{[\star]}(n)\Bigr), \qquad
\tilde\star_{k,\ell} = \frac{\ell!}{(2\ell + 2k - 1)!}\,\star_{k,\,2\ell + 2k - 1},$$

and a labelling theorem: a network with $\ell$ leaves admits exactly $\ell!\,2^{-f}$ distinct
leaf labellings, where $f$ counts its independent vertices and independent pairs of vertices.
The networks and the four counts are
`Domains.Biology.Phylogenetics.FewReticulationNetworkCounts`.

The source defines the independent vertices and pairs through drawings of the network and a
symmetry line, which this module does not formalize. We state two weaker assertions: the
orbit–stabilizer identity for leaf relabellings and the fact that the stabilizer order is a power
of two. We do not identify its exponent with the independent-vertex and independent-pair count.

## References

* Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
  networks with few reticulation vertices: exact enumeration and corrections", Australasian
  Journal of Combinatorics 81 (2021), 257–282, <https://ajc.maths.uq.edu.au/v81.p257>;
  arXiv:2006.15784, <https://doi.org/10.48550/arXiv.2006.15784>, whose numbering is used here:
  Eqs. (3) and (5) with Theorems 1 and 2 (the generating functions), Eqs. (4) and (6) with
  Theorems 3 and 4 of Section 2 (the coefficients), and the Appendix with its Theorem and
  Corollary (the labelling).
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

/-! ### The exponential generating functions -/

/-! ### The explicit counts -/

/-! ### Labelling the leaves

The source's labelling theorem counts the leaf labellings of a network as $\ell!\,2^{-f}$,
where $f$ is the number of its independent vertices and independent pairs of vertices, notions
it defines through drawings of the network and reflection about a symmetry line. That reading
of a drawing is not formalized here, so the two statements below are the steps of its proof
that stand without it: the orbit–stabilizer identity the source gets from Burnside's lemma,
and that the stabilizer has two-power order. Neither states the source's theorem, whose
exponent is $f$.
-/

end WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted
