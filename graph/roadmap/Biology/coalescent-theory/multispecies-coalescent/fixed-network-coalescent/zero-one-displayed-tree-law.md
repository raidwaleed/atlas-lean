# Zero-one inheritance gives the displayed species-tree law

Let $N$ be a finite rooted binary, time-consistent network with leaves labelled bijectively by
$X=\{0,\ldots,n-1\}$, $n\geq 1$. Sample one lineage per taxon at one locus, with
[independent inheritance](lineage-process.md), finite edge lengths $t_e\geq 0$ in coalescent
units and an infinite root branch. Suppose that every reticulation has one incoming edge of
probability $1$ and the other of probability $0$.

Form the [selected displayed topology](zero-one-displayed-topology.md) by retaining the
probability-one edges, pruning unlabelled leaves and suppressing single-child vertices. Give each
remaining edge $a$ the length

$$
\ell_a=\sum_{e\in P_a} t_e,
$$

where $P_a$ is the path between its endpoints in the pruned tree before suppression. Keep an
edge even when $\ell_a=0$. Treat any path above the new root as part of the infinite root
branch, not as part of a daughter branch. In the [species tree](../species-tree.md) $T_N$,
each non-root internal vertex stores the length of the edge immediately above it. Omit pendant
lengths, set the unused root length to $0$ and allow either ordering of each pair of children.
A single surviving leaf represents the one-taxon tree.

The goal is to show that for **every** rooted binary gene-tree topology $g$ on $X$, identified
with its set of clusters, the [network weight](network-gene-tree-weight.md) equals the
[multispecies coalescent](../gene-tree-prob.md) probability of that same topology:

$$
p_N(g)=P_{T_N}(\{g\}).
$$

This includes networks without reticulations and networks in which some or all edge lengths vanish.

## Depends on

- [Gene-tree topology weights under independent inheritance](network-gene-tree-weight.md)
- [Displayed topology selected by zero-one inheritance](zero-one-displayed-topology.md)
- [Rooted binary species tree with branch lengths](../species-tree.md)
- [Species tree with nonnegative branch lengths](../nonneg-lengths.md)
- [The multispecies coalescent](../gene-tree-prob.md)

## Proof depends on

- [With zero-one inheritance the active graph is a rooted tree](../../../population-structure/admixture-graph-models/admixture-graphs/is-rooted-tree-active-graph.md), for the active graph as a rooted tree on which all lineages travel.
- [With zero-one inheritance routing is deterministic](../../../population-structure/admixture-graph-models/admixture-graphs/route-prob-of-zero-one.md), for routing weight $1$ along the active parent and $0$ otherwise, so that only histories on the active tree contribute.
- [Coalescence along one branch](../branch-step.md), for the law of the survivors and merger clusters on one branch: Tavaré's count of survivors and the first mergers of a random-joining history.
- [Lineages after the first coalescence events of a ranked history](../merge-along.md) and [Clusters formed along a ranked history](../clades-along.md), for composing the survivor lists of two consecutive merger sequences and taking the union of their cluster sets.
- [Tavaré’s formula for block-count transitions](../../ancestral-lineage-counting-and-tavar-s-formula/exp-block-counting-generator-apply.md), for $q_{mj}(t)=(e^{tG_n})_{mj}$, so that Tavaré's probabilities are entries of a transition semigroup.
- [Chapman–Kolmogorov equation for the transition semigroup](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-add.md), for $\sum_{j_1}q_{mj_1}(s)q_{j_1j}(t)=q_{mj}(s+t)$ when two branches are joined into one.
- [Transition function at time zero is the identity](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-zero.md), for a branch of length $0$, which passes its input through unchanged.
- [Random joining](../../ranked-labeled-histories-of-coalescent-trees/random-joining.md), for its product form: conditionally on the number of current lineages and on the prefix of mergers already made, the remaining pair choices are uniform on the current list, so they form a random-joining history of the surviving lineages; and a permutation of the positions maps uniform pair choices to uniform pair choices, so it preserves the law of the cluster set, though not the ordered lists.
- [Tavaré’s probabilities sum to one](../sum-tavare-prob.md), for the total mass $1$ of each branch step, so that a pendant edge with one lineage contributes the factor $1$.
- [Law of the lineages leaving a species-tree branch](../exit-law.md), for the recursive exit law on $T_N$, matched branch by branch with the network weight on the reduced tree.
- [The multispecies coalescent as a constructed process](../msc-realization-gene-tree-probability-equals-the.md), for the right-hand side as the law of the cluster set of independent coalescents on the branches of $T_N$.
- [Root branch length does not affect gene-tree probabilities](../gene-tree-prob-node-length.md), only for setting the unused root length to zero. The absorption of the path above the new root into the root population uses the conditional suffix law and Tavaré's normalization: given the exit count $j$ and a fixed prefix, only the suffix is freshly random; averaging over the prefix, the full history given $j$ alone is a random-joining history of the entering lineages, and averaging over $j$ keeps it so (plain text).
- The network weight under Depends on: given their inputs, the branch steps on different edges are independent, and an edge that receives no lineage makes no draw and contributes the factor $1$ (plain text, from the definition of the network weight).

## Expansion

- Formalize the statement.

## Sources

The equality of topology probabilities is the result to be derived here.

- [Independent inheritance](lineage-process.md), [network weights](network-gene-tree-weight.md) and [the species-tree law](../gene-tree-prob.md) define the two sides of the equality.
- [Restriction of a species tree](../restrict-tree.md) and [addition of a branch length](../add-root-length.md) specify the length convention at a suppressed vertex.
