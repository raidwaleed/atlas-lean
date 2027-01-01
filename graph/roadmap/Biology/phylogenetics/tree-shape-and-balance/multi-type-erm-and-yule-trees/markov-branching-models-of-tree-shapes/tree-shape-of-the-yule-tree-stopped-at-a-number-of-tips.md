# Shape law of the Yule tree stopped at $n$ tips

Let $n\ge1$. A [split history](../../anagenetic-and-cladogenetic-trait-change-on-yule-trees/split-history.md) for $n$ tips describes a tree that grows from one tip to $n$ tips by $n-1$ splits: at each split one of the tips present is chosen and replaced by an internal vertex with two tips. Let $h$ be a uniformly random split history for $n$ tips. Its [ranked tree shape](../../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/ranked-tree-shape.md) is the tree with its tips unlabelled, its internal vertices ranked in the order of the splits, and the left-right order of its subtrees forgotten.

**Theorem.**

1. The ranked tree shape of $h$ has the same law as the [ranked tree shape of a ranked labeled history](../../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/ranked-tree-shape-2.md) of $n$ genes that is chosen uniformly at random.
2. With its ranks also forgotten, the [unlabelled tree shape](../../../../../Combinatorics/elementary-enumeration/horton-pruning-and-branch-counts/shape.md) of $h$ has the same law as the unlabelled tree shape of a tree with tips labelled $1,\dots,n$ whose law is that of the [Yule–Harding (ERM) model](yule-harding-erm-model-is-markov-branching.md).

See [Ranked tree shapes of the Kingman tree and of the Yule tree](ranked-tree-shapes-of-the-kingman-tree-and-of-the-yule-tree.md) for the comparison with the coalescent.

## Remarks

The source's claims beyond the statement above. The Yule pure-birth tree stopped at $n$ tips, in which every tip splits at the same rate, has the shape law of the Yule–Harding (ERM) model.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705: Propositions 3.4–3.6 (Yule and Kingman shape laws). <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
