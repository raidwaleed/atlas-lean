# Ranked tree shapes of the Kingman tree and of the Yule tree

Let $n\ge1$.

- *Kingman tree.* Let $g$ be a [ranked labeled history](../../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/ranked-history.md) of $n$ genes with the [random-joining law](../../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/random-joining.md): at each step the pair of lineages that merges is uniform among the pairs present and independent of the earlier steps.
- *Yule tree.* Let $h$ be a uniformly random [split history](../../anagenetic-and-cladogenetic-trait-change-on-yule-trees/split-history.md) for $n$ tips: a tree grows from one tip to $n$ tips, and at each split one of the tips present is chosen and replaced by an internal vertex with two tips.

**Theorem.** The [ranked tree shape of $g$](../../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/ranked-tree-shape-2.md) and the ranked tree shape of $h$ have the same law: for every [ranked tree shape](../../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/ranked-tree-shape.md) $t$ with $n$ leaves, all sampled at the same time, the probability that $g$ has the ranked tree shape $t$ equals the probability that $h$ has it.

See [Each ranked labeled history has probability $2^{n-1} / (n!(n-1)!)$](../../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/random-joining-singleton.md) for the law of $g$, and [Shape law of the Yule tree stopped at $n$ tips](tree-shape-of-the-yule-tree-stopped-at-a-number-of-tips.md) for the law of the shape of $h$.

## Remarks

The source's claims beyond the statement above. The Kingman coalescent tree is uniform on ranked labelled trees, so its unlabelled shape has the same law as that of a Yule tree.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705: Propositions 3.4–3.6 (Yule and Kingman shape laws). <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
