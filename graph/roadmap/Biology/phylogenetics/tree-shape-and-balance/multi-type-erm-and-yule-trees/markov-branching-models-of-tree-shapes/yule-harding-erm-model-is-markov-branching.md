# The Yule–Harding (ERM) model is Markov branching

Let $X$ be a nonempty finite set of $n$ natural numbers. A [ranked labeled history](../../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/ranked-history.md) of $n$ genes, whose lineages at the start are the elements of $X$ in increasing order, gives a [rooted binary tree](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md) with tips labelled by $X$: start with $n$ trees of one tip each, and at each event join the trees of the two merging lineages at a new root. The Yule–Harding (ERM) model gives a tree $\tau$ with tips labelled by $X$ the probability $P^{\rm erm}_X(\tau)$ that a uniformly random ranked labeled history of $n$ genes gives the tree $\tau$.

**Theorem.** The family $P^{\rm erm}$ is a [Markov branching model](markov-branching-model.md) with the splitting laws

$$q_n^{\rm erm}(i)=\frac1{n-1},\qquad n\ge2,\quad 1\le i\le n-1.$$

See [Random joining](../../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/random-joining.md) for the uniform law on ranked labeled histories, built from one merger after the other, [The uniform (PDA) model is Markov branching](uniform-pda-model-is-markov-branching.md) for another model, and [Shape law of the Yule tree stopped at $n$ tips](tree-shape-of-the-yule-tree-stopped-at-a-number-of-tips.md) for the Yule tree.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705: Theorem 4.4 (PDA and ERM as Markov branching models). <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
