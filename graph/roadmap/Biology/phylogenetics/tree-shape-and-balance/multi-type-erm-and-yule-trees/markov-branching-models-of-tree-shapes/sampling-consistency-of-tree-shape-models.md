# Sampling consistency of tree-shape models

For $n\ge1$ let $\mathbb T_n$ be the set of [rooted binary trees](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md) with tips labelled $1,\dots,n$. For $n\ge2$ and $\sigma\in\mathbb T_{n+1}$, let $\sigma\setminus\{n+1\}\in\mathbb T_n$ be the tree obtained from $\sigma$ by deleting the tip labelled $n+1$ and suppressing its parent.

Let $P$ be a family of real-valued functions $P_X$, one for each finite set $X$ of natural numbers, on the rooted binary trees with tips labelled by $X$, and write $P_n$ for $P_{\{1,\dots,n\}}$. Then $P$ is called *sampling consistent* when, for every $n\ge2$ and every $\tau\in\mathbb T_n$,

$$P_n(\tau)=\sum_{\substack{\sigma\in\mathbb T_{n+1}\\ \sigma\setminus\{n+1\}=\tau}}P_{n+1}(\sigma).$$

In particular, if every $P_n$ is a probability law, then $P$ is sampling consistent exactly when, for every $n\ge2$, deleting the tip labelled $n+1$ from a tree with law $P_{n+1}$ gives a tree with law $P_n$.

See [Markov branching model](markov-branching-model.md) for a class of families of laws on trees, and [Sampling-consistent Markov branching models](sampling-consistent-markov-branching-models.md) for the form of their splitting laws under sampling consistency.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705. <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
