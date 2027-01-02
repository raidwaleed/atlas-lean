# The depth of uniform random trees and of Yule–Harding trees

Let $\operatorname{depth}(T)$ be the [depth](depth-and-short-quartets-of-a-binary-tree.md) of a binary tree $T$ with $n \ge 4$ labelled leaves.

1. Let $T$ be uniformly distributed on the set of all unrooted binary trees with $n$ labelled leaves. Then for every integer $d \ge 0$

    $$
    \mathbb P(\operatorname{depth}(T) \ge d) \le (2^d + 1)(2 n - 3) \, 2^{1 - 2^d} .
    $$

    So $\operatorname{depth}(T) \le \log_2 \log_2 n + 1$ with a probability of at least $1 - \frac{4 (1 + 2 \log_2 n)}{n}$.

2. Let $T$ have the Yule–Harding distribution: start with a tree that consists of a root only, choose a leaf uniformly at random and give it two children until there are $n$ leaves, label the leaves in a uniformly random order, and suppress the root. Then

    $$
    \mathbb P \Bigl( \operatorname{depth}(T) > \tfrac18 \log_2 n - 1 \Bigr) \ge 1 - n^{- 1/4} .
    $$

As $\operatorname{depth}(T) \le \log_2 n$ for all $T$, the depth of a Yule–Harding tree is of the order $\log n$ with a probability that tends to $1$. The depth of a uniform tree is much smaller.

## Depends on

- [Depth and short quartets of a binary tree](depth-and-short-quartets-of-a-binary-tree.md)
- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)

## Proof depends on

- [Depth and short quartets of a binary tree](depth-and-short-quartets-of-a-binary-tree.md)
- [Edge sides of uniform binary trees with only distant leaves](edges-of-uniform-binary-trees-with-distant-leaves-on-one-side.md), for item 1
- [The nearest leaf to the root of a growing Yule–Harding tree](the-nearest-leaf-to-the-root-of-a-yule-harding-tree.md), for item 2
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md), for item 1

## Expansion

The two counts have pages, listed above: the expected number of edge sides with only distant leaves, counted as pairs of an edge and an endpoint, for item 1, and the sum of $4^{-|x|}$ over the leaves $x$ of the growing tree for item 2. No further steps need pages. It remains to compare item 1 with Theorem 10 of the source.

## Sources

- P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow, "A few logs suffice to build (almost) all trees (I)", *Random Struct. Algorithms* 14 (1999), 153–184, <https://doi.org/10.1002/(sici)1098-2418(199903)14:2%3C153::aid-rsa3%3E3.0.co;2-r>, Theorem 10 (not read; unverified), for the depth of uniform random trees.

Both statements and their proofs are derived here.
