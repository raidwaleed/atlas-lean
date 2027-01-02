# The nearest leaf to the root of a growing Yule–Harding tree

Start with a rooted tree that consists of its root only. In every step choose one of the leaves of the present tree and give it two children. Given all earlier choices, the leaf is uniformly distributed on the set of these leaves. Let $R_n$ be the tree when it has $n$ leaves. (Equivalently, list the $m$ leaves of $R_m$ in an order that $R_m$ determines, and choose the leaf whose number is $U_m$, where $U_1,U_2,\ldots$ are independent and $U_m$ is uniformly distributed on $\{1,\ldots,m\}$.) For a leaf $x$ let $|x|$ be its distance from the root, and put

$$
W_n=\sum_{x\text{ a leaf of }R_n}4^{-|x|} .
$$

Then for every $n\ge1$

$$
\mathbb E\,W_n=\prod_{m=1}^{n-1}\Bigl(1-\frac1{2m}\Bigr)\le\frac1{\sqrt n} .
$$

So for every real number $a$ the probability that some leaf of $R_n$ has a distance of at most $a$ from the root is at most $4^a/\sqrt n$.

## Depends on

None.

## Proof depends on

- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Related results

- [Division and mutational burden distributions of the discrete-time Yule process](../../../cancer-genomics/driver-mutations-in-a-two-type-branching-process/single-cell-mutational-burden-in-cell-lineage-trees/division-and-mutational-burden-distributions-of-the-discrete-yule-process.md), for the expected number of leaves at each distance from the root

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
