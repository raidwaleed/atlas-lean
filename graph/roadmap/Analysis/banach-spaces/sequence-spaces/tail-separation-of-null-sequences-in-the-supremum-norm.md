# Tail separation of null sequences in the supremum norm

For every bounded complex sequence $a$, its distance in the supremum norm to the [subspace of null sequences](duals-of-p-and-c/c0-submodule.md) is $\operatorname{dist}(a,c_0(\mathbb N))=\inf_{b\in c_0(\mathbb N)}\|a-b\|_\infty=\limsup_{j\to\infty}|a_j|$. Here the linear subspace consists of the bounded sequences with limit zero, and the ambient norm is $\|a\|_\infty=\sup_j|a_j|$. In particular $c_0(\mathbb N)$ is [closed](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) in $\ell^\infty(\mathbb N)$: when $a$ is not null, the right-hand side is a positive lower bound on the distance to every null sequence, even if some coordinates of $a$ are zero.

## Proof sketch

(outline; not compared with the source's proof)

Put $t_N=\sup_{j>N}|a_j|$. These bounded, decreasing tail suprema tend to $L=\limsup_j|a_j|$. For any null sequence $b$, the triangle inequality gives $t_N\le\|a-b\|_\infty+\sup_{j>N}|b_j|$. The last term [tends to zero](duals-of-p-and-c/c0-tendsto-zero.md), so $L\le\|a-b\|_\infty$. Taking the [infimum](../../../Topology/metric-spaces/distance-to-a-set.md) over $b$ gives the lower bound.

Conversely, let $b^{(N)}$ agree with $a$ through index $N$ and vanish thereafter. It is null, and $\|a-b^{(N)}\|_\infty=t_N$. Taking $N$ to infinity gives the opposite bound. Thus the distance equals $L$. Since $L=0$ exactly when $a$ is null, every non-null $a$ has a positive-radius open ball disjoint from the null subspace; this also proves closedness.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=28), AMS Graduate Studies in Mathematics 157 (2014), §0.2, printed p. 16, (0.28) and the example on closed subspaces immediately following the bounded-sequence example (not read; unverified). Teschl’s example states closedness and positive separation only. The exact distance formula is our deduction, proved above by finite truncation.
