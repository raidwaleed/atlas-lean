# Pruning is monotone for arbitrary nonnegative transition weights

Fix a finite rooted tree with exactly three leaves $a,b,c$ and one observed
base in $B=\{A,C,G,T\}$ at each leaf. Direct each edge $e=(w,d)$ from a
parent to a child. Assign nonnegative real weights $W_e(i,j)$ to the pairs
$i,j\in B$. Zero entries are allowed and the rows need not sum to one.

At a leaf $w$, set $f_w^W(i)$ to $1$ if the observed base is $i$ and $0$
otherwise. For an internal vertex $w$, let $C(w)$ be its set of children and put

$$
f_w^W(i)=\prod_{d\in C(w)}
\left(\sum_{j\in B} W_{(w,d)}(i,j) f_d^W(j)\right).
$$

Let $\rho$ denote the root. With uniform root weights, the pruning value is

$$
F(W)=\frac14\sum_{i\in B} f_\rho^W(i)
=\frac14\sum_{\sigma}\prod_{e=(w,d)} W_e(\sigma(w),\sigma(d)),
$$

where $\sigma$ ranges over all assignments of bases to the internal vertices,
including the root, extended by the observed bases at the leaves.

If $W_e(i,j)\le W'_e(i,j)$ for every edge and every pair of bases, then
$f_w^W(i)\le f_w^{W'}(i)$ at every vertex and base, and $F(W)\le F(W')$.

## Depends on

- [Felsenstein's pruning recursion](prune.md): the two-child case of the recursion.
- [Site likelihood of a phylogenetic tree](likelihood.md): the root weighting convention.

## Proof depends on

- [Termwise comparison of finite sums](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)

## Sources

The assignment formula for arbitrary branching and the monotonicity
statement are derived here.

- J. Felsenstein, *Evolutionary trees from DNA sequences: a maximum likelihood approach*, Journal of Molecular Evolution 17 (1981), 368–376 (pruning convention) (not read; unverified).

## Related topics

- [The site likelihood by pruning](likelihood-eq-sum-prune.md): the binary-tree identity.
