# Common positive blocks for all tuple move relations

Let $d=k-1$ for $k\ge3$, and let $Z$ be the [tuple coupling](a-tuple-coupling-from-a-positive-real-isomorphism-relaxation.md) of a nonnegative real $\mathrm{ISO}(d)$ solution for finite nonempty simple undirected graphs on $U,V$. Its move relations are unrestricted coordinate replacement and replacement by a neighbor of the old entry, separately for each coordinate.

There is a single integer $m\ge1$ for which

$$
Y=(ZZ^{\mathsf T})^m Z
$$

is a doubly stochastic simultaneous good solution for all the move relations. More explicitly, there are partitions $(D_i)$ of $U^d$ and $(D'_i)$ of $V^d$ with the same index set such that:

- Each $D_i$ and its partner $D'_i$ have equal size. All tuples in these two blocks have the same atomic graph type.
- The positive entries of $Y$ are exactly the union of the rectangles $D_i\times D'_i$. Every positive entry of $Z$ remains positive in $Y$. The converse is not required.
- For each pair of corresponding move matrices $P,Q$, we have $PY=YQ$. The number of moves into a target block depends only on the source block, target block and move relation, and agrees on the two graphs.

Explicitly, for every $i,j$, $\bar a\in D_i$ and $\bar b\in D'_i$,

$$
\sum_{\bar x\in D_j}P(\bar a,\bar x)=\sum_{\bar y\in D'_j}Q(\bar b,\bar y).
$$

The counts include the unchanged tuple for unrestricted replacement and exclude it for neighbor replacement.

## Depends on

- [A tuple coupling from a positive real isomorphism relaxation](a-tuple-coupling-from-a-positive-real-isomorphism-relaxation.md)
- [Good solutions of a compatibility equation](good-solutions.md), in real arithmetic.

## Proof depends on

- [Positive entries of the powers of a nonnegative matrix](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/irreducibility-and-connectivity/exists-pow-apply-pos-iff-refl-trans-gen.md)

## Sources

The simultaneous block statement is derived here. For the context of good solutions:

- M. Grohe and M. Otto, *Pebble Games and Linear Equations*, *Journal of Symbolic Logic* 80(3) (2015), 797–844 (not read; unverified).
