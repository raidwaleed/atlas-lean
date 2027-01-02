# Column heights of a finite staircase

Let $n\ge2$ and let $D\subseteq\mathbb N^n$ be a finite exponent staircase. Write an exponent as $(j,\gamma)$, where $j$ is its first coordinate. For each tail $\gamma\in\mathbb N^{n-1}$ put

$$h_D(\gamma)=\#\{j\in\mathbb N:(j,\gamma)\in D\}.$$

The column consists of the first $h_D(\gamma)$ nonnegative integers: $(j,\gamma)\in D$ exactly when $0\le j<h_D(\gamma)$. The tails of the nonempty columns form a staircase. Decreasing a positive tail coordinate by one cannot decrease the column height.

## Depends on

- [Finite exponent staircases](finite-exponent-staircases.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

- [Finite exponent staircases](finite-exponent-staircases.md): the predecessor condition, applied to the first coordinate for the initial intervals and to a tail coordinate for the comparison of heights.
- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md), on the first coordinate.

## Sources

- Mathias Lederer, [*The vanishing ideal of a finite set of closed points in affine space*](https://arxiv.org/pdf/math/0604133v2), J. Pure Appl. Algebra 212 (2008), 1116–1133; arXiv:math/0604133v2, §3, Lemmas 1–3 and their proofs, p. 7.
