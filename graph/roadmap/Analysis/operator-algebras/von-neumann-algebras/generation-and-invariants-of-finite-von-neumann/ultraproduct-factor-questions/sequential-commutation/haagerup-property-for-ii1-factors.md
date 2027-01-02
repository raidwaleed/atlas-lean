# Haagerup property for II$_1$ factors

A II$_1$ factor $N$ has the **Haagerup property** (Haagerup approximation property) if it admits a [standard form](standard-form-of-a-von-neumann-algebra.md) $(N,H,J,P)$ and a net $(T_\alpha)$ of compact complex-linear operators on $H$ such that

- $\|T_\alpha\|\le 1$ and $T_\alpha$ is completely positive in the matrix order of this standard form for every $\alpha$;
- for every $\xi\in H$, $\|T_\alpha\xi-\xi\|\to 0$.

Here compactness means that the image of the unit ball has compact closure in norm. To specify the matrix order, for each integer $n\ge 1$ let $P^{(n)}$ consist of the $n\times n$ arrays $[\xi_{ij}]$ of vectors in $H$ for which

$$
\sum_{i,j=1}^n x_i J x_j J\xi_{ij}\in P
\qquad\text{for all }x_1,\ldots,x_n\in N.
$$

Complete positivity of $T_\alpha$ means that $[\xi_{ij}]\mapsto[T_\alpha\xi_{ij}]$ preserves $P^{(n)}$ for every $n\ge 1$. In this formulation the operators act on $H$, not on $N$, and the net need not be a sequence.

## Depends on

- [Conventions for tracial ultraproduct questions](../tracial-ultraproduct-conventions.md)
- [Standard form of a von Neumann algebra](standard-form-of-a-von-neumann-algebra.md)

## Proof depends on

None.

## Sources

- R. Okayasu and R. Tomatsu, [Haagerup approximation property for arbitrary von Neumann algebras](https://arxiv.org/abs/1312.1033v7), arXiv:1312.1033v7 (2015), Definitions 2.4, 2.6 and 2.7, pp. 5–6, applied to a II$_1$ factor. The v7 listing (read 2026-12-21) reports acceptance by *Publications of the Research Institute for Mathematical Sciences*.
