# Norm bound for the Landweber reconstruction operator

Let $X$ and $Y$ be real Hilbert spaces and let $A\colon X\to Y$ be a bounded linear operator with $\|A\|\le 1$. Write $A^*\colon Y\to X$ for its adjoint and $I_X$ for the identity on $X$. For each integer $k\ge 0$, the Landweber reconstruction operator

$$R_k=\sum_{j=0}^{k-1}(I_X-A^*A)^j A^*\colon Y\to X$$

satisfies $\|R_k\|\le\sqrt{k}$ in operator norm. The empty sum gives $R_0=0$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Bangti Jin, *Computational Inverse Problems*, Chinese University of Hong Kong, autumn 2024, Lecture 6 (4 October 2024), slide 23.
