# Standard form of a von Neumann algebra

Let $M$ be a von Neumann algebra acting on a complex Hilbert space $H$. Write $M'$ for its commutant in the bounded operators on $H$ and $Z(M)=M\cap M'$ for its center.

A **standard form** $(M,H,J,P)$ consists of this realization of $M$, a conjugate-linear isometry $J:H\to H$ with $J^2=1_H$, and a closed convex cone $P\subseteq H$ that is self-dual in the sense that

$$
P=\{\xi\in H:\langle\xi,\eta\rangle\in[0,\infty)\text{ for all }\eta\in P\}.
$$

They must satisfy all four conditions:

- $JMJ=M'$;
- $J\xi=\xi$ for every $\xi\in P$;
- $xJxJ$ maps $P$ into $P$ for every $x\in M$;
- $JcJ=c^*$ for every $c\in Z(M)$.

## Depends on

- [Hilbert space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Concrete von Neumann algebras and commutants](../../../concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md)

## Proof depends on

None.

## Sources

- R. Okayasu and R. Tomatsu, [Haagerup approximation property for arbitrary von Neumann algebras](https://arxiv.org/abs/1312.1033v7), arXiv:1312.1033v7 (2015), Definition 2.1, pp. 3–4. The v7 listing (read 2026-12-21) reports acceptance by *Publications of the Research Institute for Mathematical Sciences*.
