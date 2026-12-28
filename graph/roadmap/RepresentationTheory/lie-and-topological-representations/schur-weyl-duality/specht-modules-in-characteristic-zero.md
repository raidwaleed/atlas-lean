# Specht modules over a field of characteristic zero

Let $k$ be a field of characteristic zero and $n$ a positive integer. The group algebra $k[S_n]$ is semisimple. For a [partition](../../finite-group-representations/representations-of-symmetric-groups/young-diagrams-and-tableaux.md) $\lambda$ of $n$, the product $c_\lambda = a_\lambda b_\lambda$ of its [Young projectors](../../finite-group-representations/representations-of-symmetric-groups/young-projectors.md) has rational coefficients and so lies in $k[S_n]$; let $P_\lambda = k[S_n]\, c_\lambda$ be its Specht module over $k$. Then:

1. each $P_\lambda$ is a simple $k[S_n]$-module and its only endomorphisms are the scalars, $\operatorname{End}_{k[S_n]}(P_\lambda) = k$;
2. $P_\lambda$ and $P_\mu$ are not isomorphic for $\lambda \ne \mu$;
3. every simple $k[S_n]$-module is isomorphic to $P_\lambda$ for a unique partition $\lambda$ of $n$, and $\dim_k P_\lambda$ is the dimension of the complex [Specht module](../../finite-group-representations/representations-of-symmetric-groups/specht-module.md) of $\lambda$.

## Depends on

- [Partitions, Young diagrams and Young tableaux](../../finite-group-representations/representations-of-symmetric-groups/young-diagrams-and-tableaux.md)
- [Young projectors](../../finite-group-representations/representations-of-symmetric-groups/young-projectors.md)
- [Simple module over a ring](../../../Algebra/modules/simple-module.md)

## Proof depends on

- [Maschke averaging preserves a retraction](../../finite-group-representations/maschke-averaging.md): $k[S_n]$ is semisimple, as $n!$ is invertible in $k$.
- [Specht modules are the irreducible representations of the symmetric group](../../finite-group-representations/representations-of-symmetric-groups/classification-of-irreducible-representations.md)
- [Sandwiching by the Young projectors](../../finite-group-representations/representations-of-symmetric-groups/young-projector-sandwich.md)
- [The product of the Young projectors is proportional to an idempotent](../../finite-group-representations/representations-of-symmetric-groups/young-symmetrizer-quasi-idempotent.md)
- [Young projectors of lexicographically ordered partitions](../../finite-group-representations/representations-of-symmetric-groups/young-projectors-lexicographic-vanishing.md)
- [Sum of squares formula for a finite group](../../finite-group-representations/schur-s-lemma-and-multiplicities/sum-of-squares-formula.md), for the complex Specht modules

## Expansion

A good expansion starts by checking the complex case against the source at the locators below. It then has pages for

- the identities of the Young projectors over $\mathbb Q$, and so over $k$: $a_\lambda x b_\lambda\in k\,c_\lambda$, and $a_\lambda x b_\mu=0$ for $\lambda>\mu$ in the lexicographic order;
- the dimension of $P_\lambda$ as the rank of a matrix with rational entries;
- the exhaustion of the simple modules by $\sum_\lambda(\dim_k P_\lambda)^2=n!$.

## Sources

- P. Etingof et al., *Introduction to Representation Theory*, Student Mathematical Library 59, authors’ book copy, §4.1, Theorem 4.1.1(i), p. 61, and §5.12, Theorem 5.12.2 and Corollary 5.12.4, pp. 113–114, for the complex Specht modules (not read; unverified). The form over any field of characteristic zero is derived here from the complex case.
