# Tensors and cotensors in an enriched category

Let $V$ be symmetric monoidal closed with locally small underlying category $V_0$, unit $I$ and internal hom $[U,W]$. Let $C$ be a $V$-category, $v$ an object of $V$ and $y$ an object of $C$.

A *tensor* of $v$ and $y$ is an object $v\odot y$ of $C$ with an isomorphism

$$
C(v\odot y,c)\cong[v,C(y,c)],
$$

$V$-natural in $c\in C$. A *cotensor* of $v$ and $y$ is an object $[v,y]_C$ of $C$ with an isomorphism $C(c,[v,y]_C)\cong[v,C(c,y)]$, $V$-natural in $c\in C$. It is the same as a tensor of $v$ and $y$ in $C^{\mathrm{op}}$.

1. The isomorphism of a tensor is given by one map $\eta:v\to C(y,v\odot y)$ in $V_0$: for every $c$ it is adjoint to

    $$
    v\otimes C(v\odot y,c)\xrightarrow{\ \eta\otimes1\ }C(y,v\odot y)\otimes C(v\odot y,c)\longrightarrow C(y,c),
    $$

    where the last arrow is the composition of $C$.
2. If $C$ has a tensor for all $v\in V$ and $y\in C$, then chosen tensors are the objects of exactly one $V$-functor $\odot:V\otimes C\to C$ for which the isomorphisms are $V$-natural in $v$, $y$ and $c$. Likewise chosen cotensors form a $V$-functor $V^{\mathrm{op}}\otimes C\to C$.
3. In $C=V$ the tensor product $v\otimes y$ is a tensor of $v$ and $y$, and $[v,y]$ is a cotensor of them.

## Depends on

- [Enriched functor](enriched-functor.md)
- [The enriched hom bifunctor](enriched-hom-bifunctor.md)
- [Self-enrichment by internal homs](../transport-and-change-of-base/self-enrichment-by-internal-homs/statement.md)
- [Monoidal closed category](../../monoidal-categories/closed-monoidal-categories/monoidal-closed-category.md)

## Proof depends on

- [Representing objects of an enriched bifunctor form an enriched functor](representing-objects-of-an-enriched-bifunctor.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf), Reprints in Theory and Applications of Categories 10 (2005), Section 3.7 (not read; unverified): background, for tensors and cotensors.
- The statement in this form and its proof are derived here.
