# Ends and coends in an enriched category

Let $V$ be symmetric monoidal closed with locally small underlying category $V_0$, unit $I$ and internal hom $[U,W]$. Assume that $V_0$ has all small limits. Let $A$ and $C$ be $V$-categories and $T:A^{\mathrm{op}}\otimes A\to C$ a $V$-functor.

A *coend* of $T$ is an object $K$ of $C$ with maps $\kappa_a:I\to C(T(a,a),K)$, one for each object $a$ of $A$, such that for every object $c$ of $C$ the maps

$$
C(K,c)\longrightarrow C(T(a,a),c),
$$

given by composition with $\kappa_a$, are an [end](enriched-end.md) of the $V$-functor $A^{\mathrm{op}}\otimes A\to V$, $(x,y)\mapsto C(T(y,x),c)$. Write $K=\int^{a\in A}T(a,a)$. So

$$
C\Bigl(\int^{a\in A}T(a,a),c\Bigr)\cong\int_{a\in A}C(T(a,a),c).
$$

An *end* of $T$ is an object $K$ of $C$ with maps $\lambda_a:I\to C(K,T(a,a))$ such that for every $c$ the maps $C(c,K)\to C(c,T(a,a))$, given by composition with $\lambda_a$, are an end of $(x,y)\mapsto C(c,T(x,y))$. It is the same as a coend in $C^{\mathrm{op}}$, over $A^{\mathrm{op}}$.

1. Let $\kappa_a:I\to C(T(a,a),K)$ be any family. The maps $C(K,c)\to C(T(a,a),c)$ satisfy the equations of extraordinary $V$-naturality for all $c$ if and only if $\kappa$ is a *cowedge*: for all $x,y\in A$ the two maps from $A(x,y)$ to $C(T(y,x),K)$, by $T(y,-)$ and $\kappa_y$ and by $T(-,x)$ and $\kappa_x$, agree.
2. If $K$ with $\kappa$ and $K'$ with $\kappa'$ are coends of $T$, there is exactly one map $k:I\to C(K,K')$ that composes with $\kappa_a$ to $\kappa'_a$ for every $a$, and it is an isomorphism.
3. For $C=V$ the ends defined here are those of the page on the [end of an enriched functor into the base](enriched-end.md).
4. Let $C=V$, let the objects of $A$ form a small set, and let $V_0$ have all small colimits. Then the coend exists. It is the coequalizer in $V_0$

    $$
    \coprod_{x,y\in A}A(x,y)\otimes T(y,x)\rightrightarrows\coprod_{a\in A}T(a,a)\longrightarrow\int^{a\in A}T(a,a)
    $$

    of the two maps given by the actions $A(x,y)\otimes T(y,x)\to T(y,y)$ and $A(x,y)\otimes T(y,x)\to T(x,x)$ of $A$ on $T$.

## Depends on

- [Enriched functor](enriched-functor.md)
- [End of an enriched functor into the base](enriched-end.md)
- [The enriched hom bifunctor](enriched-hom-bifunctor.md)
- [Tensor product hom-objects](../enriched-tensor-product/e-hom-tensor-eq.md)

## Proof depends on

- [Small enriched ends as equalizers](small-enriched-ends.md), for 4

## Related results

- [Weighted Coend](../weighted-coends-and-ends/weighted-coend/weighted-coend.md): the coequalizer in 4 for $T(x,y)=W(x)\otimes F(y)$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf), Reprints in Theory and Applications of Categories 10 (2005), Section 3.10 (not read; unverified): background, for ends and coends in a general $V$-category.
- The statement in this form and its proof are derived here.
