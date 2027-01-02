# Pointwise enriched left Kan extensions

Let $V$ be a complete and cocomplete symmetric monoidal closed category.
Let $A$ and $B$ be small $V$-categories, $C$ a $V$-category, and
$K:A\to B$ and $F:A\to C$ enriched functors. Write $[B,C]$ and $[A,C]$
for the enriched functor categories and $K^*G=G\circ K$ for reindexing
along $K$. For $b\in B$, the weight $B(K-,b):A^{\mathrm{op}}\to V$ is a
restriction of a representable.

If the weighted colimits $B(K-,b)\star F$ exist for all $b\in B$, they
form a $V$-functor $L:B\to C$, the pointwise left Kan extension of $F$.
Its unit $F\to K^*L$ induces the isomorphism in $V$

$$
[B,C](L,G)\cong[A,C](F,K^*G).
$$

The comparison is $V$-natural in $G:B\to C$ and in $F$ wherever the
extensions are chosen. With such choices for every $F$, the construction
gives $\operatorname{Lan}_K\dashv K^*$ as an enriched adjunction.

## Depends on

- [Enriched functor categories and precomposition](enriched-functor-mapping.md)
- [Contravariant enriched representables](../enriched-natural-transformations-and-yoneda/representable/contravariant-representable.md)
- [Enriched weighted colimits as coends](enriched-weighted-colimits.md)

## Proof depends on

- [Covariant representables as an enriched functor of the opposite category](covariant-representables-as-an-enriched-functor-of-the-opposite-category.md)
- [Strong enriched Yoneda by evaluation in the end](strong-enriched-yoneda-by-evaluation-in-the-end.md)

## Expansion

- The enriched action of $B$ on the family of restricted weights $B(K-,b)$ and on the resulting [weighted colimits](enriched-weighted-colimits.md), both covariant in $b$. It rests on the [functor of covariant representables](covariant-representables-as-an-enriched-functor-of-the-opposite-category.md) for $B^{\mathrm{op}}$.
- Fubini's theorem for small enriched ends in $V$. It rests on ends with parameters, as in [enriched functor categories](enriched-functor-mapping.md).
- The universal unit of pointwise extension along $K$. It rests on the [strong enriched Yoneda isomorphism](strong-enriched-yoneda-by-evaluation-in-the-end.md) for $B$.
- Compatibility of the adjunction with successive reindexing.

## Related results

- [Pointwise enriched right Kan extensions](pointwise-enriched-right-kan-extensions.md)

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf), Cambridge University Press, 1982; published TAC reprint (2005), Section 2.4, equation (2.31), Section 3.1, equations (3.1), (3.5) and (3.10), and Sections 4.1–4.4, including Theorem 4.50.
