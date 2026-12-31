# A finite model of the product concept gives a solution in nonnegative integers

Let $E$ be the [concept of a system of products](concept-of-a-system-of-products.md) $(N,\mathcal T,c)$. If $E^{\mathcal I}\ne\emptyset$ for a finite interpretation $\mathcal I$, then the numbers

$$
z_i=|A_i^{\mathcal I}|\qquad(1\le i\le N)
$$

are nonnegative integers that solve the system: $z_k=z_iz_j$ for all $(i,j,k)\in\mathcal T$ and $c_0+c_1z_1+\dots+c_Nz_N=0$.

## Depends on

- [The ALCISCC++ concept of a system of products](concept-of-a-system-of-products.md)
- [Finite Interpretation](finite-interpretation.md)

## Proof depends on

- [Concept inclusions as constraint expressions in ALCSCC++](concept-inclusions-as-constraint-expressions.md), for the constraint expressions of $E$ in a finite interpretation
- [Inverse-role multiplication constraints force the product cardinality](alciscc-product-constraints-cardinality.md)

## Expansion

Compare the statement with the reduction before Theorem 9 in the article cited below.

## Sources

- F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints*, in ECAI 2020, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, 616–623, <https://doi.org/10.3233/FAIA200146>, §5, Example 8 and the paragraph before Theorem 9, p. 620 (not read; unverified): background, for the reduction.
- The statement in this form and its proof are derived here.
