# Finite models of the product concept from solutions in positive integers

Let $E$ be the [concept of a system of products](concept-of-a-system-of-products.md) $(N,\mathcal T,c)$, and let $z_1,\dots,z_N$ be positive integers that solve the system. Let $M=\max_iz_i$. Then there is a finite interpretation $\mathcal I$ with the domain $\Delta^{\mathcal I}=\{1,\dots,M\}$ and

$$
A_i^{\mathcal I}=\{1,\dots,z_i\}\quad(1\le i\le N),\qquad E^{\mathcal I}=\Delta^{\mathcal I}.
$$

In particular $E$ is satisfiable.

Positive values are sufficient for this construction, but a model of $E$ can also have empty extensions $A_i^{\mathcal I}$. The multiplication constraints can be satisfied as well if both factors are zero, and a number $z_i$ that is a factor in no triple of $\mathcal T$ can be zero if the equations allow it. What fails is the case of exactly one factor that is zero. So for a solution in nonnegative integers there is a finite interpretation $\mathcal I$ with $E^{\mathcal I}\ne\emptyset$ and $|A_i^{\mathcal I}|=z_i$ for all $i$ if and only if there is no $(i,j,k)\in\mathcal T$ for which exactly one of $z_i$ and $z_j$ is zero.

## Depends on

- [The ALCISCC++ concept of a system of products](concept-of-a-system-of-products.md)
- [Finite Interpretation](finite-interpretation.md)
- [Satisfiable](satisfiable.md)

## Proof depends on

- [Realizing the inverse-role product constraints for given concept extensions](realizing-the-product-constraints.md), item 1; items 2 and 3 for the last remark
- [Concept inclusions as constraint expressions in ALCSCC++](concept-inclusions-as-constraint-expressions.md), for the constraint expressions of $E$ in a finite interpretation

## Expansion

Compare the statement with the reduction before Theorem 9 in the article cited below.

## Sources

- F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints*, in ECAI 2020, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, 616–623, <https://doi.org/10.3233/FAIA200146>, §5, Example 8 and the paragraph before Theorem 9, p. 620 (not read; unverified): background, for the reduction.
- The statement in this form and its proof are derived here.
