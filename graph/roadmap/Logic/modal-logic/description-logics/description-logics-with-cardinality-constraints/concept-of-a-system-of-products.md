# The ALCISCC++ concept of a system of products

Let $N\ge1$, let $\mathcal T\subseteq\{1,\dots,N\}^3$ be a finite set of triples, and let $c_0,c_1,\dots,c_N$ be integers. The *system of products* $(N,\mathcal T,c)$ asks for integers $z_1,\dots,z_N$ with

$$
z_k=z_iz_j\quad\text{for all }(i,j,k)\in\mathcal T,\qquad c_0+c_1z_1+\dots+c_Nz_N=0 .
$$

Its concept $E=E_{N,\mathcal T,c}$ of [$\mathcal{ALCISCC}^{++}$](alcscc-with-global-and-local-cardinality.md) uses the concept names $A_1,\dots,A_N$ and, for each triple $t\in\mathcal T$, three further concept names $A_t,B_t,C_t$ and two role names $r_t,s_t$, all of them different. Write $\top=A_1\sqcup\neg A_1$, write $\exists u.\top$ for $\mathrm{sat}(0<|u|)$ with a role term $u$, and turn an inclusion $X\sqsubseteq Y$ into $\mathrm{sat}(X\subseteq Y)$ and an equivalence $X\equiv Y$ into $\mathrm{sat}(X=Y)$, with the concepts $X$ and $Y$ as set variables. Then $E$ is the conjunction of the following constraint expressions.

1. For each $t=(i,j,k)\in\mathcal T$: the expressions for $A_t\equiv A_i$, $B_t\equiv A_j$ and $C_t\equiv A_k$, and the expressions for the seven [inverse-role multiplication constraints](alciscc-cardinality-product-constraints.md) for $A_t,B_t,C_t$ with the auxiliary roles $r_t,s_t$:

    $$
    A_t\equiv\exists r_t.\top,\quad B_t\equiv\exists r_t^-.\top,\quad A_t\sqsubseteq\mathrm{sat}(B_t=r_t),\quad B_t\sqsubseteq\mathrm{sat}(A_t=r_t^-),
    $$

    $$
    \top\sqsubseteq\mathrm{sat}(|r_t|=|s_t|),\quad C_t\equiv\exists s_t^-.\top,\quad \top\sqsubseteq\mathrm{sat}(|s_t^-|<2).
    $$

2. With $c^+=\max(c,0)$ and $c^-=\max(-c,0)$ for an integer $c$, the expression

    $$
    \mathrm{sat}\Bigl(c_0^++\sum_{i=1}^Nc_i^+|A_i|=c_0^-+\sum_{i=1}^Nc_i^-|A_i|\Bigr).
    $$

Every $\mathrm{sat}$ in $E$, also every nested one, takes a single set or cardinality constraint, and $E$ uses inverse roles. The concept $E$ can be computed from $(N,\mathcal T,c)$.

## Depends on

- [The description logic ALCSCC++ with global and local cardinality constraints](alcscc-with-global-and-local-cardinality.md)
- [Inverse-role constraints for multiplying concept cardinalities](alciscc-cardinality-product-constraints.md)
- [Extended Concept](extended-concept.md)
- [Constraint](constraint.md)
- [Integer Term](integer-term.md)

## Proof depends on

None.

## Expansion

Compare the concept with the reduction before Theorem 9 in the article cited below.

## Sources

- F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints*, in ECAI 2020, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, 616–623, <https://doi.org/10.3233/FAIA200146>, §5, Example 8 and the paragraph before Theorem 9, p. 620 (not read; unverified): background, for the reduction.
- The concept in this form and its proof are derived here.
