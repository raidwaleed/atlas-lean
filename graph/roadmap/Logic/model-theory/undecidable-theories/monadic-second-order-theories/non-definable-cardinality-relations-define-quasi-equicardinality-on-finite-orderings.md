# Non-definable cardinality relations define quasi-equicardinality on finite orderings

Let $n \ge 1$ and let $R \subseteq \mathcal F^n$ be a [cardinality relation](cardinality-relations-on-finite-sets.md) that is not definable in $(\mathbb N, <)$. For $q \ge 1$ let $\mathcal M_q = ([0, q), <, R)$, with $<$ and $R$ restricted to $[0, q)$, and let $I_q(\varphi)$ be the set of pairs $(|X|, |Y|)$ of cardinalities of subsets $X, Y \subseteq [0, q)$ satisfying $\varphi(X, Y)$ in $\mathcal M_q$. Then some monadic second-order formula $\varphi(X, Y)$ over $\{<, R\}$ defines a quasi-equicardinality relation: in every $\mathcal M_q$ whether $\varphi(X, Y)$ holds depends only on $|X|$ and $|Y|$, every pair in $I_q(\varphi)$ has equal entries, and for every $k \ge 1$ there is $Q$ such that for all $q \ge Q$ the set $I_q(\varphi)$ contains $(m, m)$ for every $m < k$.

## Depends on

- [Cardinality relations on finite sets of naturals](cardinality-relations-on-finite-sets.md)

## Proof depends on

- [A non-definable cardinality relation separates all sizes in one coordinate](non-definable-cardinality-relations-separate-the-sizes-in-one-coordinate.md)

## Expansion

With the page above, which is still planned, the statement has a direct proof for all $n\ge1$. It uses a formula without the order symbol and needs neither sections of $R$ nor an induction on $n$. It remains to compare this proof with the one of Proposition 4.6 in the article cited below, which uses sections, cardinality-definability and strongly ultimately periodic subsets of $\mathbb N^n$ (Sections 1 and 2, Definition 2.2 and Theorem 2.5 there).

## Sources

- A. Bès, "Expansions of MSO by cardinality relations", *Logical Methods in Computer Science* 9(4):18, 2013, doi:10.2168/LMCS-9(4:18)2013; read as arXiv:1310.8182v2, <https://arxiv.org/abs/1310.8182v2>: Sections 1 and 2, Definitions 2.2 and 4.5, Theorem 2.5 and Proposition 4.6 with its proof.
