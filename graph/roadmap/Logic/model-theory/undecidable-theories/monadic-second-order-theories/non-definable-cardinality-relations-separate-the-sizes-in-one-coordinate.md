# A non-definable cardinality relation separates all sizes in one coordinate

Let $n\ge1$, let $\mathcal F$ be the set of finite subsets of $\mathbb N$, and let $R\subseteq\mathcal F^n$ be a [cardinality relation](cardinality-relations-on-finite-sets.md) with the size set $S=\mathcal I(R)\subseteq\mathbb N^n$. Let $e_1,\dots,e_n$ be the unit vectors in $\mathbb N^n$.

1. Suppose that for every $i\in\{1,\dots,n\}$ there are natural numbers $x<y$ such that for all $z\in\mathbb N^n$

    $$
    x\,e_i+z\in S\iff y\,e_i+z\in S .
    $$

    Then $R$ is definable in $(\mathbb N,<)$ by a formula of weak monadic second-order logic.
2. So if $R$ is not definable in $(\mathbb N,<)$, then there is an $i\in\{1,\dots,n\}$ such that for all natural numbers $x\ne y$ there is a $z\in\mathbb N^n$ for which exactly one of $x\,e_i+z$ and $y\,e_i+z$ is in $S$.

For $n=1$ the condition in 1 says that $S$ is [ultimately periodic](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-ultimately-periodic-set.md).

## Depends on

- [Cardinality relations on finite sets of naturals](cardinality-relations-on-finite-sets.md)
- [Ultimately periodic sets of natural numbers](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-ultimately-periodic-set.md), for the last remark

## Proof depends on

None.

## Expansion

Compare the statement with the characterization of the definable cardinality relations in the article cited below.

## Sources

- A. Bès, "Expansions of MSO by cardinality relations", *Logical Methods in Computer Science* 9(4):18, 2013, doi:10.2168/LMCS-9(4:18)2013, in the numbering of arXiv:1310.8182v2, Theorem 2.5 (not read; unverified): background, for a characterization of the definable cardinality relations.
- The statement in this form and its proof are derived here.
