# Brault-Baron: conditional quasi-linear dichotomy for self-join-free negative queries with variable domains

A self-join-free negative conjunctive query, in which every atom is negated and every variable has a finite domain of its own, is decidable in quasi-linear time exactly when its hypergraph is beta-acyclic, assuming triangles cannot be detected in near-quadratic time; beta-acyclic signed conjunctive queries are always quasi-linear, also with one common domain.

**Theorem (Brault-Baron, 2012).** A *signed conjunctive query* is a sentence $\varphi = \exists \bar x\, (\ell_1 \wedge \dots \wedge \ell_m)$ in which each $\ell_i$ is an atom $R_i(\bar x_i)$ or a negated atom $\neg R_i(\bar x_i)$; it is *negative* if every $\ell_i$ is negated. Each variable $x$ ranges over a finite domain $D_x$ of its own, which the input gives explicitly. Assume, as in the paper, that the relation symbols $R_1, \dots, R_m$ are pairwise distinct (no self-joins), that no variable is repeated inside an atom, and that every atom has positive arity. The hypergraph $H(\varphi)$ has the variables as vertices and the sets $\bar x_i$ as edges. A hypergraph is *$\beta$-acyclic* if every hypergraph obtained from it by deleting some of its edges is $\alpha$-acyclic. The input is a finite structure $\mathfrak S$, of size $n$ the sum of the sizes of the domains $D_x$ and of the total size of its relations, and $\varphi$ is *decidable in quasi-linear time* if some RAM algorithm decides $\mathfrak S \models \varphi$ in time $O(n \log^{c} n)$ for a constant $c$.

1. If $H(\varphi)$ is $\beta$-acyclic, then the signed conjunctive query $\varphi$ is decidable in quasi-linear time. This includes the case that all variables have the same domain.
2. Assume that, for every constant $c$, triangle-freeness of a graph with $n$ vertices given by its adjacency matrix cannot be decided in time $O(n^2 \log^{c} n)$. Then a negative conjunctive query satisfying the assumptions above is decidable in quasi-linear time if and only if its hypergraph is $\beta$-acyclic.

## Expansion

The self-join-free assumption makes every atom matter: since each relation is an independent part of the input, no negated atom is redundant, so the hypergraph of the query is the right invariant. The easiness proof revisits the polynomial algorithm of Ordyniak, Paulusma and Szeider for satisfiability of $\beta$-acyclic CNF formulas: deciding a negative conjunctive query amounts to finding an assignment avoiding all tuples of the relations, and eliminating the variables along a $\beta$-elimination order (repeatedly removing a vertex whose edges form a chain under inclusion), with relations stored as sorted interval structures, takes quasi-linear time; positive atoms are handled by the same elimination, and a domain is a positive atom with one variable. For the hardness direction, a hypergraph that is not $\beta$-acyclic has a sub-hypergraph that is not $\alpha$-acyclic and hence contains a cycle pattern: variables $x_1, \dots, x_k$ with $k \ge 3$ and edges $e_1, \dots, e_k$ such that $e_i$ contains exactly $x_i$ and $x_{i+1}$ among these variables, where $x_{k+1} = x_1$. Give every other variable a domain with one element, and let the relations of all other atoms be empty. Then the relations along the pattern forbid pairs of values of neighbouring variables, and a graph whose triangle-freeness is to be tested is encoded into them: three relations consist of the pairs of vertices that are not edges, and the other $k - 3$ of the pairs of distinct vertices, which enforces equality. For a graph with $n$ vertices these relations have size $O(n^2)$, so a quasi-linear algorithm would detect triangles in time $O(n^2 \log^{c} n)$.

The hardness direction fails if all variables share one domain. The query $\exists x \exists y \exists z \exists u \exists v \exists w\, (\neg R(x, y, u) \wedge \neg S(y, z, v) \wedge \neg T(z, x, w))$ is not $\beta$-acyclic, since deleting $u$, $v$ and $w$ leaves a triangle, but over one domain with $d$ elements it is decidable in linear time. The $M$ tuples of the three relations exclude at most $M d^3$ of the $d^6$ assignments, so the answer is yes if $M < d^3$. If $M \ge d^3$, one lists the pairs that are excluded for every value of $u$, of $v$ and of $w$, and tests all $d^3$ values of $(x, y, z)$, in time $O(M)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Alpha- and beta-acyclic hypergraphs and beta-elimination orders.
- The variable-elimination algorithm for beta-acyclic CNF and its quasi-linear implementation over relations.
- The encoding of triangle detection into a negative query along a non-alpha-acyclic sub-hypergraph.

## Depends on

- [Characterizations of acyclic database schemas](../../join-processing/characterizations-of-acyclic-database-schemas.md)

## Proof depends on

- [Characterizations of acyclic database schemas](../../join-processing/characterizations-of-acyclic-database-schemas.md)

## Sources

- J. Brault-Baron, "A negative conjunctive query is easy if and only if it is beta-acyclic", Computer Science Logic 2012 (CSL 2012), LIPIcs 16, Schloss Dagstuhl, pp. 137–151, [doi:10.4230/LIPIcs.CSL.2012.137](https://doi.org/10.4230/LIPIcs.CSL.2012.137) (Definition 1 for the domains of the variables, Theorem 10 (dichotomy) and Theorem 11 (easiness)).
