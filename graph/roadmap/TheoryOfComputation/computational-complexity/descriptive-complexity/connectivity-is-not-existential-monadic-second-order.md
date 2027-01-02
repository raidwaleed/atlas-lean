# Connectivity of finite graphs is not definable in existential monadic second-order logic

A finite undirected graph is taken here as a [finite structure](finite-model-theory/first-order-logic-on-finite-structures.md) $(V, E)$ with a nonempty finite set $V$ and a symmetric and irreflexive binary relation $E$ on $V$. An *existential monadic second-order sentence* over $\{E\}$ is an expression $\exists X_1 \cdots \exists X_k \, \varphi$, where $k \ge 0$, the $X_i$ are different unary relation symbols and $\varphi$ is a first-order sentence over $\{E, X_1, \dots, X_k\}$. It is true in $(V, E)$ if there are subsets $X_1, \dots, X_k$ of $V$ such that $(V, E, X_1, \dots, X_k)$ satisfies $\varphi$.

There is no existential monadic second-order sentence over $\{E\}$ that is true in exactly those finite undirected graphs that are connected.

## Expansion

Suppose that $\exists X_1 \cdots \exists X_k \, \varphi$ is such a sentence. Hanf's theorem for degree at most $2$ gives a radius $r$, which may be taken to be at least $1$, such that $\varphi$ does not distinguish two structures $(V, E, X_1, \dots, X_k)$ of degree at most $2$ with the same number of elements of each $r$-type. Take a long cycle with subsets $X_1, \dots, X_k$ that satisfy $\varphi$. By the pigeonhole principle it has two vertices $u$ and $v$, at distance at least $2r + 2$, such that the $2r + 1$ vertices from $r$ steps before to $r$ steps after them belong to the same sets $X_i$ in the same order. Let $u'$ and $v'$ be the vertices that follow $u$ and $v$ on the cycle, and replace the edges $uu'$ and $vv'$ by $uv'$ and $vu'$. The result is a disjoint union of two cycles in which every vertex has the same $r$-type as before, so it still satisfies $\varphi$, but it is not connected. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Fagin, Stockmeyer and Vardi for the theorem that connectivity is not in monadic NP, compare the statement with it and give the place.

## Depends on

- [First-order logic on finite structures and the queries it defines](finite-model-theory/first-order-logic-on-finite-structures.md)

## Proof depends on

- [Hanf's theorem for finite structures of bounded degree](finite-model-theory/hanf-theorem-for-bounded-degree.md)

## Sources

- R. Fagin, "Monadic generalized spectra", *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 21 (1975), 89–96 (not read; unverified).
- R. Fagin, L. J. Stockmeyer and M. Y. Vardi, "On monadic NP vs. monadic co-NP", *Information and Computation* 120(1) (1995), 78–92 (not read; unverified).
