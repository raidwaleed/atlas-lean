# Existential ladders restricted to a ball of bounded radius

Use graphs with $m$ colours and $k$-ladders as on the page [Long existential ladders have close subladders](long-existential-ladders-have-close-subladders.md). For every $k$ there is a number $r(k)\ge1$, which does not depend on $m$, such that for all $m$ and all $n\ge1$ there is a number $N$ with the following property.

If a graph $G$ with $m$ colours has a $k$-ladder of length $N$, then $G$ has a vertex $v$ and a set $U$ of vertices at distance at most $r(k)$ from $v$ such that the subgraph of $G$ induced on the ball of radius $r(k)$ around $v$, with the $m$ colours and the additional colour $U$, has a $k$-ladder of length $n$ whose vertices lie in $U$.

One can take $r(k)=2\rho(k)+k(k+4)+k+2$ with the number $\rho(k)$ of that page. The number of quantifiers does not grow, and the vocabulary grows by one unary predicate.

## Depends on

- [Long existential ladders have close subladders](long-existential-ladders-have-close-subladders.md), for the definition of a $k$-ladder and the number $\rho(k)$

## Proof depends on

- [Long existential ladders have close subladders](long-existential-ladders-have-close-subladders.md)
- [Finite Ramsey theorem for pairs](../../../../Combinatorics/ramsey-theory/structural-ramsey/ramsey-two-uniform.md)

## Expansion

Compare the statement with the restriction to a ball in Lemma 4.9 of the full version cited below.

## Sources

- J. Gajarský, N. Mählmann, R. McCarty, P. Ohlmann, M. Pilipczuk, W. Przybyszewski, S. Siebertz, M. Sokołowski and S. Toruńczyk, *Flipper games for monadically stable graph classes*, ICALP 2023, LIPIcs 261, 128:1–128:16, <https://doi.org/10.4230/LIPIcs.ICALP.2023.128>; in the full version arXiv:2301.13735v2, §4.2, Lemmas 4.8 and 4.9, pp. 20–22 (not read; unverified): background, for ladders after a move of Localizer.
- The statement in this form and its proof are derived here.
