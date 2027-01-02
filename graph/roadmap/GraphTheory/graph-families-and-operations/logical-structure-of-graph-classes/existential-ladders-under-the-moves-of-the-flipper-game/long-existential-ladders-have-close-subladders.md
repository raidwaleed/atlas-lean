# Long existential ladders have close subladders

Let $m,k\ge0$. A graph with $m$ colours is a simple undirected graph $G$, possibly infinite, with $m$ sets of vertices, given by unary predicates. A *$k$-ladder of length $n$* in $G$ consists of a formula $\varphi(x,y)=\exists z_1\dots z_{k'}\,\alpha(x,y,z_1,\dots,z_{k'})$ with $k'\le k$ and with a quantifier-free $\alpha$ in the language of graphs with these $m$ predicates, and of vertices $a_1,\dots,a_n,b_1,\dots,b_n$, not necessarily distinct, such that for all $i,j\in\{1,\dots,n\}$

$$
G\models\varphi(a_i,b_j)\quad\Longleftrightarrow\quad i<j .
$$

For every $k$ there is a number $\rho(k)$, which does not depend on $m$, such that for all $m$ and $n$ there is a number $N$ with the following property. If a graph $G$ with $m$ colours has a $k$-ladder of length $N$ with the formula $\varphi$ and the vertices $a_i,b_j$, then there are a set $I\subseteq\{1,\dots,N\}$ with $n$ elements and a vertex $v$ of $G$ such that $a_i$ and $b_i$ have distance at most $2\rho(k)$ from $v$ for all $i\in I$.

One can take $\rho(k)=2(s_{k+2}+K)+1$ with $K=k+2$, $s_0=K$ and $s_{t+1}=2s_t+3K+2$.

## Depends on

- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md), for order patterns and unary expansions

## Proof depends on

- [Finite Ramsey theorem for pairs](../../../../Combinatorics/ramsey-theory/structural-ramsey/ramsey-two-uniform.md)

## Expansion

Compare the statement with Theorem 4.6 and Lemma 4.7 of the full version cited below.

## Sources

- J. Gajarský, N. Mählmann, R. McCarty, P. Ohlmann, M. Pilipczuk, W. Przybyszewski, S. Siebertz, M. Sokołowski and S. Toruńczyk, *Flipper games for monadically stable graph classes*, ICALP 2023, LIPIcs 261, 128:1–128:16, <https://doi.org/10.4230/LIPIcs.ICALP.2023.128>; in the full version arXiv:2301.13735v2, §4.2, Theorem 4.6 and Lemma 4.7, pp. 20–22 (not read; unverified): background, for the use of locality for ladders.
- The statement in this form and its proof are derived here.
