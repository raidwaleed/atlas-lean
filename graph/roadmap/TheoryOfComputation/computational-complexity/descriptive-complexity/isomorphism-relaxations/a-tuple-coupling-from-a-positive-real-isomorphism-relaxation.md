# A tuple coupling from a positive real isomorphism relaxation

Fix $k\ge3$ and put $d=k-1$. Let $G,H$ be finite nonempty simple undirected graphs on $U,V$, and let $X$ be a nonnegative real solution of $\mathrm{ISO}(d)$. Define a matrix on $U^d\times V^d$ by

$$
p(\bar a,\bar b)=\{(a_j,b_j):1\le j\le d\},\qquad Z_{\bar a,\bar b}=X_{p(\bar a,\bar b)}.
$$

The index is a set, so a repeated pair occurs only once. For each coordinate $j$, define two zero-one matrices on $U^d$. The entry $P_j(\bar a,\bar a')$ is one exactly when the tuples agree off $j$. The entry $E_j(\bar a,\bar a')$ is one exactly when they also satisfy $a_j\sim_G a'_j$. Replacing the old entry by itself is allowed by $P_j$ but not by $E_j$. Define $P'_j,E'_j$ on $V^d$ in the same way.

Then $|U|=|V|$, $Z$ is doubly stochastic, and for every $j$,

$$
P_j Z=ZP'_j,\qquad E_j Z=ZE'_j.
$$

Every positive entry pairs tuples of the same atomic graph type: for all coordinates $i,j$, $a_i=a_j$ if and only if $b_i=b_j$, and $a_i\sim_G a_j$ if and only if $b_i\sim_H b_j$.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Sherali–Adams levels for graph isomorphism](real-levels.md)
- [Fractional isomorphism and the system ISO](fractional-isomorphism.md), for double stochasticity.

## Proof depends on

- [Continuity and compatibility equations](level-equations.md), including extensions that repeat an existing pair.

## Sources

The tuple formula and support properties are derived here. For the isomorphism relaxation and game setting:

- M. Grohe and M. Otto, *Pebble Games and Linear Equations*, *Journal of Symbolic Logic* 80(3) (2015), 797–844 (not read; unverified).
