# The two-dimensional lexicographic optimum changes with probability at most $2/m$

Let $c\in\mathbb{R}^2$ and let $K_c(p)=(c\cdot p,-p_x,-p_y)$, with larger tuples preferred. For a finite set $S$ of closed half-planes, let $v(S)$ be the maximizer of $K_c$ on $\bigcap S$ when it exists. Let $G$ be a finite set of closed half-planes whose program has an attained $K_c$-maximum, and let $R$ be a set of $m\ge 1$ further closed half-planes such that $\bigcap(G\cup R)\ne\varnothing$. Then at most two $h\in R$ satisfy $v(G\cup(R\setminus\{h\}))\ne v(G\cup R)$. Hence, if the members of $R$ are added to $G$ in a uniformly random order, the probability that adding the last member changes the optimum is at most $2/m$.

## Depends on

- [Closed half-plane](../low-dimensional-linear-programming/closed-half-plane.md)
- [Uniformly random rearrangement of a list](../../randomized-algorithms/average-case-running-time/uniform-permutation.md)

## Proof depends on

- Helly's theorem in the plane (`Convex.helly_theorem` in Mathlib). Let $v=v(G\cup R)$ and let $U$ be the set of points $p$ with $K_c(p)$ lexicographically larger than $K_c(v)$. This set is convex and misses $\bigcap(G\cup R)$, so at most three of the sets in $G\cup R\cup\{U\}$ already have empty intersection. One of them is $U$, because $\bigcap(G\cup R)\ne\varnothing$. So at most two half-planes $h',h''\in G\cup R$ suffice for $h'\cap h''\cap U=\varnothing$, and removing any $h\in R$ other than these two leaves $v$ optimal. The argument needs no edges: the feasible region may be a segment or a single point.

## Sources

- R. Seidel, [“Small-Dimensional Linear Programming and Convex Hulls Made Easy”](https://link.springer.com/content/pdf/10.1007/BF02574699.pdf), *Discrete & Computational Geometry* 6 (1991), 423–434: pp. 425–426 (after making the optimum canonical, at most $d$ constraints can change it when deleted, without a general-position assumption, and a uniformly random last constraint changes it with probability at most $d/m$); specialize to $d=2$.
- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and Applications*, 3rd ed., Springer, 2008, §4.4, Lemma 4.8 and its proof, pp. 78–79, an argument by edges that applies when the feasible region is a full-dimensional polygon: only the at most two half-planes containing the edges incident to the lexicographically smallest optimum can change it when removed; the proof explicitly notes that more than two boundary lines may pass through the optimum, in which case removing one of those two may not change it.
