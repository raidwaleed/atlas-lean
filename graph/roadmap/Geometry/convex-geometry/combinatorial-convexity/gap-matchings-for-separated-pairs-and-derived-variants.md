# Gap matchings for separated pairs and derived variants

Let $\mathcal F$ be a finite nonempty family of separated $d$-intervals, with one nonempty compact interval on each of $d\ge 2$ labeled real lines. Two members are disjoint if their intervals are disjoint on every line. Let $\nu$ be the largest size of a pairwise disjoint subfamily. A transversal is a set of points on the labeled lines such that each member contains a chosen point in at least one interval on the corresponding line, endpoints included.

For separated $2$-intervals the family admits a transversal with at most $\nu$ points on each line. Explicitly, there are sets $X,Y\subseteq\mathbb R$ with $|X|,|Y|\le\nu$ such that

$$I\cap X\ne\varnothing\quad\text{or}\quad J\cap Y\ne\varnothing\qquad\text{for every }(I,J)\in\mathcal F.$$

Thus the total is at most $2\nu$, with separate budgets for the two lines.

For separated $d$-intervals with $d>2$, an elementary bound is $d\nu$ points on each line, hence $d^2\nu$ in total.

For a finite nonempty family of pairs of nonempty compact intervals on **one** line, interpret each member as the union of its two intervals. They may overlap or coincide. Now $\nu$ counts the maximum number of pairwise disjoint unions. There is a set of at most $3\nu$ points on the line meeting every union.

The last two bounds do not assert optimality.

## Depends on

None.

## Proof depends on

- [Balanced cut gaps on products of simplices](balanced-cut-gaps-on-products-of-simplices.md): the weights on missed members when the proposed cut budget fails.
- [Exists perm pos of doubly Stochastic](../../../GameTheory/social-choice/envy-free-division-protocols/exists-perm-pos-of-doubly-stochastic.md): a permutation supported on positive gap pairs, with the two gap indices symmetrized in the single-line case.

## Expansion

Separate the matching of gaps on two labeled lines from the estimates for several lines and for two intervals on a common line.

## Sources

- T. Kaiser, [Transversals of d-Intervals](https://doi.org/10.1007/PL00009315), *Discrete & Computational Geometry* 18 (1997), Theorem 1.1 (attributed to Tardos), pp. 196–197 (not read; unverified), for the separated two-line problem.
- G. Tardos, *Transversals of 2-intervals, a topological approach*, *Combinatorica* 15(1) (1995), 123–134, Theorem 1.2 (not read; unverified), for the separated two-line theorem and the topological approach.
- The proof of the two-line bound and both companion estimates are derived here.
