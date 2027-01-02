# A reduction system from short curve iterates

Let $S=S_{g,n}$ be a connected oriented surface of genus $g$ with $n$ punctures, no boundary and $2-2g-n<0$. Let $f\in\mathrm{Mod}(S)$ act by change of marking on Teichmüller space $\mathcal T(S)$ with its Teichmüller metric $d_T$. Write $D_f(X)=d_T(X,fX)$ and $\tau(f)=\inf_X D_f(X)$.

Suppose the infimum is not attained. There are an essential simple closed curve class $c$ on $S$ and an integer $m$ with $1\le m\le 3g-3+n$ such that $f^m c=c$ and the classes

$$
c,\ f^{-1}c,\ \ldots,\ f^{-(m-1)}c
$$

are distinct and admit pairwise disjoint representatives. Here curves are unoriented, considered up to isotopy, and essential means neither null-homotopic nor peripheral. Thus $f$ permutes a nonempty multicurve; it need not fix each component individually.

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Teichmüller displacement of a mapping class](teichmuller-displacement-of-a-mapping-class.md)
- [Geometric and algebraic intersection numbers on a surface](geometric-and-algebraic-intersection-numbers.md)

## Proof depends on

- [Short curves along a minimizing sequence for an unattained displacement](short-curves-along-minimizing-sequences.md)
- [Lengths of closed geodesics change by at most the dilatation](lengths-of-geodesics-and-the-teichmuller-distance.md)
- [Closed geodesics that cross are not both short](short-closed-geodesics-do-not-cross.md)
- [Harvey's curve complex of a surface](curve-complex-of-a-surface.md), for the largest number of disjoint classes

## Expansion

The steps of the proof have pages, listed above: a sufficiently short essential geodesic along a minimizing sequence, the length estimate for its first $3g-3+n$ inverse iterates in the same marked metric, and the disjointness of short geodesics. The orbit segment, including the initial class, is then compared with the maximum number of disjoint nonisotopic essential curves; in complexity one this uses disjointness, not adjacency in the modified curve graph. For the sphere with three punctures the proof uses that its Teichmüller space consists of one point, which has no page yet. What is left: a page for this fact, the expansion of the pages on the minimizing sequence and on the length estimate, and the comparison of the proof with the cited one.

## Sources

- B. Farb and D. Margalit, [*A Primer on Mapping Class Groups*](https://pagine.dm.unipi.it/~a019210/Farb%20Magalit_Primer%20on%20Teichmuller%20theory.pdf), authors’ version 5.0, Princeton University Press, §13.2.2, p. 393; §13.6.3, Step 2, pp. 406–407, including the orbit of the shortest curve; Lemma 12.5, p. 369, and Corollary 13.7, p. 403.
