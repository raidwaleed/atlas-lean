# Worst-case logarithmic updates on a dynamic planar convex hull

Is there a data structure that maintains a finite set $S$ of points of $\mathbb{R}^2$ under insertions and deletions, allowed whatever $S$ is, degenerate sets included, such that, over any sequence of operations starting from the empty set and with $n$ the number of points before each operation, insertions and deletions of points each take $O(\log(n+2))$ worst-case time and [extreme-point, tangent and gift-wrapping queries](queries-on-a-dynamic-planar-convex-hull.md), asked while $S$ has at least three points not all on one line, each take $O(\log(n+2))$ worst-case time, where time is measured on the unit-cost [real RAM](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md), whose operations on real numbers are exact arithmetic and comparisons? This is a specialization of TOPP 12's question, which the Remarks restate.

With amortized bounds for the updates, the answer is yes ([Dynamic planar convex hull with logarithmic amortized updates](dynamic-planar-convex-hull-with-logarithmic-amortized-updates.md)). The question asks whether every update can be done in logarithmic time in the worst case. It does not ask for line-stabbing queries, which are the subject of [a separate question](logarithmic-line-stabbing-on-a-dynamic-planar-convex-hull.md).

## Depends on

- [Queries on a dynamic planar convex hull](queries-on-a-dynamic-planar-convex-hull.md)
- [Real RAM, the Real 3SUM hypothesis and the Real APSP hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. TOPP 12 asks whether the convex hull of a changing planar point set can be maintained with logarithmic time for updates and queries alike: with $n$ the current number of points, every insertion, every deletion and each of several kinds of query about the hull should take $O(\log n)$ time (Statement). After the work of Brodal and Jacob, it is still open whether the worst case, too, allows a logarithmic bound (Status/Conjectures). Overmars and van Leeuwen give a structure with $O(\log^2 n)$ time for insertions and deletions and $O(\log n)$ time for every kind of query that the problem describes, all in the worst case (Partial and Related Results). Brodal and Jacob themselves leave open whether any structure has $O(\log n)$ update times in the worst case (Section 8), and the main problem that Jacob's dissertation leaves open is to turn its amortized time bounds into worst-case bounds of the same order (Section 1.7).

## Sources

- [The Open Problems Project, problem 12](https://topp.openproblem.net/p12), source file `Problems/P.000012` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- G. S. Brodal and R. Jacob, "Dynamic planar convex hull", *Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer Science* (FOCS 2002), 617–626, doi:[10.1109/SFCS.2002.1181985](https://doi.org/10.1109/SFCS.2002.1181985); author copy at <https://cs.au.dk/~gerth/papers/focs02.pdf>: Section 8.
- R. Jacob, *Dynamic Planar Convex Hull*, PhD dissertation, University of Aarhus, BRICS Dissertation Series DS-02-3, 2002, <https://www.brics.dk/DS/02/3/BRICS-DS-02-3.pdf>: Section 1.7, Section 2.1.1 (the dissertation's model of computation is the unit-cost real RAM) and Section 2.1.2 (its algorithms are formulated for an order-$k$ branching pointer machine, which the real RAM simulates without slowdown), from which this page takes the real RAM as its convention, TOPP fixing no model.
- M. H. Overmars and J. van Leeuwen, "Maintenance of configurations in the plane", *Journal of Computer and System Sciences* 23 (1981), 166–204.
