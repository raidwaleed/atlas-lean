# Disjoint planar segments admit a binary space partition of size O(n log n / log log n)

For $n \ge 3$, where $n \log n / \log\log n$ is defined and positive, every set of $n$ pairwise disjoint line segments in the plane admits an auto-partition of size $O(n \log n / \log\log n)$ (Tóth), with a constant independent of the set; in particular, since every auto-partition is a [binary space partition](binary-space-partition-of-disjoint-planar-segments.md), it admits a BSP of this size. The bound concerns the number of fragments only.

## Depends on

- [Binary space partition of disjoint planar segments](binary-space-partition-of-disjoint-planar-segments.md)

## Remarks

The sources' claims beyond the statement above. TOPP 14 asks whether $n$ disjoint segments in the plane always admit a BSP of size below $\Theta(n \log n)$ (Statement), and lists the question as solved by Tóth (Status/Conjectures); the earlier bound $O(n \log n)$ is due to Paterson and Yao (Partial and Related Results). Tóth's proof is constructive and gives a deterministic algorithm that builds a BSP tree in $O(n \operatorname{polylog} n)$ time (Tóth 2011, Section 1). The tree can have linear height (TOPP 14, Partial and Related Results), for example when there are $n$ boundary segments, in the paper's sense, all adjacent to one convex cycle (Tóth 2011, Section 7). The size bound is optimal up to the constant factor (abstract; see the [lower bound](lower-bound-on-binary-space-partitions-of-segments.md)); whether the height can be logarithmic at the same time is a [separate question](optimal-size-binary-space-partitions-of-logarithmic-height.md).

## Sources

- Cs. D. Tóth, "Binary plane partitions for disjoint line segments", *Discrete & Computational Geometry* 45 (2011), 617–646, doi:[10.1007/s00454-011-9341-0](https://doi.org/10.1007/s00454-011-9341-0); author version at <http://csabatoth.org/bsp16.pdf>: Theorem 1 and Theorem 2 (BSPs and auto-partitions of size $O(n \log n/\log\log n)$), and Section 7 (the BSPs constructed may have height linear in $n$).
- [The Open Problems Project, problem 14](https://topp.openproblem.net/p14), source file `Problems/P.000014` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
