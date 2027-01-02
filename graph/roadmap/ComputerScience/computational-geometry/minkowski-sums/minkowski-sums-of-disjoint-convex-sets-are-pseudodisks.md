# Pseudodisks from Minkowski sums with a convex polygon

A finite family of convex sets $o_1, \dots, o_n$ in the plane is a family of *pseudodisks* if for any two distinct indices $i, j$ both set differences $o_i \setminus o_j$ and $o_j \setminus o_i$ are connected, where the empty set counts as connected; otherwise $o_i$ and $o_j$ have a *crossing intersection*. A *convex polygon* is here the convex hull of a finite set of points, with nonempty interior. Let $n \ge 0$ be an integer, let $T_1, \dots, T_n$ be convex polygons with pairwise disjoint interiors and let $R$ be a convex polygon. Then the [Minkowski sums](minkowski-sum-of-two-convex-polygons.md) $T_i \oplus R$, $1 \le i \le n$, form a family of pseudodisks: no two of them have a crossing intersection.

## Proof sketch

Compare extreme points: for each direction the extreme points of $T_i \oplus R$ are sums of extreme points of $T_i$ and of $R$. The outer common supporting lines of $T_i$ and $T_j$ have as outward normals exactly the directions in which the two are equally extreme, and these directions separate those in which $T_i$ is the more extreme one from those in which $T_j$ is. For disjoint polygons there are exactly two such lines.

The proof uses [Minkowski sum of two convex polygons](minkowski-sum-of-two-convex-polygons.md).

## Sources

- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 34, "The Union of Pseudodisks" (the definition by connected set differences, Fig. 181) and Lemma 1 with its proof
