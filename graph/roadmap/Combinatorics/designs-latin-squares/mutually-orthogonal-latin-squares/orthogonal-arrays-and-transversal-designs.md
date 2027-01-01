# Latin squares, orthogonal arrays and transversal designs

Let $n \ge 1$ and $m \ge 1$ be integers. The following three statements are equivalent.

1. There are $m$ [mutually orthogonal Latin squares](mutual-orthogonality.md) of order $n$, that is, with rows, columns and symbols indexed by a set of $n$ elements.
2. There is an orthogonal array of strength $2$ and index $1$ with $m + 2$ columns and $n$ symbols, that is, an array with $n^2$ rows and $m + 2$ columns whose entries belong to a set of $n$ symbols, such that in any two different columns each ordered pair of symbols occurs in exactly one row.
3. There is a transversal design with $m + 2$ groups of $n$ points, that is, a set of $(m + 2) n$ points, a partition of it into $m + 2$ sets with $n$ points each, called groups, and a set of subsets, called blocks, such that each block contains exactly one point of each group and any two points of different groups lie together in exactly one block.

For $m = 1$ the first statement asks for one Latin square.

## Expansion

From squares $L_1, \dots, L_m$ on a set $X$ one gets the array with the rows $(x, y, L_1(x, y), \dots, L_m(x, y))$ for $x, y \in X$. From an array one gets a transversal design: the points are the pairs of a column and a symbol, the groups belong to the columns, and the blocks belong to the rows. From a transversal design one gets squares: order the groups and identify each of them with one set $X$ of $n$ elements; for $x$ in the first group and $y$ in the second one let $L_i(x, y)$ be the point of the group with the number $i + 2$ that lies in the block through $x$ and $y$. In each case the conditions for two columns or two groups turn into the conditions on rows, columns and pairs of squares. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Hedayat, Sloane and Stufken and in Stinson's book for the equivalence of the three notions, compare the statement with them, in particular the definition of a transversal design for $n = 1$, and give the places.

## Depends on

- [Mutual orthogonality of Latin squares](mutual-orthogonality.md)

## Proof depends on

None.

## Related topics

- [Bose's equivalence for affine planes](mols-iff-affine-plane.md)
- [The Rao bound for orthogonal arrays](rao-bound-for-orthogonal-arrays.md)

## Sources

- A. S. Hedayat, N. J. A. Sloane and J. Stufken, *Orthogonal Arrays: Theory and Applications*, Springer, 1999 (not read; unverified).
- D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer, 2004 (not read; unverified).
