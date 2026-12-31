# Ajtai–Szemerédi corners theorem

For every real number $\delta > 0$ there is an integer $N_0 \ge 1$ such that for every integer $N \ge N_0$, every set $A \subseteq \{1, 2, \dots, N\}^2$ with $|A| \ge \delta N^2$ contains a corner: there are integers $x$, $y$ and $d > 0$ with

$$(x, y),\ (x + d, y),\ (x, y + d) \in A.$$

## Remarks

[Erdős Problem 658, as a statement](squares-in-dense-subsets-of-the-grid/dense-grid-contains-square-holds.md) gives, under the same hypotheses, all four vertices of an axis-parallel square with $d \ge 1$; three of them form a corner.

## Expansion

First allow $d$ to be any nonzero integer. Take $4N - 1$ different points, one for each of the $N$ values of $x$, one for each of the $N$ values of $y$ and one for each of the $2N - 1$ values of $x + y$, and for each $(x, y) \in A$ the triple of the points for $x$, for $y$ and for $x + y$. Two different triples share at most one point, so three triples lie within six points only if any two of them share a point and these three points are different, one of each kind; then the three elements of $A$ form a corner with $d \ne 0$. If $A$ has no such corner, the Ruzsa–Szemerédi $(6, 3)$ theorem therefore bounds $|A|$ by a quantity that is $o(N^2)$. To get $d > 0$, choose $z \in \{2, \dots, 2N\}^2$ for which $A' = A \cap (z - A)$ has at least $\delta^2 N^2/4$ elements, which is possible by averaging, and apply the first part to $A'$. The map $a \mapsto z - a$ sends $A'$ to itself and changes the sign of $d$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Zhao's book for the corners theorem, compare the statement with it, the condition $d > 0$ included, and give the place.

## Depends on

None.

## Proof depends on

- [The Ruzsa–Szemerédi (6, 3) theorem](../../extremal-set-theory/hypergraph-turan/ruzsa-szemer-di-6-3-theorem/six-three-extremal-number-little-o-holds.md)

## Sources

- Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*, Cambridge University Press, 2023 (not read; unverified).
- M. Ajtai and E. Szemerédi, "Sets of lattice points that form no squares", *Studia Scientiarum Mathematicarum Hungarica* 9 (1974), 9–11 (not read; unverified).
