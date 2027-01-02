# Scattered compact Hausdorff spaces and maps onto the unit interval

Let $X$ be a compact Hausdorff space, which may be empty. It is *scattered* if every nonempty subset $A$ of $X$ has an isolated point, that is, a point $a \in A$ for which there is an open set $U$ of $X$ with $U \cap A = \{a\}$.

Then $X$ is scattered if and only if there is no continuous surjective map from $X$ to the unit interval $[0, 1]$.

## Expansion

Let $f : X \to [0, 1]$ be continuous and surjective. By Zorn's lemma and compactness there is a minimal closed set $K \subseteq X$ with $f(K) = [0, 1]$. If $p$ were an isolated point of $K$, the image of the compact set $K \setminus \{p\}$ would be closed and would contain all points of $[0, 1]$ other than $f(p)$, so it would be $[0, 1]$. So $K$ has no isolated point, and $X$ is not scattered. For the converse, suppose that $X$ is not scattered, and let $A$ be a nonempty subset of $X$ without isolated points. Its closure $P$ is compact and has no isolated points either. So every nonempty open subset of $P$ has at least two points. Step by step one finds nonempty open subsets $P_s$ of $P$ for all finite sequences $s$ of zeros and ones, such that the closures of $P_{s0}$ and $P_{s1}$ are disjoint and contained in $P_s$. The points that lie, for every $n$, in one of the closures of the sets $P_s$ with $s$ of length $n$ form a closed set $K$. For a point of $K$ these sequences $s$ are the beginnings of one infinite sequence of zeros and ones, and this defines a continuous map of $K$ onto the Cantor space of all such infinite sequences. The inverse image of a basic cylinder is $K \cap \overline{P_s}$, which is open and closed in $K$, since the finitely many sets of that level partition $K$ into closed sets. Every branch occurs, by the compactness of $P$ applied to its nested nonempty closed sets. The Cantor space maps onto $[0, 1]$, and by Tietze's theorem the resulting map $K \to [0, 1]$ extends to $X$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Pełczyński and Semadeni and in the book of Semadeni for the characterisations of scattered compact spaces, compare the statement with them and give the places.

## Depends on

- [Compact space](../../../topological-spaces/compact-space.md)
- [Hausdorff space](../../hausdorff-separation/hausdorff-space.md)
- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Is Scattered](../../../../GroupTheory/profinite-and-topological-groups/kourovka9-problem47/is-scattered.md)

## Proof depends on

- [Zorn's lemma](../../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)
- [The continuous image of a compact space is compact](../../../compactness/compact-image.md)
- [Compact metric spaces are images of the Cantor space](../../../descriptive-set-theory/hausdorff-alexandroff-theorem/compact-metric-spaces-are-images-of-the-cantor-s.md)
- [Tietze extension theorem for functions into a closed interval](../../tietze-extension.md)

## Sources

- A. Pełczyński and Z. Semadeni, *Spaces of continuous functions (III). Spaces $C(\Omega)$ for $\Omega$ without perfect subsets*, Studia Mathematica 18 (1959), 211–222 (not read; unverified).
- Z. Semadeni, *Banach Spaces of Continuous Functions*, PWN, Warsaw, 1971 (not read; unverified).
