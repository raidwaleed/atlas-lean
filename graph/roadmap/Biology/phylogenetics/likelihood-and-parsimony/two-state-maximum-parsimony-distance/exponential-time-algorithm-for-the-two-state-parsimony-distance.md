# Exponential-time algorithm for the two-state parsimony distance

**Setting.** Let $T, T'$ be unrooted binary phylogenetic trees on a taxon set $X$ with $|X| = n$. A *character* is a partition of $X$ into states; an *extension* of $f$ to $T$ labels all vertices, and the parsimony score $l_f(T)$ is the minimum number of edges with differently labeled ends over all extensions. The *two-state maximum parsimony distance* is

$$d^2_{MP}(T, T') = \max_{f \text{ two-state}} |l_f(T) - l_f(T')|.$$

Let $\alpha = (13384 + 8\sqrt{2793745})^{1/22} \approx 1.5895$.

**Theorem.** $d^2_{MP}(T, T')$ can be computed in $O(\alpha^{n} \cdot \mathrm{poly}(n))$ time, improving the $O^*(\phi^n)$ bound ($\phi$ the golden ratio; see [Fibonacci counts of convex characters](../../inference-and-comparison/distance-based-species-tree-estimation/species-trees-substitution-models-and-parsimony/enumeration-of-convex-characters/fibonacci-counts-of-convex-characters-on-phylogenetic-trees.md)) that follows from the [reduction to convex characters](reduction-of-the-two-state-parsimony-distance-to-convex-characters.md) alone and the trivial $O^*(2^n)$.

## Remarks

The source's claims beyond the statement above. Kelk, Meuwese and Wagner (Theorems 2–3, numbered as in arXiv:2111.12632) show that the same enumeration of convex characters, combined with fixed-parameter branching, computes an unrooted maximum agreement forest of $T, T'$ in $O^*(2.2973^n)$ time and a rooted one in $O^*(2.0649^n)$ time.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)

## Proof depends on

- [Reduction of the two-state parsimony distance to convex characters](reduction-of-the-two-state-parsimony-distance-to-convex-characters.md)
- [Covering convex characters and core-tree matchings](covering-convex-characters-and-core-tree-matchings.md)
- [Legal matchings suffice for the two-state parsimony distance](legal-matchings-suffice-for-the-two-state-parsimony-distance.md)
- [Number of legal matchings in trees of maximum degree three](number-of-legal-matchings-in-trees-of-maximum-degree-three.md)

## Sources

- Steven Kelk, Ruben Meuwese and Stephan Wagner, "Convex Characters, Algorithms, and Matchings", SIAM Journal on Discrete Mathematics 38 (2024), 380–411, <https://doi.org/10.1137/21m1463999>; numbering as in arXiv:2111.12632: Theorems 2–3 (agreement forests), Definition 1, Corollary 2, Theorems 4–5, Lemma 6 and Definition 4, Theorems 6–7.
