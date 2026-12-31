# Number of legal matchings in trees of maximum degree three

**Setting.** A *matching* of a tree $S$ is a set of its edges no two of which share a vertex; a matching $M$ in $S$ is *legal* if $S - M$ has no component consisting of a single edge joined to two edges of $M$. The *core tree* $T_c$ of an unrooted binary phylogenetic tree $T$ is $T$ with all leaves removed.

**Theorem.** The maximum number of legal matchings in a tree with $m$ nodes and maximum degree $3$ (the standing assumption of Section 5 of the source, satisfied by the core tree $T_c$ of a binary phylogenetic tree) is $O(\alpha^m)$ with $\alpha = (13384 + 8\sqrt{2793745})^{1/22} \approx 1.5895$.

## Expansion

Counting matchings by a recursion over rooted subtrees bounds the search space, and the same recursion enumerates the candidates.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)

## Proof depends on

None.

## Sources

- Steven Kelk, Ruben Meuwese and Stephan Wagner, "Convex Characters, Algorithms, and Matchings", SIAM Journal on Discrete Mathematics 38 (2024), 380–411, <https://doi.org/10.1137/21m1463999>; numbering as in arXiv:2111.12632: Definition 1, Corollary 2, Theorems 4–5, Lemma 6 and Definition 4, Theorems 6–7.
