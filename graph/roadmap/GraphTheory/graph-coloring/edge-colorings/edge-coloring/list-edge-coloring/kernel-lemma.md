# The kernel lemma for list edge coloring

Let $M$ be a finite loopless multigraph and $k \ge 0$ an integer. Suppose its [line multigraph](incidence-line-multigraph.md) $L(M)$ has a [kernel-perfect orientation](kernel-perfect-orientations.md) $H$ in which every vertex $e$ has fewer than $k$ outgoing arcs, counted with multiplicity. Then $M$ is $k$-list-edge-colorable: for every assignment of a finite list $S_e$ of at least $k$ colors to each edge $e$, there is a proper edge coloring $c$ with $c(e)\in S_e$ for every $e$.

The least $k \ge 0$ for which $M$ is $k$-list-edge-colorable is the [list chromatic index](../exists-list-chromatic-index.md) of $M$.

## Proof sketch

If no edges remain, stop. Otherwise, keep the number of colors in each remaining list strictly larger than the corresponding outdegree. Choose a color appearing in some list, and take a kernel in the subdigraph induced by the edges whose lists contain it. Color this kernel with the chosen color: its edges are pairwise nonincident in $M$. Remove the colored edges and erase the color from the remaining lists. Every edge that loses a color also loses an outgoing arc into the kernel, so the strict inequality persists. The kernel of a nonempty induced subdigraph cannot be empty; repetition therefore colors all edges.

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §1, p. 2, Lemma 1 (Bondy, Boppana and Siegel).
- A. Blumenthal, On Galvin's Theorem and Stable Matchings, Auburn University thesis, 2016, §2.1, Theorem 2.1 and its induction on the remaining vertices.
