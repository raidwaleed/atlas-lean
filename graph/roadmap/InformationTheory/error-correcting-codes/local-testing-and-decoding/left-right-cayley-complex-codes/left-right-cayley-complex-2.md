# Left-right Cayley complex

Let $G$ be a group. A **left-right Cayley complex** on $G$ is given by two finite sets $A, B \subseteq G$ such that

- $A$ and $B$ are symmetric: $A = A^{-1}$ and $B = B^{-1}$;
- neither contains the identity, and each of them generates $G$;
- they have the same size $\Delta = |A| = |B|$;
- they satisfy the total no-conjugacy condition: $ag \ne gb$ for all $g \in G$, $a \in A$ and $b \in B$.

For a finite group $G$ it is written $\mathrm{Cay}^2(A, G, B)$; its vertices are the elements of $G$. See [Left Graph](left-graph.md) and [Right Graph](right-graph.md) for its edges, and [Cell Setoid](cell-setoid.md) and [Square](square.md) for its squares.

## Remarks

The square of a triple $(a,g,b)\in A\times G\times B$ is the class $[a,g,b]=\{(a,g,b),(a^{-1},ag,b),(a^{-1},agb,b^{-1}),(a,gb,b^{-1})\}$. It is bounded by the four-cycle $g, gb, agb, ag, g$ of alternating $B$- and $A$-edges, and its four triples root it at its vertices $g$, $ag$, $agb$ and $gb$. A square is this labelled class, not its set of vertices. The squares containing a vertex $g$ are the classes $[a,g,b]$ with $a\in A$ and $b\in B$. Because left and right multiplications commute, and by the conditions on $A$ and $B$, [every square has four distinct vertices](corner-vertex-injective.md) and [$(a,b)\mapsto[a,g,b]$ is a bijection from $A\times B$ onto the squares containing $g$](incident-squares-equiv.md). So [every vertex lies in exactly $\Delta^2$ squares](card-incident-squares.md), and [its link is the complete bipartite graph $K_{\Delta,\Delta}$ with sides $A$ and $B$](link-eq-complete-bipartite-graph.md). These remarks are not part of the definition.

## Sources

- I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, "Locally testable codes with constant rate, distance, and locality", STOC (2022), arXiv:2111.04808 (v2), Section 3: Definition 3.1 (the complex, with squares the classes $[a, g, b]$), Definition 3.5 (the link of a vertex), Definition 3.6 (the total no-conjugacy condition) and Claim 3.7 (four distinct vertices per square, and $(a, b) \mapsto [a, g, b]$ a bijection from $A \times B$ onto the squares containing $g$).
- O. Goldreich, "On the locally testable code of Dinur et al. (2021)", ECCC TR21-175 (2021).
