# Basic values and multiplicativity of the Clar covering polynomial

Use benzenoid systems $B$ and their hexagons as in [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md). For a subgraph $G$ of $B$ let $\mathcal H(G)$ be the set of hexagons of $B$ all six of whose edges lie in $G$. A *Clar cover* of $G$ is a spanning subgraph of $G$ each of whose components is either a single edge of $G$ or a hexagon in $\mathcal H(G)$; the empty graph $\varnothing$ has exactly one Clar cover, itself. The *Clar covering polynomial* is

$$\zeta(G;x)=\sum_{C}x^{h(C)}\in\mathbb Z_{\ge0}[x],$$

summed over Clar covers $C$ of $G$, where $h(C)$ is the number of hexagon components of $C$.

**Theorem.** For subgraphs of a benzenoid system:

1. $\zeta(\varnothing;x)=1$.
2. $\zeta(G;x)=0$ if $G$ has an isolated vertex, that is, a vertex without a neighbour in $G$.
3. $\zeta(G_1\sqcup G_2;x)=\zeta(G_1;x)\,\zeta(G_2;x)$ if $G_1$ and $G_2$ have no common vertex, where $G_1\sqcup G_2$ is their union.

See [Zhang–Zhang Clar covering polynomial recursion theorem](zhang-zhang-clar-covering-polynomial-recursion.md) for the recursion at a vertex.

## Proof sketch

All three are immediate from the definition. An isolated vertex of $G$ lies on no edge and on no hexagon of $G$, so no spanning subgraph of $G$ is a Clar cover. For the product, $\mathcal H(G_1\sqcup G_2)=\mathcal H(G_1)\sqcup\mathcal H(G_2)$ for vertex-disjoint pieces, and a Clar cover of $G_1\sqcup G_2$ consists of a Clar cover of $G_1$ and a Clar cover of $G_2$.

## Sources

- Heping Zhang and Fuji Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete Applied Mathematics 69 (1996), no. 1-2, 147–167. <https://doi.org/10.1016/0166-218x(95)00081-2>
