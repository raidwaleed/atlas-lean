# Zhang–Zhang Clar covering polynomial recursion theorem

The Clar covering polynomial of a benzenoid counts Clar covers by their number of hexagons; it obeys a recursion at every vertex.

Use benzenoid systems $B$ and their hexagons as in [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md). Write $V(s)$ for the set of the six vertices of a hexagon $s$. For a subgraph $G$ of $B$ let $\mathcal H(G)$ be the set of hexagons of $B$ all six of whose edges lie in $G$. A *Clar cover* of $G$ is a spanning subgraph of $G$ each of whose components is either a single edge of $G$ or a hexagon in $\mathcal H(G)$; the empty graph $\varnothing$ has exactly one Clar cover, itself. The *Clar covering polynomial* is

$$\zeta(G;x)=\sum_{C}x^{h(C)}\in\mathbb Z_{\ge0}[x],$$

summed over Clar covers $C$ of $G$, where $h(C)$ is the number of hexagon components of $C$.

**Theorem.** Let $G$ be a subgraph of a benzenoid system. For every vertex $u$ of $G$,

$$\zeta(G;x)=\sum_{w:\,uw\in E(G)}\zeta(G-u-w;x)+x\sum_{s\in\mathcal H(G),\ u\in V(s)}\zeta(G-V(s);x).$$

See [Basic values and multiplicativity of the Clar covering polynomial](clar-covering-polynomial-basic-values-and-multiplicativity.md) for the empty graph, isolated vertices and disjoint unions, [Recursion for the Clar covering polynomial at a vertex of degree two](clar-covering-polynomial-recursion-at-a-vertex-of-degree-two.md) for a special case, [Values, degree and leading coefficient of the Clar covering polynomial of a benzenoid system](clar-covering-polynomial-values-degree-and-leading-coefficient.md) for the polynomial of $B$ itself, and [Clar covering polynomials of benzene and naphthalene](clar-covering-polynomials-of-benzene-and-naphthalene.md) for two examples.

## Remarks

The source's claims beyond the statement above. Zhang and Zhang introduced the Clar covering polynomial to package Kekulé structures and Clar's aromatic sextets in one generating function; the recursion makes it computable by deleting the two ends of an edge or the six vertices of a hexagon at a time.

## Proof sketch

In a Clar cover the vertex $u$ lies in exactly one component: an edge $uw$, leaving a Clar cover of $G-u-w$, or a hexagon $s\ni u$ of $\mathcal H(G)$, leaving a Clar cover of $G-V(s)$; one checks that $\mathcal H(G-u-w)$ and $\mathcal H(G-V(s))$ are exactly the hexagons of $\mathcal H(G)$ avoiding the deleted vertices, so the correspondence is a bijection preserving the weight up to the factor $x$ of a deleted hexagon.

## Sources

- Heping Zhang and Fuji Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete Applied Mathematics 69 (1996), no. 1-2, 147–167. <https://doi.org/10.1016/0166-218x(95)00081-2>
