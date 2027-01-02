# Recursion for the Clar covering polynomial at a vertex of degree two

Use benzenoid systems $B$ and their hexagons as in [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md). Write $V(s)$ for the set of the six vertices of a hexagon $s$. For a subgraph $G$ of $B$ let $\mathcal H(G)$ be the set of hexagons of $B$ all six of whose edges lie in $G$. A *Clar cover* of $G$ is a spanning subgraph of $G$ each of whose components is either a single edge of $G$ or a hexagon in $\mathcal H(G)$; the empty graph $\varnothing$ has exactly one Clar cover, itself. The *Clar covering polynomial* is

$$\zeta(G;x)=\sum_{C}x^{h(C)}\in\mathbb Z_{\ge0}[x],$$

summed over Clar covers $C$ of $G$, where $h(C)$ is the number of hexagon components of $C$.

**Theorem.** Let $G$ be a subgraph of a benzenoid system, and let $u$ be a vertex of $G$ that has degree $2$ in $G$, with neighbours $v\ne w$, and lies in exactly one hexagon $s\in\mathcal H(G)$. Then

$$\zeta(G;x)=\zeta(G-u-v;x)+\zeta(G-u-w;x)+x\,\zeta(G-V(s);x).$$

See [Zhang–Zhang Clar covering polynomial recursion theorem](zhang-zhang-clar-covering-polynomial-recursion.md) for the recursion at an arbitrary vertex.

## Proof sketch

This is the recursion at the vertex $u$: the sum over the edges at $u$ has the two terms for $v$ and $w$, and the sum over the hexagons through $u$ has the one term for $s$.

## Sources

- Heping Zhang and Fuji Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete Applied Mathematics 69 (1996), no. 1-2, 147–167. <https://doi.org/10.1016/0166-218x(95)00081-2>
