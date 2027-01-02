# Clar covering polynomials of benzene and naphthalene

Use benzenoid systems $B$ and their hexagons as in [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md). A *Clar cover* of $B$ is a spanning subgraph of $B$ each of whose components is either a single edge or a hexagon of $B$. The *Clar covering polynomial* of $B$ is

$$\zeta(B;x)=\sum_{C}x^{h(C)}\in\mathbb Z_{\ge0}[x],$$

summed over Clar covers $C$ of $B$, where $h(C)$ is the number of hexagon components of $C$.

**Theorem.** If $B$ has exactly one hexagon (benzene), then $\zeta(B;x)=2+x$. If $B$ has exactly two hexagons (naphthalene), then $\zeta(B;x)=3+2x$.

See [Zhang–Zhang Clar covering polynomial recursion theorem](zhang-zhang-clar-covering-polynomial-recursion.md) for the polynomial of a subgraph and its recursion, and [Values, degree and leading coefficient of the Clar covering polynomial of a benzenoid system](clar-covering-polynomial-values-degree-and-leading-coefficient.md) for its degree and leading coefficient.

## Proof sketch

Benzene has two Kekulé structures, and the hexagon is its only other Clar cover. Naphthalene has three Kekulé structures. Its two hexagons share an edge, so a Clar cover has at most one of them as a component, and then the four remaining vertices form a path, which has one perfect matching; so there is one further Clar cover for each of the two hexagons.

## Sources

- Heping Zhang and Fuji Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete Applied Mathematics 69 (1996), no. 1-2, 147–167. <https://doi.org/10.1016/0166-218x(95)00081-2>
