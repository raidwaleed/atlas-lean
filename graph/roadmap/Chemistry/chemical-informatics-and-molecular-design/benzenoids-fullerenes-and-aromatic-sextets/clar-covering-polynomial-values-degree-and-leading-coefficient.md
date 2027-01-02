# Values, degree and leading coefficient of the Clar covering polynomial of a benzenoid system

Use benzenoid systems $B$, their hexagons, Kekulé structures and $K(B)$ as in [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md), and Clar sets and the Clar number $\operatorname{Cl}(B)$ as in [Clar sets, Clar number and Fries number](clar-set-clar-number-and-fries-number.md). For a set $\mathcal S$ of hexagons let $V(\mathcal S)=\bigcup_{s\in\mathcal S}V(s)$, where $V(s)$ is the set of the six vertices of $s$. A *Clar cover* of $B$ is a spanning subgraph of $B$ each of whose components is either a single edge or a hexagon of $B$. The *Clar covering polynomial* of $B$ is

$$\zeta(B;x)=\sum_{C}x^{h(C)}\in\mathbb Z_{\ge0}[x],$$

summed over Clar covers $C$ of $B$, where $h(C)$ is the number of hexagon components of $C$.

**Theorem.** For a benzenoid system $B$:

1. $\zeta(B;0)=K(B)$.
2. $\zeta(B;1)$ is the number of Clar covers of $B$.
3. If $K(B)>0$, then $\deg\zeta(B;x)=\operatorname{Cl}(B)$, and the leading coefficient is the number of Clar covers with $\operatorname{Cl}(B)$ hexagons, which equals the sum, over all Clar sets $\mathcal S$ of size $\operatorname{Cl}(B)$, of the number of perfect matchings of $B-V(\mathcal S)$. The graph without vertices counts as having one perfect matching.

See [Zhang–Zhang Clar covering polynomial recursion theorem](zhang-zhang-clar-covering-polynomial-recursion.md) for the polynomial of a subgraph and its recursion, and [Clar covering polynomials of benzene and naphthalene](clar-covering-polynomials-of-benzene-and-naphthalene.md) for two examples.

## Proof sketch

Clar covers without hexagons are perfect matchings, which gives the constant term. A Clar cover whose hexagons form the set $\mathcal S$ exists if and only if $\mathcal S$ is a Clar set, and then there is one such cover for each perfect matching of $B-V(\mathcal S)$. If $K(B)>0$, the empty set is a Clar set, and the largest number of hexagons in a Clar cover is the largest size of a Clar set.

## Sources

- Heping Zhang and Fuji Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete Applied Mathematics 69 (1996), no. 1-2, 147–167. <https://doi.org/10.1016/0166-218x(95)00081-2>
