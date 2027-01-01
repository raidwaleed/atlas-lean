# Cap product of singular homology with singular cohomology

Let $X$ be a [topological space](../../topological-spaces/topological-space.md) and $R$ a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). Use ordinary (unreduced) singular chains $C_k(X; R)$, which are zero in negative degrees, with [singular homology](singular-homology-functor.md) $H_k(X; R)$ and [singular cohomology](singular-cohomology-coefficients.md) $H^l(X; R)$. A singular cochain in $C^l(X; R)$ is an $R$-linear map $C_l(X; R) \to R$. For $c \in C_k(X; R)$ and $\varphi \in C^l(X; R)$ with $k, l \ge 0$, write $c \frown \varphi \in C_{k-l}(X; R)$ for the [cap product of chains with cochains](part-01/cap.md).

The cap product of a cycle and a cocycle is a cycle, and its homology class does not change when either factor changes by a boundary or a coboundary. For all $k, l \ge 0$ the cap product therefore induces an $R$-bilinear *cap product* $H_k(X; R) \times H^l(X; R) \to H_{k-l}(X; R)$, $([c], [\varphi]) \mapsto [c \frown \varphi]$. For $k < l$ its target is zero.

## Remarks

The source's claims beyond the statement above. On chains, the cap product is given by $\sigma \frown \varphi = \varphi(\sigma|[v_0, \dots, v_l])\, \sigma|[v_l, \dots, v_k]$ for a singular $k$-simplex $\sigma\colon \Delta^k \to X$ with $k \ge l$, where $\sigma|[v_i, \dots, v_j]$ is the restriction of $\sigma$ to that face, identified with a standard simplex, and by $0$ for $k < l$, extended $R$-bilinearly.

## Proof sketch

With these conventions the [boundary formula](part-01/cap-product-boundary-formula.md) $\partial(\sigma \frown \varphi) = (-1)^l(\partial \sigma \frown \varphi - \sigma \frown \delta\varphi)$ holds for all $k$ and $l$; for $k < l$ its three terms are zero. Hence $\partial(c \frown \varphi) = 0$ for a cycle $c$ and a cocycle $\varphi$. Moreover $\partial b \frown \varphi = (-1)^l\,\partial(b \frown \varphi)$ for a chain $b$ and a cocycle $\varphi$ of degree $l$. For $l>0$ and a cochain $\psi$ of degree $l-1$, $c \frown \delta\psi = (-1)^l\,\partial(c \frown \psi)$ for a cycle $c$; for $l=0$ there are no nonzero coboundaries. So the class does not change. The boundary formula is used only for this descent to homology; the chain-level operation is defined directly.

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Section 3.3.
