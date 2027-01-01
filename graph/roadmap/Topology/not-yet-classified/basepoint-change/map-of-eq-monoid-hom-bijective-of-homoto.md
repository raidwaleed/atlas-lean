# Homotopy equivalences induce isomorphisms of homotopy groups

If $f:X\to Y$ is a
homotopy equivalence, then for $n\ge1$ and every $x\in X$ the induced homomorphism
$f_*:\pi_n(X,x)\to\pi_n(Y,f(x))$ is bijective. Neither inverse homotopy has to fix a basepoint.

## Proof sketch

Choose a homotopy inverse $g$ of $f$, put $y=f(x)$ and $x'=g(y)$, and write a second subscript for the source basepoint. If $h$ is the path from $x'$ to $x$ traced by $x$ under a homotopy $gf\simeq\mathrm{id}_X$, then [functoriality](../../algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-group-induced-homomorphism.md) and [change of basepoint along the homotopy](map-of-eq-eq-change-basepoint-comp.md) give $g_{*,y}\circ f_{*,x}=(gf)_{*,x}=\beta_h\circ(\mathrm{id}_X)_{*,x}=\beta_h$. This is an [isomorphism](change-basepoint-mul-equiv.md) from $\pi_n(X,x)$ to $\pi_n(X,x')$, so $f_{*,x}$ is injective.

Applying the same argument to $fg\simeq\mathrm{id}_Y$ at $y$ shows that $f_{*,x'}\circ g_{*,y}$ is an isomorphism, so $g_{*,y}\colon\pi_n(Y,y)\to\pi_n(X,x')$ is injective.

For any $b\in\pi_n(Y,y)$, surjectivity of $g_{*,y}\circ f_{*,x}$ gives $a\in\pi_n(X,x)$ with $g_{*,y}(f_{*,x}(a))=g_{*,y}(b)$. Cancelling $g_{*,y}$ gives $f_{*,x}(a)=b$, proving surjectivity.

## Sources

- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition, §4.1, p. 342 and Exercise 2, p. 358.
