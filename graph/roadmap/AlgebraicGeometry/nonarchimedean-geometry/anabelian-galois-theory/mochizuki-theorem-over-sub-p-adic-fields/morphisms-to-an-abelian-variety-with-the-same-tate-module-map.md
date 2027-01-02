# Morphisms to an abelian variety with the same map to the Tate module agree when they agree at one point

Let $F$ be an algebraically closed field of characteristic $0$, $p$ a prime, $X$ a smooth connected variety over $F$
with a point $x_0 \in X(F)$, and $A$ an [abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
over $F$ with zero $0$. For a morphism $h \colon X \to A$, let $h_0 = h - h(x_0)$, a morphism sending $x_0$ to $0$, and let

$$\rho_h \colon \pi_1^{\mathrm{\acute{e}t}}(X, x_0) \xrightarrow{(h_0)_*} \pi_1^{\mathrm{\acute{e}t}}(A, 0) \longrightarrow T_p A$$

be the composite with the [surjection onto the $p$-adic Tate module](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/multiplication-by-n-as-a-galois-covering.md)
given by the coverings $p^m_A \colon A \to A$, $m \ge 1$.

**Theorem.** Let $f, g \colon X \to A$ be morphisms with $f(x_0) = g(x_0)$ and $\rho_f = \rho_g$. Then $f = g$.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Multiplication by n as a Galois covering](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/multiplication-by-n-as-a-galois-covering.md), for the map $\pi_1^{\mathrm{\acute{e}t}}(A, 0) \to T_p A$

## Proof depends on

- [Rational maps from a smooth variety to an abelian variety extend](../../../abelian-varieties/rational-maps-to-abelian-varieties-extend.md), to extend a morphism from a smooth curve to its smooth compactification
- [Universal property of the Jacobian](../../../algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/exists-unique-of-curve-comp.md)
- [Homomorphisms of abelian varieties are determined by their action on Tate modules](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md)

## Expansion

A good expansion separates the additivity of $h \mapsto \rho_h$, which reduces the theorem to a morphism $h$ with $h(x_0) = 0$ and $\rho_h = 0$,
from the case of a smooth curve, and adds a page for the existence of an irreducible curve through two given points of an irreducible variety.

## Sources

- The statement in this form and its proof are derived here. It is the step that the first paragraph of the proof of Theorem 14.1 of
  Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138 (1999), 319–423, uses for the Jacobian of a curve (not read; unverified).
