# Unitary representations and star representations of the group algebra

Let $G$ be a locally compact Hausdorff [topological group](../../../../Topology/topological-groups/topological-group.md) with a left [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) $dx$ that is regular: outer regular on Borel sets and inner regular on open sets. Let $\Delta : G \to (0, \infty)$ be its [modular function](../../../../MeasureTheory/haar-measure/modular-character.md), with the convention

$$\int_G f(xg) \, dx = \Delta(g) \int_G f(x) \, dx$$

for continuous functions $f$ with compact support and $g \in G$. The space $L^1(G)$ of integrable complex functions is a Banach algebra with an isometric involution for

$$(f_1 * f_2)(x) = \int_G f_1(y) f_2(y^{-1} x) \, dy, \qquad f^*(x) = \Delta(x) \, \overline{f(x^{-1})}.$$

Let $H$ be a complex Hilbert space, with an inner product $\langle \cdot, \cdot \rangle$ that is linear in its first argument, and let $B(H)$ be the algebra of bounded operators on it.

- A *unitary representation* of $G$ on $H$ is a homomorphism $\pi$ from $G$ to the group of unitary operators on $H$ such that $x \mapsto \pi(x)v$ is continuous for every $v \in H$.
- A *star representation* of $L^1(G)$ on $H$ is a homomorphism of complex algebras $\rho : L^1(G) \to B(H)$ with $\rho(f^*) = \rho(f)^*$ for all $f$. It is *nondegenerate* if the vectors $\rho(f)v$ with $f \in L^1(G)$ and $v \in H$ span a dense subspace of $H$.

For a unitary representation $\pi$ of $G$ on $H$ and $f \in L^1(G)$ there is exactly one operator $\tilde\pi(f) \in B(H)$ with

$$\langle \tilde\pi(f) v, w \rangle = \int_G f(x) \, \langle \pi(x) v, w \rangle \, dx \qquad \text{for all } v, w \in H,$$

and $\tilde\pi$ is a nondegenerate star representation of $L^1(G)$ on $H$. The map $\pi \mapsto \tilde\pi$ is a bijection from the set of unitary representations of $G$ on $H$ to the set of nondegenerate star representations of $L^1(G)$ on $H$. Moreover, a closed subspace of $H$ is mapped into itself by all operators $\pi(x)$ with $x \in G$ if and only if it is mapped into itself by all operators $\tilde\pi(f)$ with $f \in L^1(G)$.

## Expansion

For $g \in G$ let $(L_g f)(x) = f(g^{-1}x)$. Then $\pi(g)\tilde\pi(f) = \tilde\pi(L_g f)$. For nonnegative functions $e$ with integral $1$ that vanish outside smaller and smaller neighbourhoods of the identity, $\tilde\pi(e)v$ tends to $v$; this shows that $\tilde\pi$ is nondegenerate. Conversely, let $\rho$ be a nondegenerate star representation. Every star representation of $L^1(G)$ satisfies $\|\rho(f)\| \le \|f\|_1$. Since $(L_g h)^* * (L_g f) = h^* * f$, the rule $\rho(f)v \mapsto \rho(L_g f)v$ defines an isometry on the span of the vectors $\rho(f)v$, and it extends to a unitary operator $\pi(g)$ on $H$. These operators form a unitary representation, because $g \mapsto L_g f$ is continuous into $L^1(G)$. The relation $\int_G f(g) \, L_g h \, dg = f * h$ gives $\tilde\pi = \rho$, and the first relation shows that no other unitary representation has this property. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Folland's book for the correspondence between unitary representations of a locally compact group and nondegenerate star representations of its group algebra, compare the statement and the convention for the modular function with it and give the place.

## Depends on

- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Modular function of a locally compact group](../../../../MeasureTheory/haar-measure/modular-character.md)
- [Strongly Continuous Unitary Representation](../../../../Analysis/operator-algebras/c-star-dynamical-systems/covariant-representation/strongly-continuous-unitary-representati.md)

## Proof depends on

- [Modular Character Continuity](../../../../MeasureTheory/haar-measure/continuous-modular-character.md)

## Related topics

- [Integrated star-algebra homomorphism for a left Haar measure](../../covariant-representations-and-haar-crossed-produ/haar-integrated-hom.md)

## Sources

- G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 1995 (not read; unverified).
- J. Dixmier, *C\*-Algebras*, North-Holland, 1977 (not read; unverified).
