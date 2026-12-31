# Lifting two dominant morphisms to a covering of the target of genus at least two

Let $k$ be a field of characteristic $0$ with algebraic closure $\bar k$ and an embedding $\bar k \hookrightarrow \mathbb C$, let $p$ be a prime,
$X$ a smooth geometrically connected variety over $k$ and $Y$ a [hyperbolic curve](../hyperbolic-curves-and-isomorphism-conjecture.md) over $k$.
Use the notation $\Pi_X$, $\Pi_Y^{(p)}$, $\Delta_Y^{(p)}$ of
[The open outer homomorphism of a dominant morphism to a hyperbolic curve](outer-homomorphism-of-a-dominant-morphism.md) and
[Geometrically pro-$p$ étale fundamental group](geometrically-pro-p-fundamental-group.md).

**Theorem.** Let $f, g \colon X \to Y$ be dominant $k$-morphisms whose homomorphisms $\Pi_X \to \Pi_Y^{(p)}$ are conjugate by an element
of $\Delta_Y^{(p)}$. Then there are

- a connected finite étale covering $u \colon X' \to X_{\mathbb C}$;
- a connected finite étale Galois covering $v \colon Y' \to Y_{\mathbb C}$ whose degree is a power of $p$ and whose smooth
  compactification $\overline{Y'}$ has genus at least $2$;
- dominant morphisms $f', g' \colon X' \to Y'$ with $v \circ f' = f_{\mathbb C} \circ u$ and $v \circ g' = g_{\mathbb C} \circ u$,

such that the homomorphisms $\pi_1^{\mathrm{\acute{e}t}}(X') \to \pi_1^{\mathrm{\acute{e}t}}(Y')^{(p)}$ to the maximal pro-$p$ quotient induced by
$f'$ and $g'$ are conjugate by an element of $\pi_1^{\mathrm{\acute{e}t}}(Y')^{(p)}$.

## Depends on

- [Hyperbolic curves and Grothendieck's anabelian Hom/Isom conjecture](../hyperbolic-curves-and-isomorphism-conjecture.md), for hyperbolic curves
- [The open outer homomorphism of a dominant morphism to a hyperbolic curve](outer-homomorphism-of-a-dominant-morphism.md)
- [Geometrically pro-$p$ étale fundamental group](geometrically-pro-p-fundamental-group.md)

## Proof depends on

- [Étale fundamental group of a curve over an algebraically closed field of characteristic zero](fundamental-group-of-a-curve-in-characteristic-zero.md),
  for the structure of $\Delta_Y^{(p)}$, the inertia generators at the punctures and the invariance of $\Delta_Y$ under the extension
  $\bar k \subset \mathbb C$
- [Riemann–Hurwitz for curves in characteristic zero](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/riemann-hurwitz-in-characteristic-zero.md), for the genus of $\overline{Y'}$
- [Homotopy exact sequence for the étale fundamental group](../homotopy-exact-sequence-for-etale-fundamental-group.md), for the restriction of the
  conjugate homomorphisms to the geometric fundamental groups

## Expansion

A good expansion separates the existence of an open normal subgroup of $\Delta_Y^{(p)}$ of $p$-power index whose covering has compactification
of genus at least $2$ from the lifting of the two morphisms, and adds a page for the identification of an open normal subgroup of $p$-power index of
a maximal pro-$p$ quotient with the maximal pro-$p$ quotient of the corresponding subgroup.

## Sources

- The statement in this form and its proof are derived here. It is the reduction in the first paragraph of the proof of Theorem 14.1 of
  Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138 (1999), 319–423 (not read; unverified).
