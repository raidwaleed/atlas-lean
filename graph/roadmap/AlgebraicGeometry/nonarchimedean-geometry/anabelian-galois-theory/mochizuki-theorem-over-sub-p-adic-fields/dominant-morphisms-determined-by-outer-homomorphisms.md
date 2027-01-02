# A dominant morphism to a hyperbolic curve is determined by its outer homomorphism

Let $p$ be a prime, $k$ a [sub-$p$-adic field](embedding-witnesses-for-sub-p-adic-fields.md), $X$ a smooth geometrically connected
variety over $k$ and $Y$ a [hyperbolic curve](../hyperbolic-curves-and-isomorphism-conjecture.md) over $k$.

**Theorem.** The [natural map](outer-homomorphism-of-a-dominant-morphism.md)

$$\Phi^{(p)}_{X,Y} \colon \operatorname{Hom}_k^{\mathrm{dom}}(X, Y) \to \operatorname{Hom}^{\mathrm{open,out}}_{G_k}(\Pi_X, \Pi_Y^{(p)})$$

is injective: if $f, g \colon X \to Y$ are dominant $k$-morphisms and the homomorphisms
$\Pi_X \to \Pi_Y^{(p)}$ that they induce are conjugate by an element of $\Delta_Y^{(p)}$, then $f = g$.

This is the injectivity half of [Mochizuki's Hom-theorem](hom-theorem-for-smooth-varieties.md), and it uses no
$p$-adic Hodge theory.

## Depends on

- [Sub-$p$-adic field](embedding-witnesses-for-sub-p-adic-fields.md)
- [The open outer homomorphism of a dominant morphism to a hyperbolic curve](outer-homomorphism-of-a-dominant-morphism.md)
- [Hyperbolic curves and Grothendieck's anabelian Hom/Isom conjecture](../hyperbolic-curves-and-isomorphism-conjecture.md), for hyperbolic curves

## Proof depends on

- [Lifting two dominant morphisms to a covering of the target of genus at least two](reduction-to-a-target-of-genus-at-least-two.md),
  after embedding $\bar k$ into $\mathbb C$, which is possible as $k$ is a subfield of a finitely generated extension of $\mathbb{Q}_p$;
  equality of the lifts gives $f_{\mathbb C} = g_{\mathbb C}$, hence $f = g$
- [Universal property of the Jacobian](../../../algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/exists-unique-of-curve-comp.md)
  and [Multiplication by n as a Galois covering](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/multiplication-by-n-as-a-galois-covering.md),
  for the Abel–Jacobi map of $\overline{Y'}$: its map to the $p$-adic Tate module of the Jacobian factors through the abelianized maximal pro-$p$
  quotient, on which conjugate homomorphisms agree
- [Morphisms to an abelian variety with the same map to the Tate module agree when they agree at one point](morphisms-to-an-abelian-variety-with-the-same-tate-module-map.md),
  for the difference of the two composites with the Abel–Jacobi map, which is therefore constant
- [No nonzero translation of the Jacobian maps a curve of genus at least two to itself](translations-of-a-jacobian-preserving-the-curve.md),
  for that constant, as the two composites are dominant onto the image of $\overline{Y'}$

## Expansion

A good expansion checks the statement against the passage of the source given below, for the geometrically pro-$p$ quotient of the target and for
every field allowed here.

## Sources

- Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138
  (1999), 319–423 ([doi:10.1007/s002220050381](https://doi.org/10.1007/s002220050381)), Theorem 14.1, first paragraph of the proof (not read; unverified).
