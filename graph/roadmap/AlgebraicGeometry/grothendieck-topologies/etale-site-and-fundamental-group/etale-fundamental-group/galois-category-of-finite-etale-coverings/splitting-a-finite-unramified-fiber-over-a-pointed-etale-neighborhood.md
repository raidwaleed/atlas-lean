# Splitting a finite unramified fiber over a pointed étale neighborhood

Let $f:Y\to X$ be a finite unramified morphism of schemes and $x\in X$. Here unramified means locally of finite type and formally unramified. Write $k=\kappa(x)$ for the residue field and $Y_x=Y\times_X\operatorname{Spec}k$ for the scheme-theoretic fiber.

There is a finite separable extension $E/k$ that splits $Y_x$, meaning that for some integer $n\ge 0$ there is an isomorphism of $E$-schemes

$$
Y_x\times_{\operatorname{Spec}k}\operatorname{Spec}E
\ \cong\ \coprod_{i=1}^n\operatorname{Spec}E.
$$

For every such $E/k$, there is an étale morphism $U\to X$ with $U$ affine and a point $u\in U$ over $x$ such that $\kappa(u)\cong E$ as extensions of $k$. The fiber of $Y\times_X U\to U$ at $u$ is a disjoint union of $n$ copies of $\operatorname{Spec}\kappa(u)$.

The point $u$ marks the neighborhood. Its residue field need not equal $k$, and $Y_x$ need not have a $k$-rational point. If $Y_x$ is empty, $n=0$ and any finite separable extension of $k$ is allowed.

## Depends on

- [Finiteness and local finite type](../../../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/finiteness-from-integrality-and-local-finite-typ/statement.md)
- [The affine test for formal unramifiedness](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/formally-unramified-morphisms/the-affine-test-for-formal-unramifiedness.md)
- [Étale morphisms of schemes](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)
- [The residue field of a scheme at a point](../../../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/the-residue-field-of-a-scheme-at-a-point/statement.md)
- [Separable field extension](../../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)

## Proof depends on

- [Étaleness by flatness, formal unramifiedness and local finite presentation](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphisms/etale-iff-flat-and-formally-unramified.md)
- [The algebra of a finite étale scheme over a separably closed field](../../../../group-schemes/constant-group-schemes/finite-etale-sections-equiv-pi.md)
- [The primitive element theorem](../../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/primitive-element-theorem.md)
- [Standard étale algebras are étale](../../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/standard-etale-algebras-are-etale.md)

## Sources

- The result is derived here. The linked pages supply the conventions for scheme maps.
  For the criterion for étaleness, see the mathlib Community, *mathlib4*, revision
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified`
  in `Mathlib/AlgebraicGeometry/Morphisms/Etale.lean`, lines 134–137.
- Locator inherited from the splitting theorem:
  The Stacks Project, <https://stacks.math.columbia.edu>, revision
  `a04446e57ec1fbc252a871afcec7752fb2807b14`, Lemma 41.17.3 (Tag 04HJ) (not read; unverified).
