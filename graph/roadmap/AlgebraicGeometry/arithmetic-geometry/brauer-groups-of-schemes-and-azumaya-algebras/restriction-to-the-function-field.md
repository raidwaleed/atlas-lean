# Restriction of Brauer classes on a regular integral Noetherian scheme to its function field

Let $X$ be an integral Noetherian scheme all of whose local rings are regular, and let $K$ be its function field. For a scheme $Y$ let $\operatorname{Br}(Y) = H^2_{\mathrm{\acute{e}t}}(Y, \mathbb{G}_m)$ be its [cohomological Brauer group](../../../NumberTheory/arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/cohomological-brauer-group-of-a-scheme.md), and write $\operatorname{Br}(K)$ for $\operatorname{Br}(\operatorname{Spec} K)$.

Then the homomorphism $\operatorname{Br}(X) \to \operatorname{Br}(K)$ given by the inverse image along the inclusion $\operatorname{Spec} K \to X$ of the generic point is injective.

## Expansion

Let $j \colon \operatorname{Spec} K \to X$ be the inclusion of the generic point and, for a point $x$ of codimension $1$, let $i_x \colon \operatorname{Spec} \kappa(x) \to X$ be the canonical morphism. Every scheme that is étale over $X$ has regular local rings, and these are unique factorization domains. So the valuations at the points of codimension $1$ give an exact sequence of étale sheaves

$$
0 \to \mathbb{G}_m \to j_* \mathbb{G}_m \to \bigoplus_x (i_x)_* \mathbb{Z} \to 0
$$

on $X$. The group $H^1(X, (i_x)_* \mathbb{Z})$ is contained in $H^1(\operatorname{Spec} \kappa(x), \mathbb{Z})$, which is zero because a profinite group has no nonzero continuous homomorphism to $\mathbb{Z}$. As $X$ is Noetherian, cohomology commutes with the direct sum, so $\operatorname{Br}(X)$ is contained in $H^2(X, j_* \mathbb{G}_m)$. By Hilbert's Theorem 90 the sheaf $R^1 j_* \mathbb{G}_m$ is zero, so $H^2(X, j_* \mathbb{G}_m)$ is contained in $\operatorname{Br}(K)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Grothendieck's article and in the book of Colliot-Thélène and Skorobogatov for the injectivity of the restriction to the generic point, compare the statement with them and give the places.

## Depends on

- [Cohomological and Azumaya Brauer groups of a scheme](../../../NumberTheory/arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/cohomological-brauer-group-of-a-scheme.md)
- [Regular local ring](../../../RingTheory/local-rings/regular-local-rings/regular-local-ring.md)

## Proof depends on

- [A regular local ring is a unique factorization domain](../../../RingTheory/local-rings/regular-local-rings/regular-local-ufd.md)
- [The first étale cohomology of the multiplicative group is the Picard group](../../grothendieck-topologies/cyclic-etale-coverings/etale-cohomology-of-the-multiplicative-group.md), for Hilbert's Theorem 90

## Related topics

- [Unramified Brauer group and birational invariance](../../../NumberTheory/arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/unramified-brauer-group-and-birational-invariance.md)

## Sources

- A. Grothendieck, *Le groupe de Brauer II: Théorie cohomologique*, in *Dix exposés sur la cohomologie des schémas*, North-Holland, 1968 (not read; unverified).
- J.-L. Colliot-Thélène and A. N. Skorobogatov, *The Brauer–Grothendieck Group*, Ergebnisse der Mathematik und ihrer Grenzgebiete 71, Springer, 2021 (not read; unverified).
