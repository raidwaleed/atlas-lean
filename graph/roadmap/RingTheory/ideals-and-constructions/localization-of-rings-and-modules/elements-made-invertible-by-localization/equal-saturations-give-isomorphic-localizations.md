# Localizations of a commutative ring at multiplicative subsets with the same saturation are uniquely isomorphic as algebras over that ring

Let $R$ be a commutative ring with identity, and let $S$ and $T$ be subsets of $R$ that contain $1$ and are closed under multiplication. Write $\operatorname{Sat}(S)$ for the set of all elements of $R$ that divide some element of $S$, and likewise for $T$. Let $A$ and $B$ be localizations of $R$ at $S$ and at $T$, that is, commutative $R$-algebras that are isomorphic, as $R$-algebras, to $S^{-1}R$ and to $T^{-1}R$, respectively.

If $\operatorname{Sat}(S) = \operatorname{Sat}(T)$, then there is exactly one homomorphism of $R$-algebras $A \to B$, and it is an isomorphism.

## Remarks

[A common localization map determines the saturated denominators](recovering-saturation-from-the-localization-map.md) states a converse: if one $R$-algebra is a localization at $S$ and at $T$, then $\operatorname{Sat}(S) = \operatorname{Sat}(T)$.

## Expansion

Every $s \in S$ lies in $\operatorname{Sat}(T)$, so it divides an element of $T$ and its image in $B$ is a unit. The universal property of $A$ gives exactly one homomorphism of $R$-algebras $A \to B$. By symmetry there is exactly one $B \to A$, and the two compositions are the identity maps, because $A$ and $B$ each have exactly one endomorphism as an $R$-algebra. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Altman and Kleiman's book for the comparison of localizations at a multiplicative subset and at its saturation, compare the statement with it and give the place.

## Depends on

- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md), for the module $R$

## Proof depends on

- [Elements made invertible by localization](elements-made-invertible-by-localization.md)
- [Lifting a homomorphism through a localization](../lift-from-localization.md)
- [Homomorphisms out of a localization are determined on the base](../ring-hom-ext.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013 (not read; unverified).
