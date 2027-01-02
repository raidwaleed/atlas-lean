# Brauer group of a smooth connected complex projective variety

Let $X$ be a smooth connected projective variety over $\mathbb{C}$, and let $X(\mathbb{C})$ have the complex topology. Let $b_2$ be the rank of the finitely generated group $H^2(X(\mathbb{C}), \mathbb{Z})$. Let $\rho$ be the Picard number of $X$, that is, the rank of the image of the first Chern class $\operatorname{Pic}(X) \to H^2(X(\mathbb{C}), \mathbb{Z})$, and let $H^3(X(\mathbb{C}), \mathbb{Z})_{\mathrm{tors}}$ be the subgroup of the elements of finite order, which is a finite group.

Then the [cohomological Brauer group](../../../NumberTheory/arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/cohomological-brauer-group-of-a-scheme.md) $\operatorname{Br}(X) = H^2_{\mathrm{\acute{e}t}}(X, \mathbb{G}_m)$ is isomorphic, as an abstract group, to

$$
(\mathbb{Q}/\mathbb{Z})^{b_2 - \rho} \oplus H^3(X(\mathbb{C}), \mathbb{Z})_{\mathrm{tors}}.
$$

## Expansion

The group $\operatorname{Br}(X)$ is a torsion group, because it is contained in the Brauer group of the function field of $X$. The Kummer sequences for all $n \ge 1$ and the comparison of étale and singular cohomology with finite coefficients give an exact sequence

$$
0 \to \operatorname{Pic}(X) \otimes \mathbb{Q}/\mathbb{Z} \to H^2(X(\mathbb{C}), \mathbb{Q}/\mathbb{Z}) \to \operatorname{Br}(X) \to 0.
$$

By the exponential sequence, the kernel of the first Chern class is a quotient of the complex vector space $H^1(X(\mathbb{C}), \mathcal{O})$, so it is divisible, and the first group is isomorphic to $(\mathbb{Q}/\mathbb{Z})^{\rho}$. The group in the middle is an extension of $H^3(X(\mathbb{C}), \mathbb{Z})_{\mathrm{tors}}$ by the divisible group $H^2(X(\mathbb{C}), \mathbb{Z}) \otimes \mathbb{Q}/\mathbb{Z}$, which is isomorphic to $(\mathbb{Q}/\mathbb{Z})^{b_2}$ and contains the image of the first group. The quotient of these two divisible groups is isomorphic to $(\mathbb{Q}/\mathbb{Z})^{b_2 - \rho}$. So $\operatorname{Br}(X)$ is an extension of $H^3(X(\mathbb{C}), \mathbb{Z})_{\mathrm{tors}}$ by this divisible group, and the extension splits. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Grothendieck's article and in the book of Colliot-Thélène and Skorobogatov for the structure of the Brauer group of a smooth complex projective variety, compare the statement with them and give the places.

## Depends on

- [Cohomological and Azumaya Brauer groups of a scheme](../../../NumberTheory/arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/cohomological-brauer-group-of-a-scheme.md)
- [Exponential sheaf sequence and the first Chern class](../../hodge-theory/algebraic-cycles-and-lefschetz/exponential-sheaf-sequence-and-first-chern-class.md), for the first Chern class
- [Lefschetz $(1,1)$ theorem](../../hodge-theory/algebraic-cycles-and-lefschetz/lefschetz-one-one-theorem.md), for the Picard number

## Proof depends on

- [Restriction of Brauer classes on a regular integral Noetherian scheme to its function field](restriction-to-the-function-field.md)
- [The Kummer sequence is exact on the étale site](../../grothendieck-topologies/cyclic-etale-coverings/kummer-sequence-is-exact.md)
- [The first étale cohomology of the multiplicative group is the Picard group](../../grothendieck-topologies/cyclic-etale-coverings/etale-cohomology-of-the-multiplicative-group.md)
- [Exponential sheaf sequence and the first Chern class](../../hodge-theory/algebraic-cycles-and-lefschetz/exponential-sheaf-sequence-and-first-chern-class.md), for the kernel of the first Chern class

## Sources

- A. Grothendieck, *Le groupe de Brauer III: Exemples et compléments*, in *Dix exposés sur la cohomologie des schémas*, North-Holland, 1968 (not read; unverified).
- J.-L. Colliot-Thélène and A. N. Skorobogatov, *The Brauer–Grothendieck Group*, Ergebnisse der Mathematik und ihrer Grenzgebiete 71, Springer, 2021 (not read; unverified).
