# Extending a two-dimensional Galois representation to a larger completion

Let $E\subseteq K$ be number fields, with rings of integers $\mathcal O_E$ and $\mathcal O_K$.
Let $\lambda$ be a nonzero prime ideal of $\mathcal O_K$ above a rational prime $\ell$ and put
$\mu=\lambda\cap\mathcal O_E$, the prime of $E$ below $\lambda$ and above $\ell$.
Write $\iota:E_\mu\hookrightarrow K_\lambda$ for the continuous embedding of completions extending
$E\hookrightarrow K$. Both completions have their adic topologies.

Let $G=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ have the Krull topology and let
$\rho:G\to\mathrm{GL}_2(E_\mu)$ be a continuous semisimple representation. Then applying $\iota$
entrywise gives a continuous semisimple representation $\rho_K:G\to\mathrm{GL}_2(K_\lambda)$.
Here semisimple means that the representation is irreducible or is a direct sum of two invariant lines.

At every rational prime $p$ where $\rho$ is unramified, $\rho_K$ is unramified and the images of
arithmetic Frobenius satisfy

$$\operatorname{tr}(F_{\rho_K,p})=\iota\bigl(\operatorname{tr}(F_{\rho,p})\bigr),\qquad
\det(F_{\rho_K,p})=\iota\bigl(\det(F_{\rho,p})\bigr).$$

## Depends on

- [Finite places lying over a finite place](../../../discriminants-ramification/completions-of-number-fields-at-finite-places/places-of-a-number-field-extension-lying-over-a/places-over.md), for $\mu$ and $\lambda$
- [Valuation under the completion map](../../../discriminants-ramification/completions-of-number-fields-at-finite-places/valuation-formula-for-maps-between-finite-place/valuation-adic-completion-map.md), for the map $\iota$
- [Base change of a representation](../../../../../RepresentationTheory/representations-of-groups/absolutely-irreducible-representations/base-change.md)
- [Decomposition of a semisimple module into simple modules](../../../../../Algebra/modules/simple-and-semisimple-modules/decomposition.md)
- [Equivalence with modules over the group algebra](../../../../../RepresentationTheory/representations-of-groups/representations-as-modules-over-monoid-algebras/equivalence-with-the-module-category.md)
- [Galois representations and Frobenius polynomials](../image-of-galois-steps/equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md), for inertia and arithmetic Frobenius

## Proof depends on

- [The roots of an irreducible polynomial form one Galois orbit](../../../../../FieldTheory/galois-theory/finite-galois-extensions/solvability-by-radicals/cubic-and-quartic-galois-groups/transitivity-on-roots.md), for conjugate invariant lines

## Expansion

The remaining input is the splitting of an irreducible two-dimensional representation over a
characteristic-zero field into two invariant lines whenever it becomes reducible over an extension.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*,
  Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530
  ([doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277)), §3.1 and footnote (1), pp. 512–513, for the
  conventions on representations, inertia and Frobenius. The scalar-extension assertion is derived in the contributing change.
