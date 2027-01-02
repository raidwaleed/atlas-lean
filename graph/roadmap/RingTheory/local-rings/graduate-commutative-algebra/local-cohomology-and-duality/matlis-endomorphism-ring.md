# Endomorphisms of the injective hull of the residue field

Let $(R, \mathfrak m, \kappa)$ be a Noetherian local ring and $E$ an
[injective hull](injective-hull.md) of $\kappa$. Then the ring $\operatorname{Hom}_R(E, E)$ is
canonically isomorphic to the $\mathfrak m$-adic completion $\widehat R = \varprojlim_n R/\mathfrak m^n$.

## Depends on

- [Injective hull of a module](injective-hull.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md), for local rings and the residue field
- [Adically complete modules](../../adic-and-derived-completion/adic-completion/adically-complete-module.md), for the limit $\varprojlim_n R/\mathfrak m^n$

## Proof depends on

- [The power torsion of the injective hull of the residue field](the-power-torsion-of-the-injective-hull-of-the-residue-field.md)

## Proof sketch

Write $E = \bigcup_{n\ge1} E_n$ with $E_n = \{x \in E : \mathfrak m^n x = 0\}$, the injective hull of
$\kappa$ over $R/\mathfrak m^n$. Over the Artinian ring $R/\mathfrak m^n$ every endomorphism of $E_n$ is
multiplication by a unique scalar, so $\operatorname{Hom}_R(E_n, E_n) = R/\mathfrak m^n$. These facts are
the power-torsion result listed above.

Every endomorphism of $E$ maps each $E_n$ into itself, and a compatible family of endomorphisms of the
$E_n$ glues to a unique endomorphism of their union $E$. Restriction from $E_{n+1}$ to $E_n$ reduces the
scalar modulo $\mathfrak m^n$. Hence

$$
\operatorname{Hom}_R(E, E) \cong \varprojlim_n \operatorname{Hom}_R(E_n, E_n) \cong \varprojlim_n R/\mathfrak m^n = \widehat R
$$

as rings.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), Lemmas 47.7.3 and
  47.7.5, <https://stacks.math.columbia.edu/tag/08Z1>.
