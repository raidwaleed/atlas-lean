# Maximal pro-$\ell$ abelian-by-central Galois quotient $\mathcal{G}_F^c$

Let $F$ be a field with a separable closure $F_s$, and let $\ell$ be a natural number. Let $G_F = \operatorname{Gal}(F_s / F)$ be the absolute Galois group of $F$, with the Krull topology, and let $\mathcal{G}_F$ be its quotient, with the quotient topology, by the intersection of all open normal subgroups whose index is a power $\ell^k$ with $k \ge 0$. Define the closed lower central series subgroups $\mathcal{G}_F^{(1)} = \mathcal{G}_F$, $\mathcal{G}_F^{(2)} = \overline{[\mathcal{G}_F, \mathcal{G}_F]}$, and $\mathcal{G}_F^{(3)} = \overline{[\mathcal{G}_F, \mathcal{G}_F^{(2)}]}$.

The *two-step quotient* of $F$ for $\ell$ is the topological group

$$\mathcal{G}_F^c = \mathcal{G}_F / \mathcal{G}_F^{(3)}$$

with the quotient topology. When $\ell$ is a prime, it is called the **maximal pro-$\ell$ abelian-by-central** (or **two-step nilpotent**) **Galois quotient**.

## Remarks

See [Commuting-liftable pairs in $\mathcal{G}_F^a$ and Milnor $K_2$ cup-product duality](commuting-liftable-pairs-and-cup-product-vanishing.md).

Convention for the pages that use this definition: $\ell$ is a prime with $\ell \neq \operatorname{char}(F)$ unless the page says otherwise. The definition itself does not need this.

The source's claims beyond the statement above; the definition is the quotient $\mathcal{G}_F^c$ alone, and these are facts about it. Let $\ell$ be a prime with $\ell \neq \operatorname{char}(F)$. Then $\mathcal{G}_F = G_F(\ell)$ is the maximal pro-$\ell$ quotient of $G_F$ (equivalently, $\operatorname{Gal}(F(\ell)/F)$ for the maximal pro-$\ell$ Galois extension $F(\ell)/F$).

1. The **maximal pro-$\ell$ abelian Galois quotient** is $\mathcal{G}_F^a = \mathcal{G}_F / \mathcal{G}_F^{(2)}$. When $\mu_{\ell^\infty} \subseteq F^\times$ (for instance, when $F$ contains an algebraically closed subfield $k$), [Kummer theory](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/kummer-theory.md) gives a canonical Pontryagin duality $\mathcal{G}_F^a \cong \operatorname{Hom}(F^\times, \mathbb{Z}_\ell(1))$.
2. The group $\mathcal{G}_F^c$ fits in the central extension

$$1 \longrightarrow \Delta_F \longrightarrow \mathcal{G}_F^c \longrightarrow \mathcal{G}_F^a \longrightarrow 1, \qquad \Delta_F = \mathcal{G}_F^{(2)} / \mathcal{G}_F^{(3)}.$$

Lifting elements of $\mathcal{G}_F^a$ to $\mathcal{G}_F^c$ and taking commutators yields a well-defined continuous alternating $\mathbb{Z}_\ell$-bilinear pairing $[\cdot, \cdot] : \mathcal{G}_F^a \times \mathcal{G}_F^a \to \Delta_F$.

## Sources

- Fedor A. Bogomolov, *On two conjectures in birational algebraic geometry*, in *Algebraic Geometry and Analytic Geometry* (Tokyo, 1990), ICM-90 Satellite Conference Proceedings, Springer, 1991, pp. 26–52 ([doi:10.1007/978-4-431-68172-4_2](https://doi.org/10.1007/978-4-431-68172-4_2)), Section 1, pp. 26–30.
- Fedor Bogomolov and Yuri Tschinkel, *Reconstruction of function fields*, Geometric and Functional Analysis 18 (2008), no. 2, 400–462 ([doi:10.1007/s00039-008-0665-8](https://doi.org/10.1007/s00039-008-0665-8)), Section 2, pp. 404–408.
- Florian Pop, *On the birational anabelian program initiated by Bogomolov I*, Inventiones Mathematicae 187 (2012), no. 3, 511–533 ([doi:10.1007/s00222-011-0331-x](https://doi.org/10.1007/s00222-011-0331-x)), Section 1, pp. 512–515.
