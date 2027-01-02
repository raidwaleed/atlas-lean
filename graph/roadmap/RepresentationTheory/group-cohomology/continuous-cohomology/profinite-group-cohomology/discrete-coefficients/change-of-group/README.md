# Change of the group

The maps of [cohomology](../cohomology-with-discrete-coefficients.md) of profinite groups with discrete coefficients
under a change of the group, following Neukirch–Schmidt–Wingberg, Chapter I, §5 and §6. A compatible pair
$\varphi \colon G' \to G$, $f \colon A \to A'$ induces $H^n(G, A) \to H^n(G', A')$
([Cohomology commutes with direct limits](../cohomology-commutes-with-direct-limits.md) states it); its cases are the
conjugation $\sigma_*$, inflation $\inf \colon H^n(G/H, A^H) \to H^n(G, A)$ for a closed normal subgroup $H$ and
restriction $\operatorname{res} \colon H^n(G, A) \to H^n(H, A)$ for a closed subgroup $H$, and there is a
corestriction $\operatorname{cor} \colon H^n(U, A) \to H^n(G, A)$ for an open subgroup $U$. The pages state their
properties, the action of $G/H$ on $H^n(H, A)$ for $H$ normal, and the transgression. For compatibility with cup
products, see [Change of group and the projection formula](../../continuous-cochain-cohomology/cup-products-properties/change-of-group.md).

The first pages state restriction and corestriction for a subgroup of finite index of an abstract group, on Mathlib's
group cohomology `groupCohomology`, and their extension to Tate cohomology of a finite group: these give the
annihilation by the order of a finite group of its Tate cohomology in every degree and of its ordinary cohomology in
positive degrees. Mathlib's `groupCohomology.map` is the map induced by a
compatible pair, `groupCohomology.resNatTrans` and `groupCohomology.infNatTrans` are restriction and inflation,
`groupCohomology.coindIso` is Shapiro's lemma for coinduction, and `groupCohomology.H1InfRes_exact` is the exactness of
inflation and restriction in degree one.

## Subgroups of finite index of abstract groups

- [Restriction through Shapiro's lemma](restriction-through-shapiro-s-lemma.md)
- [Corestriction for subgroups of finite index](corestriction-for-subgroups-of-finite-index.md)

[Corestriction after restriction is multiplication by the index](../../../../group-homology-and-cohomology/map-subtype-comp-cor.md): for a subgroup $H$ of
finite index $(G : H)$, every $k$-linear representation $A$ of $G$ and every $n \ge 0$,

$$
\operatorname{cor}^H_G \circ \operatorname{res}^G_H = (G : H) \cdot \mathrm{id} \colon H^n(G, A) \longrightarrow H^n(G, A).
$$

The proof combines three pages. By [restriction through Shapiro's lemma](restriction-through-shapiro-s-lemma.md),
$\operatorname{res}^G_H$ is the map induced by the unit $\iota_A$ followed by Shapiro's isomorphism. By its definition,
the [corestriction](corestriction-for-subgroups-of-finite-index.md) is the inverse of this isomorphism followed by the
map induced by the norm $\nu_A$. So $\operatorname{cor} \circ \operatorname{res}$ is the map induced by
$\nu_A \circ \iota_A$ (`groupCohomology.map_comp`).
[The coinduction unit followed by the norm is multiplication by the index](../../../../group-homology-and-cohomology/unit-followed-by-norm-is-the-index.md),
$\nu_A \circ \iota_A = (G : H)$, and this induces multiplication by $(G : H)$ on cohomology, since the induced maps are
additive in the morphism.

In particular, if $G$ is finite of order $m$, then $m\, H^n(G, A) = 0$ for every $n \ge 1$, since $H^n$ of the trivial
group vanishes in positive degrees
([Multiplication by the order kills positive-degree cohomology](../../../../group-homology-and-cohomology/card-smul-eq-zero.md)).

## Tate cohomology of finite groups

- [Shapiro's lemma for Tate cohomology](shapiro-s-lemma-for-tate-cohomology.md)
- [Restriction and corestriction on Tate cohomology](restriction-and-corestriction-on-tate-cohomology.md)
- [Corestriction after restriction on Tate cohomology](corestriction-after-restriction-on-tate-cohomology.md)

## Profinite groups

- [Inflation, restriction and conjugation](inflation-restriction-and-conjugation.md)
- [Corestriction for open subgroups](corestriction.md)
- [Restriction through Shapiro's lemma for profinite groups](restriction-through-shapiro-s-lemma-for-profinite-groups.md)
- [The cochain formula for corestriction](cochain-formula-for-corestriction.md)
- [Corestriction after restriction](corestriction-after-restriction.md)
- [Transitivity of inflation, restriction and corestriction](transitivity-of-inflation-restriction-and-corestriction.md)
- [Functoriality and the connecting homomorphisms](functoriality-and-connecting-homomorphisms.md)
- [Conjugation commutes with inflation, restriction and corestriction](conjugation-commutes-with-inflation-restriction-and-corestriction.md)
- [Inflation commutes with restriction and corestriction](inflation-commutes-with-restriction-and-corestriction.md)
- [The double coset formula](double-coset-formula.md)
- [Restriction after corestriction](restriction-after-corestriction.md)
- [The action of the quotient on the cohomology of a normal subgroup](action-of-the-quotient-on-the-cohomology-of-a-normal-subgroup.md)
- [The transgression](transgression.md)
- [Change of the group for continuous cochain cohomology](change-of-group-for-continuous-cochain-cohomology.md)

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter I, §5, pp. 45–51, Propositions
  (1.5.2)–(1.5.6) and Corollary (1.5.7), its first formula on p. 51; Chapter I, §6, Propositions (1.6.3)–(1.6.6),
  pp. 61–66; Chapter II, §7, p. 138.
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Chapter II, Example 1.29, Proposition 1.30 with its proof and Corollary 1.31, p. 70; Chapter II, §3, the extension of
  restriction and corestriction to Tate cohomology, p. 79.
