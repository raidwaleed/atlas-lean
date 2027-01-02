# Torsors and the truncated cohomology of the multiplicative group

Let $K$ be a number field with algebraic closure $\bar K$, $p:X\to\operatorname{Spec}K$ smooth, proper and geometrically integral, and $\bar X=X\times_K\bar K$. Work in the derived category $D(K)$ of étale sheaves on $\operatorname{Spec}K$, that is, of discrete modules under $\operatorname{Gal}(\bar K/K)$, and put

$$
C=\tau_{\le1}Rp_*\mathbb G_m ,\qquad H^0(C)=\bar K^\times,\qquad H^1(C)=\operatorname{Pic}(\bar X).
$$

Let $\pi:C[1]\to\operatorname{Pic}(\bar X)$ be the projection onto the top cohomology.

1. The map $H^2(K,C)\to H^2(X,\mathbb G_m)$ is injective with image $\operatorname{Br}_1(X)$. So $\pi$ induces a homomorphism $r:\operatorname{Br}_1(X)=H^1(K,C[1])\to H^1(K,\operatorname{Pic}(\bar X))$.
2. Let $f:Y\to X$ be a torsor under a $K$-group $S$ of multiplicative type. Let $\mathrm{ev}:p^*\widehat S\otimes^LS\to p^*\widehat S\otimes S\to\mathbb G_m$ be the canonical map to the ordinary tensor product, followed by the evaluation of characters; $\widehat S$ need not be flat. The class $[Y]\in H^1(X,S)$ and $\mathrm{ev}$ define a morphism $y_f:\widehat S\to C[1]$ in $D(K)$, and $\pi\circ y_f$ is the [type](torsor-character-type.md) $\lambda_f:\widehat S\to\operatorname{Pic}(\bar X)$.
3. For $a\in H^1(K,\widehat S)=\operatorname{Hom}_{D(K)}(\mathbb Z,\widehat S[1])$ the étale cup product $p^*a\smile[Y]\in H^2(X,\mathbb G_m)$, with the character class first, is the image of $y_f[1]\circ a\in H^2(K,C)$.

In item 3 the cup product is the composite $\mathbb Z\to p^*\widehat S[1]\otimes^LS[1]\to\mathbb G_m[2]$ of $p^*a\otimes[Y]$ with $\mathrm{ev}[2]$, for the usual sign rule in tensor products of complexes: shifting the first factor introduces no sign.

## Depends on

- [The type of a torsor under a group of multiplicative type](torsor-character-type.md)
- [The cohomological Brauer group and its algebraic subgroup](../hasse-principle-and-brauer-groups/cohomological-brauer-group-of-a-scheme.md)
- [The Picard group as first étale cohomology of the multiplicative group](../../../../AlgebraicGeometry/grothendieck-topologies/cyclic-etale-coverings/etale-cohomology-of-the-multiplicative-group.md)

## Proof depends on

- [Torsors and first cohomology](../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/torsors-and-first-cohomology.md)
- [Global sections of a proper, geometrically reduced and geometrically connected scheme over a field](../../../../AlgebraicGeometry/schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-schemes-over-a-field/constant-global-sections-over-a-field.md), for $H^0(C)=\bar K^\times$
- [Pullback of étale cohomology along a morphism of schemes](../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/pullback-of-etale-cohomology.md), for $p^*a$ and the restriction to $\bar X$
- [The exact inverse image on small étale sites](../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/exact-inverse-image-on-small-etale-sites.md) and [Adjunction of derived functors](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/total-derived-functors/adjunction-of-derived-functors/statement.md), for the adjunction of $p^{-1}$ and $Rp_*$
- [The data and axioms of a t-structure](../../../../CategoryTheory/triangulated-categories/aisles-coaisles-and-t-structures/the-data-and-axioms-of-a-t-structure.md) and [The two degree bounds of the canonical t-structure](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/the-canonical-t-structure-on-the-derived-categor/the-two-degree-bounds-of-the-canonical-t-structu.md), for the factorization through $C[1]$

## Expansion

The statement and its proof are derived here. One standard fact that the proof uses still needs a page: for the finite extensions $L$ of $K$ in $\bar K$, the group $H^i(\bar X,\mathbb G_m)$ is the filtered colimit of the groups $H^i(X_L,\mathbb G_m)$.

## Sources

The statement in this form and its proof are derived here.
