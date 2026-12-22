# Local pairings of a Galois module and its dual over a number field

Let $F$ be a number field with absolute Galois group $G_F$, let $A$ be a discrete $G_F$-module that is finitely generated as an abelian group, and let $A'=\operatorname{Hom}(A,\bar F^\times)$. Use the local groups $H^1(F_v,A)$ and $H^1(F_v,A')$, their unramified subgroups, the restricted product $P^1(A')$ and the localization maps of the page on [Galois groups with restricted ramification](galois-groups-with-restricted-ramification.md), for the set of all places of $F$. For a place $v$, $a\in H^1(F_v,A)$ and $c\in H^1(F_v,A')$ put

$$
\langle a,c\rangle_v=\operatorname{inv}_v(a\smile c)\in\mathbb Q/\mathbb Z,
$$

where the [cup product](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/cup-products-properties/pairings.md) is formed with the evaluation $A\times\operatorname{Hom}(A,\bar F_v^\times)\to\bar F_v^\times$ and $\operatorname{inv}_v$ is the [local invariant](../../../arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md).

1. If $v$ is finite, $A$ is unramified at $v$, and $a$ and $c$ are both unramified, then $\langle a,c\rangle_v=0$.
2. If $a\in H^1(F,A)$ and $(c_v)\in P^1(A')$, then $\langle a_v,c_v\rangle_v=0$ for all but finitely many places $v$.
3. If $a\in H^1(F,A)$ and $c\in H^1(F,A')$, then $\sum_v\langle a_v,c_v\rangle_v=0$.

So the image of $H^1(F,A')$ in $P^1(A')$ is orthogonal to $H^1(F,A)$ under the sum of the local pairings.

## Depends on

- [Galois groups with restricted ramification and their modules](galois-groups-with-restricted-ramification.md)
- [Cup products for profinite groups](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/cup-products-properties/pairings.md)
- [Discrete Hom module for the evaluation pairing](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/cup-products-properties/hom-module.md)
- [Brauer–Hasse–Noether exact sequence](../../../arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md), for the local invariants

## Proof depends on

- [Tate cohomology and norms of units in an unramified extension](../../../p-adic-numbers/class-field-theory-of-local-fields/unramified-unit-cohomology.md), for item 1
- [Cohomology as a direct limit over finite quotients](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-as-a-direct-limit-over-finite-quotients.md), for item 1
- [Inflation, restriction and conjugation](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/inflation-restriction-and-conjugation.md)
- [Brauer–Hasse–Noether exact sequence](../../../arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md), for the reciprocity law in item 3

## Related results

- [Poitou–Tate exact sequence](poitou-tate-exact-sequence.md), where for finite $A$ the orthogonal families are exactly the localizations

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
