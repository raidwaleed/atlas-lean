# Brace laws on a fixed group up to isomorphism

Keep the group $(A,\cdot)$ fixed. Consider all second group laws $\circ$ on that same set for which $(A,\cdot,\circ)$ is a skew left brace. Sending the law to the subgroup

$$H_\circ=\{(\lambda_a,a):a\in A\},\qquad \lambda_a(b)=a^{-1}(a\circ b),$$

is a bijection from these laws to the regular subgroups of $\operatorname{Hol}(A,\cdot)$. Here a pair $(f,a)$ acts by $x\mapsto a f(x)$, and regular means that for each $x$ just one subgroup element sends $x$ to the identity. This bijection is between actual laws and actual subgroups, before identifying any of them.

For two laws $\circ$ and $\star$, an isomorphism of the braces must preserve both laws of each brace: it is an automorphism $\varphi$ of the fixed group satisfying $\varphi(a\circ b)=\varphi(a)\star\varphi(b)$ for all $a,b$. The braces are isomorphic if and only if their corresponding subgroups are conjugate by the embedded automorphism group. Explicitly, there must exist $\varphi\in\operatorname{Aut}(A,\cdot)$ such that

$$H_\star=(\varphi,1)\,H_\circ\,(\varphi,1)^{-1}.$$

Thus the isomorphism classes correspond to the orbits under this conjugation action.

## Depends on

- [The regular subgroup of a skew left brace](regular-subgroup-of-a-skew-brace.md), for the subgroup associated to a law and the action defining regularity.
- [The skew left brace induced by a regular subgroup](skew-brace-from-a-regular-subgroup.md), for the law associated to a subgroup.
- [Skew brace](../is-skew-brace.md), for the identity relating the two group operations.
- [Automorphism group](../../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md), for relabelings preserving the fixed group law.
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), applied to both operations.
- [Conjugate of a subgroup](../../../../GroupTheory/permutation-groups/finite-permutation-groups/intersections-of-conjugate-soluble-subgroups/conjugate-subgroup.md), inside the holomorph, using conjugators $(\varphi,1)$.
- [Holomorph of a group](../../../../GroupTheory/automorphisms/automorphism-groups/elementary-examples-and-holomorphs/holomorph-of-a-group.md), the group whose regular subgroups correspond to the laws.
- [Action of a monoid or a group on a set](../../../../GroupTheory/permutation-groups/group-actions/group-action.md), for the action of the holomorph that defines regularity and for the conjugation action.
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md), for the orbits of the conjugation action that match the isomorphism classes.
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md), for the regular subgroups of the holomorph.
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md), for the correspondence between laws and regular subgroups.
- [Group](../../../../GroupTheory/group-basics/group.md), for the fixed group and the second group laws on it.

## Proof depends on

- [The regular subgroup of a skew left brace](regular-subgroup-of-a-skew-brace.md), for the graph pairs of the given law.
- [The second projection of a regular subgroup of the holomorph](second-projection.md), for uniqueness of the pair over each element.
- [The skew left brace induced by a regular subgroup](skew-brace-from-a-regular-subgroup.md), for recovering the product from those pairs.
- [Transport of a brace law under a fixed relabeling](transport-of-a-brace-law-under-relabeling.md): the conjugation formula for each specified relabeling.

## Expansion

First check the two inverse constructions on actual laws and regular subgroups. Then use transport by a fixed automorphism to pass to the orbit statement. Check the source for the convention on regularity and the subgroup of allowed conjugators.

## Sources

- L. Guarnieri and L. Vendramin, [*Skew braces and the Yang–Baxter equation*](https://doi.org/10.1090/mcom/3161), *Mathematics of Computation* **86** (2017), no. 307, 2519–2534. Locators in the authors’ [arXiv:1511.03171v3](https://arxiv.org/pdf/1511.03171v3): Definitions 1.1–1.2, p. 3; Lemma 4.1 and Theorem 4.2, p. 9; Proposition 4.3 and its proof, p. 10.
