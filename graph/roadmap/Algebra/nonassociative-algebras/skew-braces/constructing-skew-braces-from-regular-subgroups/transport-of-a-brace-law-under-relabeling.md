# Transport of a brace law under a fixed relabeling

Let $(A,\cdot)$ be any group with identity $1$, written by juxtaposition. Let $\circ$ be a second group law on $A$ satisfying the skew left brace identity $a\circ(bc)=(a\circ b)a^{-1}(a\circ c)$. Fix $\varphi\in\operatorname{Aut}(A,\cdot)$. Define the transported product by

$$
u\star v=\varphi\bigl(\varphi^{-1}(u)\circ\varphi^{-1}(v)\bigr).
$$

Then $\star$ is a skew left brace law on the same fixed group. For a second law $\diamond$ write $\lambda_a^\diamond(b)=a^{-1}(a\diamond b)$, with inverse in the fixed group, and $H_\diamond=\{(\lambda_a^\diamond,a):a\in A\}$. Use the holomorph convention $(f,a)(g,b)=(fg,a f(b))$, where $fg$ applies $g$ first. For every $a\in A$,

$$
(\varphi,1)(\lambda_a^\circ,a)(\varphi,1)^{-1}
=(\varphi\lambda_a^\circ\varphi^{-1},\varphi(a))
=(\lambda_{\varphi(a)}^\star,\varphi(a)).
$$

In particular the same $\varphi$ transports the law and conjugates $H_\circ$ onto $H_\star$. The formula identifies individual pairs, not just their orbits.

## Depends on

- [The regular subgroup of a skew left brace](regular-subgroup-of-a-skew-brace.md)
- [Skew brace](../is-skew-brace.md)
- [Automorphism group](../../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)
- [Conjugate of a subgroup](../../../../GroupTheory/permutation-groups/finite-permutation-groups/intersections-of-conjugate-soluble-subgroups/conjugate-subgroup.md)
- [Holomorph of a group](../../../../GroupTheory/automorphisms/automorphism-groups/elementary-examples-and-holomorphs/holomorph-of-a-group.md)

## Proof depends on

- [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md), for computing conjugation in the pair coordinates.

## Expansion

Check the source for the order of the holomorph coordinates. Separate transport of the second law from evaluation of its automorphism at a given element.

## Sources

- L. Guarnieri and L. Vendramin, *Skew braces and the Yang–Baxter equation*, Mathematics of Computation 86 (2017), 2519–2534, DOI 10.1090/mcom/3161. The transport calculation is in the contributing change.
