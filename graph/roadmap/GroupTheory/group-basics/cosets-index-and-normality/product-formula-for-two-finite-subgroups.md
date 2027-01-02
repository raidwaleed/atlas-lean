# Product formula for two finite subgroups

Let $H$ and $K$ be finite [subgroups](../subgroup.md) of a [group](../group.md) $G$, which may be infinite, and let $HK = \{hk : h \in H, \ k \in K\}$. Then the set $HK$ is finite, and

$$|HK| \cdot |H \cap K| = |H| \cdot |K|.$$

The set $HK$ is not assumed to be a subgroup of $G$.

## Expansion

Consider the surjective map $H \times K \to HK$ that sends $(h, k)$ to $hk$. If $hk = h_1 k_1$ with $h, h_1 \in H$ and $k, k_1 \in K$, then $d = h^{-1} h_1 = k k_1^{-1}$ is in $H \cap K$, and $(h_1, k_1) = (hd, d^{-1}k)$. Conversely, each $d \in H \cap K$ gives a pair $(hd, d^{-1}k)$ with the product $hk$, and different elements $d$ give different pairs. So each element of $HK$ is the image of exactly $|H \cap K|$ pairs. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Isaacs's book for the number of elements of the product set of two subgroups, compare the statement with it and give the place.

## Depends on

- [Group](../group.md)
- [Subgroup](../subgroup.md)

## Proof depends on

None.

## Related topics

- [The product of a subgroup and a normal subgroup](product-with-normal-subgroup.md)
- [Second isomorphism theorem for groups](../homomorphisms-and-isomorphism-theorems/second-isomorphism-theorem.md)

## Sources

- I. Martin Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical Society, 2008 (not read; unverified).
