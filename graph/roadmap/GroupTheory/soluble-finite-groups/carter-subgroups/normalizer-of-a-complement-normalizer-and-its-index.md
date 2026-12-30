# Normalizer of a complement normalizer and its index

Let $f:G\to Q$ be a surjective homomorphism of finite groups with soluble kernel
$N=\ker f$. Let $A$ be a characteristic subgroup of $B\le Q$, so every automorphism
of $B$ preserves $A$. Suppose $\gcd(|A|,|N|)=1$ and $H\le G$ is a subgroup on which
$f$ restricts to an isomorphism onto $A$.

Put $K=f^{-1}(B)$ and $D=N_K(H)$. For $Y\le X$, the normalizer $N_X(Y)$ consists of
the elements $x\in X$ with $xYx^{-1}=Y$. Write $C_N(H)=N\cap C_G(H)$ for the elements
of $N$ that commute with every element of $H$.

The normalizer $M=N_G(D)$ and its index over $D$ satisfy

$$
M=N_G(H)\cap N_G(K),\qquad [M:D]=[N_Q(B):B].
$$

More precisely, the restriction of $f$ to $M$ has image $N_Q(B)$ and kernel $C_N(H)$,
and the inverse image of $B$ under this restriction is $D$.

## Depends on

- [Group homomorphism](../../semigroups-and-monoids/group-homomorphism.md)
- [Kernel of a group homomorphism](../../group-basics/group-homomorphism-kernel.md)
- [Soluble group](../solvable-group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Characteristic subgroup](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/characteristic-subgroup.md)
- [Group isomorphism](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Normalizer](../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md)
- [Centralizer](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)
- [Subgroup index](../../group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [The image of a lifted Hall subgroup normalizer](the-image-of-a-lifted-hall-subgroup-normalizer.md)
- [Normalizers and inverse images under surjective homomorphisms](normalizer-of-an-inverse-image.md)
- [Schur–Zassenhaus theorem: conjugacy of complements](../../extensions-and-cohomology/schur-zassenhaus-conjugate-complements.md)
- [Recognition of a group as a direct product](../../group-basics/products-and-standard-examples/internal-direct-product-criterion.md)
- [Order of a group element](../../orders-and-spectra/element-orders/order-of-an-element.md)
- [The order of the image of an element divides its order](../../orders-and-spectra/element-orders/order-of-the-image-of-an-element-divides-its-order.md)
- [Lagrange's theorem](../../group-basics/lagrange-theorem.md)
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md)
- [First isomorphism theorem for groups](../../group-basics/first-isomorphism-groups.md)

## Sources

- The result is derived here, using the linked definitions of normalizer and index.
