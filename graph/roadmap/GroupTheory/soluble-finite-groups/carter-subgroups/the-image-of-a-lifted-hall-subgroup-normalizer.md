# The image of a lifted Hall subgroup normalizer

Let $f:G\to Q$ be a surjective homomorphism of finite groups with soluble kernel
$N=\ker f$. Let $A\le B\le Q$, where every automorphism of $B$ preserves $A$ and
$\gcd(|A|,|N|)=1$. Suppose $H\le G$ and the restriction of $f$ to $H$ is an
isomorphism onto $A$.

Write $L=f^{-1}(A)$ and $K=f^{-1}(B)$. Then $H$ is a Hall subgroup of $L$, meaning
that $|H|$ and $[L:H]$ are coprime. No Hall hypothesis on $H$ in $K$ or $G$ is required.
Let $D=N_K(H)=\{k\in K:kHk^{-1}=H\}$. Write $C_N(H)=N\cap C_G(H)$ for the
elements of $N$ that commute with every element of $H$.

The image and kernel of the restriction of $f$ to $D$ satisfy

$$
f(D)=B,\qquad \ker(f|_D)=D\cap N=C_N(H).
$$

## Depends on

- [Group homomorphism](../../semigroups-and-monoids/group-homomorphism.md)
- [Kernel of a group homomorphism](../../group-basics/group-homomorphism-kernel.md)
- [Soluble group](../solvable-group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Characteristic subgroup](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/characteristic-subgroup.md)
- [Group isomorphism](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Hall subgroups](../../sylow-and-hall-subgroups/pronormality-of-hall-subgroups/is-hall-subgroup.md)
- [Subgroup index](../../group-basics/cosets-index-and-normality/subgroup-index.md)
- [Normalizer](../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md)
- [Centralizer](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)

## Proof depends on

- [Normalizers and inverse images under surjective homomorphisms](normalizer-of-an-inverse-image.md)
- [Schur–Zassenhaus theorem: conjugacy of complements](../../extensions-and-cohomology/schur-zassenhaus-conjugate-complements.md)
- [Lagrange's theorem](../../group-basics/lagrange-theorem.md)

## Sources

- The result is derived here, using the linked definitions of normalizer and index.
