# Depth along a flat local homomorphism

Let $(R, \mathfrak m)$ and $(S, \mathfrak n)$ be commutative Noetherian local rings, and let $f \colon R \to S$ be a ring homomorphism with $f(1) = 1$ and $f(\mathfrak m) \subseteq \mathfrak n$ that makes $S$ a flat $R$-module. Let $F = S / \mathfrak m S$ be the closed fibre, which is a Noetherian local ring. Then

$$\operatorname{depth} S = \operatorname{depth} R + \operatorname{depth} F.$$

Here the depth of a Noetherian local ring is its depth as a module over itself, the largest length of a regular sequence in its maximal ideal; it is a nonnegative integer.

## Expansion

If $x \in \mathfrak m$ is a nonzerodivisor of $R$, then $f(x)$ is a nonzerodivisor of $S$ by flatness, and $R / xR \to S / xS$ is a flat local homomorphism with the same closed fibre. Both $\operatorname{depth} R$ and $\operatorname{depth} S$ drop by one, so one can reduce to the case $\operatorname{depth} R = 0$. Then $R$ has a submodule isomorphic to $R / \mathfrak m$, and by flatness $S$ has a submodule isomorphic to $F$. If $\operatorname{depth} F = 0$, the residue field of $S$ embeds in $F$ and hence in $S$, and $\operatorname{depth} S = 0$. If $\operatorname{depth} F > 0$, take an element $y \in \mathfrak n$ whose image in $F$ is a nonzerodivisor. Then $y$ is a nonzerodivisor of $S$, and $S / yS$ is flat over $R$ with closed fibre $F / yF$, so an induction on $\operatorname{depth} F$ ends the proof. The claim on $y$ follows from the injectivity of multiplication by $y$ on $S \otimes_R N$ for every finitely generated $R$-module $N$. For $N$ of finite length this follows by induction on the length, from the residue field on. Applied to $N / \mathfrak{m}^i N$ for all $i$, it shows that the kernel lies in the intersection of the modules $(\mathfrak{m} S)^i (S \otimes_R N)$, which is $0$ by Krull's intersection theorem over $S$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Matsumura's book for the depth of the target of a flat local homomorphism, compare the statement with it and give the place.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Flatness of a ring homomorphism](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flat-ring-homomorphism.md)
- [Regular sequence on a module](../../../local-rings/regular-sequence.md)
- [Depth of a module over a local ring](../../../local-rings/depth-and-regular-sequences/local-depth.md)

## Proof depends on

- [Depth is the length of a maximal regular sequence](../../../local-rings/depth-and-regular-sequences/depth-via-regular-sequences.md)
- [Depth drops by one modulo a nonzerodivisor](../../../local-rings/depth-and-regular-sequences/depth-quot-smul-top-add-one.md)
- [The depth of a nonzero finitely generated module over a Noetherian local ring is at most its dimension](../../../local-rings/depth-and-regular-sequences/depth-at-most-dimension.md), for the finiteness of the depth
- [The zero divisors on a module over a Noetherian ring are the elements of its associated primes](../../../noetherian-and-artinian-rings/associated-primes-of-modules/zero-divisors-associated-primes.md)
- [A finitely generated module over a Noetherian ring has only finitely many associated primes](../../../noetherian-and-artinian-rings/associated-primes-of-modules/associated-primes-finite.md)
- [Prime avoidance](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-avoidance.md)
- [Tensoring with a flat module preserves exactness](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md)
- [Krull's intersection theorem for finitely generated modules over a Noetherian local ring](../../../local-rings/adic-and-derived-completion/krull-intersection-theorem.md)

## Related topics

- [A height formula under going down](../../../local-rings/krull-dimension/height-over-a-contracted-prime.md)

## Sources

- H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8, Cambridge University Press, 1986 (not read; unverified).
- W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced Mathematics 39, Cambridge University Press, 1993 (not read; unverified).
