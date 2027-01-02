# The Cohen–Macaulay property along a flat local homomorphism

Let $(R, \mathfrak m)$ and $(S, \mathfrak n)$ be commutative Noetherian local rings, and let $f \colon R \to S$ be a ring homomorphism with $f(1) = 1$ and $f(\mathfrak m) \subseteq \mathfrak n$ that makes $S$ a flat $R$-module. Then $S$ is Cohen–Macaulay if and only if both $R$ and the closed fibre $S / \mathfrak m S$ are Cohen–Macaulay.

## Expansion

Write $F = S / \mathfrak m S$. A flat homomorphism satisfies going down, and the height formula for the maximal ideal of $S$ gives $\dim S = \dim R + \dim F$. The depths satisfy $\operatorname{depth} S = \operatorname{depth} R + \operatorname{depth} F$. All these numbers are finite, and subtraction gives

$$\dim S - \operatorname{depth} S = (\dim R - \operatorname{depth} R) + (\dim F - \operatorname{depth} F).$$

The two terms on the right are nonnegative, since the depth of a Noetherian local ring is at most its dimension. So the left side is $0$ if and only if both terms on the right are $0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Bruns and Herzog for the Cohen–Macaulay property along a flat local homomorphism, compare the statement with it and give the place.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Flatness of a ring homomorphism](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flat-ring-homomorphism.md)
- [Cohen–Macaulay local ring](../../../local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md)

## Proof depends on

- [Depth along a flat local homomorphism](depth-along-a-flat-local-homomorphism.md)
- [Flat ring maps satisfy going down](../../../integral-extensions/going-down-for-flat-maps/flat-algebras.md)
- [A height formula under going down](../../../local-rings/krull-dimension/height-over-a-contracted-prime.md)
- [The height of a prime ideal of a commutative ring equals the Krull dimension of the localization at it](../../../local-rings/height-equals-dimension-localization.md)
- [Krull's height theorem for commutative Noetherian rings](../../../local-rings/krull-height-theorem.md), for the finiteness of the dimensions
- [The depth of a nonzero finitely generated module over a Noetherian local ring is at most its dimension](../../../local-rings/depth-and-regular-sequences/depth-at-most-dimension.md)

## Sources

- W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced Mathematics 39, Cambridge University Press, 1993 (not read; unverified).
- H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8, Cambridge University Press, 1986 (not read; unverified).
