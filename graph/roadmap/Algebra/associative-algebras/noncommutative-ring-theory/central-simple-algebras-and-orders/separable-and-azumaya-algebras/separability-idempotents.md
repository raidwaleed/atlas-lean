# Separable algebras over a commutative ring and separability idempotents

Let $R$ be a commutative ring and $A$ an associative $R$-algebra with identity. Let $A^e = A \otimes_R A^{\mathrm{op}}$, where $A^{\mathrm{op}}$ is the opposite algebra. Then $A$ is a left $A^e$-module by $(a \otimes b) \cdot x = axb$. On $A \otimes_R A$ put $a (x \otimes y) b = ax \otimes yb$, and let $\mu : A \otimes_R A \to A$ be the $R$-linear map with $\mu(x \otimes y) = xy$. The following are equivalent:

1. $A$ is a [projective](../../../../modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md) left $A^e$-module.
2. There is an additive map $s : A \to A \otimes_R A$ with $\mu(s(x)) = x$ and $s(axb) = a\, s(x)\, b$ for all $a, b, x \in A$.
3. There is an element $e \in A \otimes_R A$ with $\mu(e) = 1$ and $ae = ea$ for all $a \in A$.

If they hold, $A$ is called separable over $R$, and an element $e$ as in (3) is called a separability idempotent of $A$. Moreover, every separability idempotent, considered as an element of the ring $A^e$, satisfies $e^2 = e$.

## Expansion

As a left $A^e$-module, $A \otimes_R A$ is $A^e$ itself, which is free with one generator, and $\mu$ is a surjective homomorphism of left $A^e$-modules. If $A$ is projective, the identity of $A$ lifts through $\mu$, and this gives $s$. If $s$ is given, then $A$ is isomorphic to a direct summand of $A^e$, so it is projective. The maps $s$ and the elements $e$ correspond to each other by $e = s(1)$ and $s(x) = xe$. If $e = \sum_i x_i \otimes y_i$, then $e^2 = \sum_i x_i\, e\, y_i = \sum_i x_i y_i\, e = \mu(e)\, e = e$ in $A^e$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of DeMeyer and Ingraham for the definition of a separable algebra and for the separability idempotent, compare the statement with it and give the place.

## Depends on

- [Projectivity via a section of the canonical free cover](../../../../modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md)

## Proof depends on

- [Lifting a map from a projective semimodule through a surjection](../../../../modules/finite-presentations-of-modules/projective-lifting.md)

## Sources

- F. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings*, Lecture Notes in Mathematics 181, Springer, 1971 (not read; unverified).
- M. Auslander and O. Goldman, The Brauer group of a commutative ring, *Transactions of the American Mathematical Society* 97 (1960), 367–409 (not read; unverified).
