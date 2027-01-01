# Flat modules over von Neumann regular rings

Let $R$ be an associative [ring with identity](../../../../rings-and-fields/ring-with-identity.md), not necessarily commutative; all modules are unital. A left $R$-module $M$ is *flat* if for every injective homomorphism $A \to B$ of right $R$-modules the induced homomorphism of abelian groups $A \otimes_R M \to B \otimes_R M$ is injective. A right $R$-module $N$ is *flat* if for every injective homomorphism $A \to B$ of left $R$-modules the induced homomorphism $N \otimes_R A \to N \otimes_R B$ is injective. The following are equivalent:

1. for every $a \in R$ there is an $x \in R$ with $a = axa$, that is, $R$ is [von Neumann regular](idempotent-generators-of-one-sided-ideals.md);
2. every left $R$-module is flat;
3. every right $R$-module is flat.

## Expansion

A left module $M$ is flat if and only if for every finitely generated right ideal $K$ of $R$ the map $K \otimes_R M \to M$ that sends $r \otimes m$ to $rm$ is injective. If $R$ is von Neumann regular, then $K = fR$ with an idempotent $f$, so $K$ is a direct summand of $R$ as a right module, and the map is injective. Conversely, let every left module be flat, let $a \in R$ and $M = R/Ra$. The group $aR \otimes_R (R/Ra)$ is isomorphic to $aR/aRa$, and the injective map to $R \otimes_R (R/Ra) = R/Ra$ sends the class of $a$ to $a + Ra = 0$. So $a$ lies in $aRa$. Condition 1 does not change when the order of the factors in the multiplication is reversed, so the same holds for right modules. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Goodearl's book and in Lam's book for the characterisation of von Neumann regular rings by flat modules, compare the statement with them and give the places.

## Depends on

- [Ring with identity](../../../../rings-and-fields/ring-with-identity.md)
- [Module over a semiring](../../../../modules/module.md)
- [Von Neumann regular rings and idempotent generators of one-sided ideals](idempotent-generators-of-one-sided-ideals.md), for von Neumann regular rings

## Proof depends on

- [Von Neumann regular rings and idempotent generators of one-sided ideals](idempotent-generators-of-one-sided-ideals.md)

## Related topics

- [Absolutely flat commutative ring](../../../../../RingTheory/commutative-rings/absolutely-flat-commutative-rings/definition.md)

## Sources

- K. R. Goodearl, *Von Neumann Regular Rings*, Monographs and Studies in Mathematics 4, Pitman, 1979 (not read; unverified).
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999 (not read; unverified).
