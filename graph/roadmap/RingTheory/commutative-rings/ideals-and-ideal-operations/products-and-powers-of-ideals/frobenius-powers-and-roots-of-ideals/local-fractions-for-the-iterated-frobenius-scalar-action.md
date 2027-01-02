# Local fractions for the iterated Frobenius scalar action

Let $R$ be a commutative ring with identity, $p$ a prime with $p\cdot 1_R=0$,
$e\ge 1$ an integer and $q=p^e$. Write $R_e$ for the additive group of $R$
with scalar action $a\cdot x=a^q x$. For a prime ideal $P$ put $A=R_P$ and
define $A_e$ by the same rule over $A$.

There is a natural $A$-linear isomorphism

$$
(R_e)_P\longrightarrow A_e,\qquad \frac{x}{s}\longmapsto\frac{x}{s^q}
\quad(x\in R,\ s\in R\setminus P).
$$

The left fraction is a module fraction. The right fraction is an ordinary
ring fraction in $A$, on which a scalar $a/b$ acts by multiplication by
$a^q/b^q$. No reducedness assumption is needed.

For a finite list $u_1,\ldots,u_d$ in $A$, the isomorphism identifies the
underlying additive group of

$$
(R_e)_P/(u_1,\ldots,u_j)(R_e)_P
\quad\text{with}\quad A/(u_1^q,\ldots,u_j^q)
\qquad (0\le j\le d).
$$

Here $j=0$ means quotient by zero. For $j\lt d$, the action of $u_{j+1}$
corresponds to multiplication by $u_{j+1}^q$ in the ring quotient. This
applies in particular to successive quotients by parameters.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Iterated Frobenius map](iterated-frobenius.md)
- [Prime ideal](../../prime-ideals-and-radicals/prime-ideal.md)
- [Localization at a prime ideal](../../../../ideals-and-constructions/localization-of-rings-and-modules/localization-at-a-prime-ideal/localization-at-a-prime-ideal.md)
- [Localization of a module](../../../../../Algebra/modules/module-localization.md)
- [Ideal of a ring](../../ideal.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)

## Proof depends on

- [The Frobenius power endomorphism](../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)

## Expansion

Compare the two equivalence relations on fractions without cancelling a
denominator. Track the scalar action on each successive quotient.

## Sources

The localization and quotient identifications are derived here.
