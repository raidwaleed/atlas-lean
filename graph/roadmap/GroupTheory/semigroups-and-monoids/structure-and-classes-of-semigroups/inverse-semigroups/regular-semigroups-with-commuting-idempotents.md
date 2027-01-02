# Regular semigroups with commuting idempotents

Let $S$ be a semigroup that is *regular*: for every $a \in S$ there is an $x \in S$ with $axa = a$. An *inverse* of an element $a \in S$ is an element $b \in S$ with $aba = a$ and $bab = b$. The empty semigroup is allowed.

Then the following are equivalent:

1. every element of $S$ has exactly one inverse, that is, $S$ is an inverse semigroup;
2. $ef = fe$ for all $e, f \in S$ with $ee = e$ and $ff = f$.

## Expansion

If $axa = a$, then $xax$ is an inverse of $a$, so in a regular semigroup each element has an inverse. Suppose that the idempotents commute, and let $b$ and $c$ be inverses of $a$. The elements $ab$, $ac$, $ba$ and $ca$ are idempotent. So $b = bab = b(aca)b = (ba)(ca)b = (ca)(ba)b = cab$, and $c = cac = c(aba)c = c(ab)(ac) = c(ac)(ab) = cab$, which gives $b = c$. Conversely, suppose that inverses are unique, let $e$ and $f$ be idempotents, and let $x$ be the inverse of $ef$. Then $fxe$ is an inverse of $ef$ as well, so $x = fxe$, and one computes that $fxe$ is idempotent. An idempotent is an inverse of itself, so $ef$ and $x$ are both inverses of $x$, and $ef = x$ is idempotent. In the same way $fe$ is idempotent. Hence $fe$ and $ef$ are both inverses of $ef$, and they are equal. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Howie's book for the characterisation of inverse semigroups among the regular semigroups, compare the statement with it and give the place.

## Depends on

- [An associative binary operation on a set](../../monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md)
- [Mutual Inverse](../../decision-problems-in-semigroups/mutual-inverse.md)

## Proof depends on

None.

## Sources

- J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New Series 12, Oxford University Press, 1995 (not read; unverified).
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific, 1998 (not read; unverified).
