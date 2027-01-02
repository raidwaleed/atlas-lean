# Decomposing transformation monoids with resets

For a finite nonempty set $P$ let $\overline P$ be the transformation monoid on $P$ consisting of the identity and all constant maps. For a finite monoid $M$ let $M^\sharp$ be the transformation monoid on the set $M$ consisting of the right translations $x\mapsto xm$, $m\in M$, and all constant maps. Let $U_2=\{1,a,b\}$ be the monoid with $aa=ba=a$ and $ab=bb=b$. Write $(S,S)$ for a monoid $S$ acting on itself by right translations, and use [division of right actions](semigroup-quotient-and-generator-test-for-division-of-right-actions.md) and [wreath products](wreath-products-of-transformation-semigroups.md).

1. If $|P|\le2^n$ with $n\ge1$, then $\overline P$ divides the $n$-fold wreath product $(U_2,U_2)\circ\cdots\circ(U_2,U_2)$.
2. If $G$ is a finite group, then $G^\sharp$ divides $\overline G\circ(G,G)$.

## Depends on

- [Semidirect and wreath products of transformation semigroups](wreath-products-of-transformation-semigroups.md)
- [Division of right actions](semigroup-quotient-and-generator-test-for-division-of-right-actions.md)

## Proof depends on

- [A reset monoid divides every reset monoid on at least as many points](reset-monoid-division-by-size.md)
- [The reset monoid on two points divides U₂ acting on itself](two-point-reset-monoid-divides-u2.md)
- [Doubling step for reset monoids](doubling-step-for-reset-monoids.md)
- [Transitivity and wreath compatibility of action division](transitivity-and-wreath-compatibility-of-action-division.md)
- [Groups](../../../../GroupTheory/group-basics/group.md), for associativity and inverses in claim 2

## Expansion

Find the locator in the paper of Diekert, Kufleitner and Steinberg and compare the statement with it.

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77 (not read; unverified), for the use of monoids with added constant maps.
- Both assertions are derived here.
