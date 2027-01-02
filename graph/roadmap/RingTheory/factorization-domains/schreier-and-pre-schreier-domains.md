# Schreier domains and pre-Schreier domains

Let $D$ be an [integral domain](../../Algebra/rings-and-fields/domain.md). A nonzero element $a \in D$ is called [primal](../../Algebra/divisibility-and-gcd/the-submonoid-of-primal-elements/statement.md) if, for all $b, c \in D$ such that $a$ divides $bc$, there are $a_1, a_2 \in D$ with $a = a_1 a_2$ such that $a_1$ divides $b$ and $a_2$ divides $c$. The domain $D$ is called a pre-Schreier domain if every nonzero element of $D$ is primal, and a Schreier domain if it is, in addition, [integrally closed](../integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md) in its field of fractions.

The domain $D$ is a pre-Schreier domain if and only if it has the following interpolation property: for all nonzero $a_1, a_2, b_1, b_2 \in D$ such that $a_i$ divides $b_j$ for all $i, j \in \{1, 2\}$, there is a $c \in D$ such that $a_1$ and $a_2$ divide $c$, and $c$ divides $b_1$ and $b_2$.

## Expansion

Let $D$ be a pre-Schreier domain, and let $a_1, a_2$ divide $b_1$ and $b_2$. Since $a_1$ divides $b_1 = a_2 t$, one can write $a_1 = xy$ with $a_2 = xz$ and $t = yr$, so that $b_1 = xyzr$. Then $b_2 = xyw$ for some $w$, and $xz$ divides $b_2$, so $z$ divides $yw$. Write $z = z_1 z_2$, where $z_1$ divides $y$ and $z_2$ divides $w$. The element $c = xyz_2$ has the wanted property. Conversely, suppose that $D$ has the interpolation property, and let $a$ divide $bc$, with $a, b, c$ nonzero. Both $a$ and $c$ divide $ac$ and $bc$, so there is an $e$ that is divisible by $a$ and $c$ and divides $ac$ and $bc$. Write $e = cx$. Then $x$ divides $a$ and $b$, and if $a = xy$, then $y$ divides $c$, because $a$ divides $cx$. If $b$ or $c$ is zero, then one of the factorizations $a = a \cdot 1$ and $a = 1 \cdot a$ is as wanted. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the articles of Cohn and of Zafrullah for the definitions of Schreier domains and pre-Schreier domains and for the interpolation property, compare the statement with them and give the places.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../Algebra/rings-and-fields/domain.md)
- [The submonoid of primal elements](../../Algebra/divisibility-and-gcd/the-submonoid-of-primal-elements/statement.md)
- [Normal domain](../integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md)

## Proof depends on

None.

## Related topics

- [The group of divisibility of a domain](group-of-divisibility.md)

## Sources

- P. M. Cohn, Bezout rings and their subrings, *Proceedings of the Cambridge Philosophical Society* 64 (1968), 251–264 (not read; unverified).
- M. Zafrullah, On a property of pre-Schreier domains, *Communications in Algebra* 15 (1987), 1895–1920 (not read; unverified).
