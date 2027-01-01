# Strongly regular rings

An associative [ring with identity](../../../../rings-and-fields/ring-with-identity.md) $R$, not necessarily commutative, is called *strongly regular* if for every $a \in R$ there is an $x \in R$ with $a = a^2 x$. It is [von Neumann regular](idempotent-generators-of-one-sided-ideals.md) if for every $a \in R$ there is an $x \in R$ with $a = axa$. For an associative ring $R$ with identity the following are equivalent:

1. $R$ is strongly regular;
2. for every $a \in R$ there is an $x \in R$ with $a = xa^2$;
3. $R$ is von Neumann regular, and $0$ is the only nilpotent element of $R$;
4. $R$ is von Neumann regular, and every idempotent $e = e^2$ of $R$ satisfies $er = re$ for all $r \in R$.

## Expansion

Suppose that condition 1 holds. If $a^2 = 0$, then $a = a^2 x = 0$, and it follows that $0$ is the only nilpotent element. If $a = a^2 x$, then a computation gives $(a - axa)^2 = 0$, so $a = axa$, and condition 3 holds. Condition 3 follows from condition 2 in the same way, with the order of the factors reversed. Suppose that condition 3 holds, and let $e$ be idempotent and $r \in R$. The elements $er(1 - e)$ and $(1 - e)re$ have square $0$, so they are $0$, and $er = ere = re$. This is condition 4. Suppose that condition 4 holds, and let $a = axa$. Then $ax$ and $xa$ are idempotent, so they commute with $a$, and $a = (ax)a = a(ax) = a^2 x$ and $a = a(xa) = (xa)a = xa^2$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Goodearl's book for strongly regular rings and for regular rings whose idempotents are central, compare the definition and the statement with it and give the places.

## Depends on

- [Ring with identity](../../../../rings-and-fields/ring-with-identity.md)
- [Idempotent element for a multiplication](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)
- [Von Neumann regular rings and idempotent generators of one-sided ideals](idempotent-generators-of-one-sided-ideals.md), for von Neumann regular rings

## Proof depends on

None.

## Sources

- R. F. Arens and I. Kaplansky, "Topological representation of algebras", *Transactions of the American Mathematical Society* 63 (1948), 457–481 (not read; unverified).
- K. R. Goodearl, *Von Neumann Regular Rings*, Monographs and Studies in Mathematics 4, Pitman, 1979 (not read; unverified).
