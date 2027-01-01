# Zero-sum free semifields and fields

Let $F$ be a [semiring](../../../../modules/module.md) with $0$ and $1$, in which $0a = a0 = 0$ for all $a \in F$. Suppose that $F$ is a commutative semifield: the multiplication is commutative, $1 \ne 0$, and for every $a \in F$ with $a \ne 0$ there is a $b \in F$ with $ab = 1$. The semiring $F$ is called zero-sum free if $a + b = 0$ implies $a = b = 0$ for all $a, b \in F$.

Then either $F$ is a [field](../../../../rings-and-fields/field.md), which means that every element of $F$ also has an additive inverse, or $F$ is zero-sum free, and not both.

## Expansion

Suppose that $F$ is not zero-sum free. Then there are $a, b \in F$ with $a + b = 0$ that are not both $0$, and by symmetry one may assume $a \ne 0$. Let $c \in F$ with $ac = 1$. Then $1 + bc = (a + b)c = 0$, and $x + xbc = x(1 + bc) = 0$ for every $x \in F$. So every element has an additive inverse, and $F$ is a field. In a field $1 + (-1) = 0$ and $1 \ne 0$, so a field is not zero-sum free. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Golan's book for the statement that a semifield is a field or zero-sum free, compare the definition of a semifield and the statement with it and give the place.

## Depends on

- [Module over a semiring](../../../../modules/module.md), for semirings
- [The field predicate for a semiring](../../../../rings-and-fields/the-field-predicate-for-a-semiring/statement.md), for the conditions on a commutative semifield
- [Field](../../../../rings-and-fields/field.md)

## Proof depends on

None.

## Sources

- J. S. Golan, *Semirings and their Applications*, Kluwer Academic Publishers, 1999 (not read; unverified).
- U. Hebisch and H. J. Weinert, *Semirings: Algebraic Theory and Applications in Computer Science*, World Scientific, 1998 (not read; unverified).
