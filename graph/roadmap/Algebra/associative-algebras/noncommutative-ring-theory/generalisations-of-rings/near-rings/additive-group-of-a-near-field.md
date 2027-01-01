# The additive group of a near-field

Let $F$ be a set with an addition and a multiplication such that:

- $(F, +)$ is a [group](../../../../../GroupTheory/group-basics/group.md) with neutral element $0$, not assumed to be abelian;
- the nonzero elements of $F$ form a group under the multiplication, with identity $1$;
- $a0 = 0a = 0$ for all $a \in F$;
- $(a + b)c = ac + bc$ for all $a, b, c \in F$.

Such a structure, finite or infinite, is called a *right near-field*. Then $a + b = b + a$ for all $a, b \in F$.

The same holds for left near-fields, in which the last condition is replaced by $c(a + b) = ca + cb$.

## Expansion

By the distributive law $(-a)b = -(ab)$ for all $a, b \in F$, so $(-1)a = -a$ and $(-1)(-1) = 1$. If $1 + 1 = 0$, then $a + a = (1 + 1)a = 0$ for all $a$, and a group in which every element is its own inverse is abelian. Suppose that $1 + 1 \ne 0$, that is, $-1 \ne 1$. One shows that $y(-1) = -y$ for all $y \in F$. Let $y \ne 0$ and $w = -y + y(-1)$. Then $w \ne 0$ and $w(-1) = -w$. Since $w(-1) = -w = (-1)w$, and since $-1$ commutes with $1 + 1$ too, the multiplicative inverses of $w$ and of $1 + 1$ commute with $-1$. So the element $k = yw^{-1}$ satisfies $k(-1) = y(-1)w^{-1} = (y + w)w^{-1} = k + 1$, and the inverse $h$ of $1 + 1$ satisfies $h + h = 1$ and $h(-1) = (-1)h = -h$. Hence $(k + h)(-1) = k + 1 - h = k + h$, which is possible only for $k + h = 0$. So $k = -h$, and $y = kw$ satisfies $y(-1) = -y$. For all $a, b \in F$ it follows that $-b - a = -(a + b) = (a + b)(-1) = -a - b$, so the addition is commutative. For a left near-field one reverses the order of the factors in the multiplication. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Neumann's article for the commutativity of addition, compare the axioms and the side of the distributive law with it and give the place.

## Depends on

- [Group](../../../../../GroupTheory/group-basics/group.md)
- [Abelian group](../../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

None.

## Related topics

- [Near-rings of maps of a group into itself](near-rings-of-maps-of-a-group.md), for right near-rings

## Sources

- B. H. Neumann, "On the commutativity of addition", *Journal of the London Mathematical Society* 15 (1940), 203–208 (not read; unverified).
- J. L. Zemmer, "The additive group of an infinite near-field is abelian", *Journal of the London Mathematical Society* 44 (1969), 65–67 (not read; unverified).
