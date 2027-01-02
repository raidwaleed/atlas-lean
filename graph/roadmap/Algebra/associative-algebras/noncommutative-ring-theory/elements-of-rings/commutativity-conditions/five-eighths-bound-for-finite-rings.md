# The five-eighths bound for commuting pairs in a finite noncommutative ring

Let $R$ be a finite [ring, not necessarily with an identity element](../../../../rings-and-fields/ring.md). If the multiplication of $R$ is not commutative, then

$$
\bigl| \{ (x, y) \in R \times R : xy = yx \} \bigr| \le \frac{5}{8}\, |R|^2.
$$

Hence, if more than five eighths of the ordered pairs of elements of $R$ commute, then $R$ is commutative.

## Expansion

Let $Z$ be the centre of $R$, the set of all $z \in R$ with $zx = xz$ for every $x \in R$; it is a subgroup of the additive group of $R$. If the additive group $R/Z$ were cyclic, then every element of $R$ would be of the form $z + kc$ with $z \in Z$, an integer $k$ and one fixed $c \in R$, and $R$ would be commutative. So $R/Z$ is not cyclic, and it has at least $4$ elements. For $x \in Z$ all $|R|$ elements commute with $x$. For $x \notin Z$ the elements that commute with $x$ form a subgroup of the additive group different from $R$, so there are at most $|R|/2$ of them. Thus the number of commuting pairs is at most $|Z|\,|R| + (|R| - |Z|)\,|R|/2 = |R|^2/2 + |Z|\,|R|/2$, and since $|Z| \le |R|/4$ this is at most $5|R|^2/8$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in MacHale's article for the bound on the proportion of commuting pairs in a finite noncommutative ring, compare the statement with it and give the place.

## Depends on

- [Ring, not necessarily with an identity element](../../../../rings-and-fields/ring.md)

## Proof depends on

- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [Cyclic group](../../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Quotient group by a normal subgroup](../../../../../GroupTheory/group-basics/quotient-group.md)

## Related topics

- [The five-eighths bound for commuting probability](../../../../../GroupTheory/conjugacy-classes/commuting-probability/five-eighths-bound.md), for finite groups
- [The fraction of ordered pairs that commute](../../../../../GroupTheory/conjugacy-classes/commuting-probability/commuting-fraction.md)

## Sources

- D. MacHale, "Commutativity in finite rings", *The American Mathematical Monthly* 83 (1976), 30–32 (not read; unverified).
