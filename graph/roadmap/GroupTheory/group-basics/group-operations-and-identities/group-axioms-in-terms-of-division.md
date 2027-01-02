# Group axioms in terms of division

Let $G$ be a nonempty set with a binary operation $(a, b) \mapsto a / b$. There is a [group](../group.md) structure on $G$ with

$$a / b = a b^{-1} \qquad \text{for all } a, b \in G$$

if and only if the following three identities hold for all $a, b, c \in G$:

1. $a / a = b / b$;
2. $a / (b / b) = a$;
3. $(a / c) / (b / c) = a / b$.

There is at most one such group structure. If it exists, then its identity is $1 = a / a$ for every $a \in G$, its inverses are $b^{-1} = 1 / b$, and its products are $ab = a / (1 / b)$.

## Expansion

In a group the operation $a / b = ab^{-1}$ satisfies the three identities. Conversely, suppose that they hold. Let $1$ be the common value of the elements $a / a$, and define $b' = 1 / b$ and $ab = a / b'$. The third identity with $a = c$ gives $1 / (b / c) = c / b$. So $(b')' = b / 1 = b$, and $ab' = a / b$. The third identity also gives $(a / b) b = (a / b) / (1 / b) = a / 1 = a$. For associativity, $a(bc) = a / (1 / (b / c')) = a / (c' / b)$. By the third identity with $b'$ in the place of $c$ this is $(a / b') / ((c' / b) / b')$. Here $a / b' = ab$ and $(c' / b) / b' = (c' / b) b = c'$, so $a(bc) = (ab) / c' = (ab)c$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Higman and Neumann for axioms of groups in terms of division, compare the three identities with it and give the place.

## Depends on

- [Group](../group.md)

## Proof depends on

- [Constructing a group from right identities and inverses](one-sided-group-axioms/constructing-a-group-from-right-identities-and-i.md)

## Related topics

- [Groups as semigroups with division on both sides](semigroups-with-two-sided-division.md)

## Sources

- Graham Higman and B. H. Neumann, *Groups as groupoids with one law*, Publicationes Mathematicae Debrecen 2 (1952), 215–221 (not read; unverified).
