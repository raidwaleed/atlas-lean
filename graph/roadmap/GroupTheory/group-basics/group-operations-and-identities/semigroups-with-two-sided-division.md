# Groups as semigroups with division on both sides

Let $G$ be a nonempty set with an associative binary operation $(a, b) \mapsto ab$. Suppose that for all $a, b \in G$ there are elements $x, y \in G$ with

$$ax = b \qquad \text{and} \qquad ya = b.$$

Then $G$ with this operation is a [group](../group.md): there are an element $1 \in G$ and a map $a \mapsto a^{-1}$ from $G$ to $G$ such that $1a = a1 = a$ and $a^{-1}a = aa^{-1} = 1$ for every $a \in G$. The element $1$ and the map $a \mapsto a^{-1}$ are determined by the operation.

The solutions $x$ and $y$ are not assumed to be unique.

## Expansion

Choose $a \in G$ and $e \in G$ with $ea = a$. Every $b \in G$ has the form $b = ax$, so $eb = eax = ax = b$, and $e$ is a left identity. For every $b \in G$ there is an element $y$ with $yb = e$, a left inverse of $b$. An associative operation with a left identity and left inverses for it gives a group. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hall's book for the definition of a group by an associative law and the solvability of two equations, compare the statement with it and give the place.

## Depends on

- [Group](../group.md)

## Proof depends on

- [Constructing a group from left identities and inverses](one-sided-group-axioms/constructing-a-group-from-left-identities-and-in.md)

## Related topics

- [Group axioms in terms of division](group-axioms-in-terms-of-division.md)

## Sources

- Marshall Hall, Jr., *The Theory of Groups*, Macmillan, New York, 1959 (not read; unverified).
