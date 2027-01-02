# Groups from heaps with a base point

A *heap* is a set $H$, which may be empty, with a map $H \times H \times H \to H$, $(x, y, z) \mapsto [x, y, z]$, such that

$$[[x, y, z], u, v] = [x, y, [z, u, v]] \qquad \text{and} \qquad [x, x, z] = z = [z, x, x]$$

for all $x, y, z, u, v \in H$. For example, every group is a heap with $[x, y, z] = x y^{-1} z$.

Let $H$ be a heap and $e \in H$. Then $H$ with the operation

$$x \cdot_e y = [x, e, y]$$

is a group with identity $e$, in which the inverse of $x$ is $[e, x, e]$, and the heap operation is recovered from this group: for all $x, y, z \in H$ the element $[x, y, z]$ is the product of $x$, the inverse of $y$, and $z$ in this order.

If $f$ is another element of $H$, then the map $H \to H$, $x \mapsto [x, e, f]$, is an isomorphism from the group with the operation $\cdot_e$ onto the group with the operation $\cdot_f$.

## Expansion

The first law with $y = u = e$ is the associative law of $\cdot_e$, and the second law says that $e$ is an identity. One has $[[e, x, e], e, x] = [e, x, [e, e, x]] = [e, x, x] = e$, so $[e, x, e]$ is a left inverse of $x$. In the same way $[x, e, [e, y, e]] = [[x, e, e], y, e] = [x, y, e]$, and $[[x, y, e], e, z] = [x, y, z]$. For $\tau(x) = [x, e, f]$ the first law gives $[\tau(x), f, \tau(y)] = [x, e, [f, f, \tau(y)]] = [x, e, \tau(y)] = \tau([x, e, y])$, and $x \mapsto [x, f, e]$ is the inverse map of $\tau$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Brzeziński's article for the groups that belong to a heap, compare the axioms of a heap and the statement with it and give the place.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

None.

## Related topics

- [Nonempty heaps and group torsors](nonempty-heaps-and-group-torsors.md)

## Sources

- T. Brzeziński, *Trusses: between braces and rings*, *Transactions of the American Mathematical Society* 372 (2019), 4149–4176 (not read; unverified).
- R. Baer, *Zur Einführung des Scharbegriffs*, *Journal für die reine und angewandte Mathematik* 160 (1929), 199–207 (not read; unverified).
