# Finite groups as automorphism groups of finite distributive lattices

An *automorphism* of a [lattice](../../lattices-boolean-algebras/lattice-order.md) $L$ is a bijection $f \colon L \to L$ with $f(x \vee y) = f(x) \vee f(y)$ and $f(x \wedge y) = f(x) \wedge f(y)$ for all $x, y \in L$. The automorphisms of $L$ form a group under composition.

For every finite [group](../../../GroupTheory/group-basics/group.md) $G$ there is a finite [distributive lattice](../../lattices-boolean-algebras/distributive-lattice.md) $L$ whose group of automorphisms is isomorphic to $G$.

## Expansion

Let $h_1, \dots, h_r$ be the elements of $G$ other than $1$, with $r = 0$ if $G$ is trivial. Let $P = G \times \{-1, 0, 1, \dots, r\}$, with $(g, i) \le (g, j)$ for $i \le j$ and with $(g h_i, -1) \le (g, j)$ for $1 \le i \le j \le r$. This is a partial order. An element $(g, j)$ with $j \ge 0$ has exactly $2j + 1$ elements strictly below it, and an element $(g, -1)$ has none, so an automorphism of the poset $P$ preserves the second coordinate. It follows that it has the form $(g, j) \mapsto (\alpha(g), j)$ for a permutation $\alpha$ of $G$. For $1 \le j \le r$ the element $(g h_j, -1)$ is the only one that lies below $(g, j)$ and has second coordinate $-1$, without lying below $(g, j - 1)$. So $\alpha(g h_j) = \alpha(g) h_j$ for all $g$ and $j$, and $\alpha$ is a left translation of $G$. Conversely, every left translation gives an automorphism of $P$, so the automorphism group of $P$ is isomorphic to $G$. Now let $L$ be the lattice of the lower sets of $P$, with union and intersection. By Birkhoff's representation theorem $P$ is isomorphic to the poset of the sup-irreducible elements of $L$, and restriction to these elements is an isomorphism from the automorphism group of $L$ to that of $P$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Birkhoff's article for the theorem on finite groups and automorphisms of distributive lattices, compare the statement with it and give the place.

## Depends on

- [Group](../../../GroupTheory/group-basics/group.md)
- [Lattice: an ordered set in which every two elements have a join and a meet](../../lattices-boolean-algebras/lattice-order.md)
- [Distributive lattice: a lattice in which x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z) for all x, y, z](../../lattices-boolean-algebras/distributive-lattice.md)

## Proof depends on

- [Partially ordered set](../preorders-partial-orders-and-bounds/partial-order.md)
- [Birkhoff's representation theorem for finite partial orders](../../lattices-boolean-algebras/finite-distributive-lattices/birkhoff-representation-theorem-for-finite-partial-orders.md)

## Related topics

- [Birkhoff's theorem: every group is the automorphism group of a binary relation](../../../GroupTheory/automorphisms/automorphism-groups/groups-as-automorphism-groups-of-relations/every-group-is-automorphism-group-of-bin.md)

## Sources

- G. Birkhoff, *Sobre los grupos de automorfismos*, Revista de la Unión Matemática Argentina 11 (1946), 155–157 (not read; unverified).
