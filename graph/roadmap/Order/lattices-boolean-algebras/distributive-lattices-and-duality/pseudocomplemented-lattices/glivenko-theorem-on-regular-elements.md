# Glivenko's theorem on the regular elements of a pseudocomplemented lattice

Let $L$ be a [lattice](../../lattice-order.md) with least element $0$ in which every element $a$ has a pseudocomplement $a^*$: the greatest element $x$ of $L$ with $a \wedge x = 0$. It is not assumed that $L$ is distributive, and $L$ may have only one element. Then $L$ has the greatest element $1 = 0^*$. An element $a \in L$ is called regular if $a^{**} = a$, where $a^{**} = (a^*)^*$. Let $S$ be the set of the regular elements of $L$.

With the order of $L$, the set $S$ is a [Boolean algebra](../../boolean-and-heyting-algebras/boolean-algebra.md). Its least element is $0$, its greatest element is $1$, the meet of $a, b \in S$ is $a \wedge b$, their join in $S$ is $(a \vee b)^{**}$, and the complement of $a \in S$ is $a^*$. Here $\wedge$ and $\vee$ are the operations of $L$.

Moreover, the map $a \mapsto a^{**}$ from $L$ to $S$ is onto, and it preserves meets, joins, $0$, $1$ and pseudocomplements, where the operations on $S$ are those just described.

## Expansion

The map $a \mapsto a^*$ reverses the order, $a \le a^{**}$ and $a^{***} = a^*$. So $S$ is the set of all elements $a^*$. From $a \wedge b \wedge (a \wedge b)^* = 0$ it follows first that $b \wedge (a \wedge b)^* \le a^* = a^{***}$ and then, in the same way for $b$, that $a^{**} \wedge b^{**} \wedge (a \wedge b)^* = 0$. This gives $(a \wedge b)^{**} = a^{**} \wedge b^{**}$, so $S$ is closed under meets. A regular element above $a$ and $b$ is above $(a \vee b)^{**}$, which is therefore the join in $S$. Since $(a \vee b)^* = a^* \wedge b^*$, the join of $a$ and $a^*$ in $S$ is $0^* = 1$. For the distributive law let $x, y, z \in S$ and let $w$ be the join of $x \wedge y$ and $x \wedge z$ in $S$. Then $x \wedge w^*$ is disjoint from $y$ and from $z$, so it is below $y^* \wedge z^* = (y \vee z)^*$. So $x \wedge (y \vee z)^{**} \wedge w^* = 0$, and $x \wedge (y \vee z)^{**} \le w^{**} = w$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Frink's article for the Boolean algebra of the regular elements of a pseudocomplemented semilattice and in Grätzer's book for the case of lattices, compare the statement with them and give the places.

## Depends on

- [Lattice: an ordered set in which every two elements have a join and a meet](../../lattice-order.md)
- [Boolean algebra](../../boolean-and-heyting-algebras/boolean-algebra.md)
- [Least element of a subset S of a partially ordered set: an element m of S with m ≤ s for every s in S](../../../ordered-sets/least-element.md)
- [Greatest element of a subset S of a partially ordered set: an element m of S with s ≤ m for every s in S](../../../ordered-sets/greatest-element.md)

## Proof depends on

None.

## Sources

- V. Glivenko, Sur quelques points de la logique de M. Brouwer, *Bulletin de la Classe des Sciences, Académie Royale de Belgique* 15 (1929), 183–188 (not read; unverified).
- O. Frink, Pseudo-complements in semi-lattices, *Duke Mathematical Journal* 29 (1962), 505–514 (not read; unverified).
- G. Grätzer, *Lattice Theory: Foundation*, Birkhäuser, 2011 (not read; unverified).
