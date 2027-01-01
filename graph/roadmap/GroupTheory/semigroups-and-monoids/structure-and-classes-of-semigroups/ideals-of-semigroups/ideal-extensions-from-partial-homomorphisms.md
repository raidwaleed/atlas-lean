# Ideal extensions of semigroups from partial homomorphisms

Let $S$ be a nonempty semigroup and $Q$ a semigroup with a zero $0$, an element with $0x = x0 = 0$ for all $x \in Q$. Suppose that $S$ and $Q^* = Q \setminus \{0\}$ are disjoint. Let $\varphi \colon Q^* \to S$ be a *partial homomorphism*, that is, a map with

$$\varphi(ab) = \varphi(a) \varphi(b) \quad \text{for all } a, b \in Q^* \text{ with } ab \ne 0.$$

On the disjoint union $T = S \cup Q^*$ define an operation $\circ$ as follows, for $s, t \in S$ and $a, b \in Q^*$: put $s \circ t = st$, $a \circ s = \varphi(a) s$ and $s \circ a = s \varphi(a)$, and let $a \circ b$ be the product $ab$ of $Q$ if $ab \ne 0$, and $\varphi(a) \varphi(b)$ if $ab = 0$.

Then $T$ with $\circ$ is a semigroup, $S$ is a subsemigroup of $T$ with its given operation, $x \circ s \in S$ and $s \circ x \in S$ for all $s \in S$ and $x \in T$, and the map $T \to Q$ that sends each element of $S$ to $0$ and each element of $Q^*$ to itself is a surjective homomorphism. So the map that it induces from the Rees quotient $T / S$ to $Q$ is an isomorphism. The identity map on $S$ and the map $\varphi$ together form a homomorphism $T \to S$.

## Expansion

Let $\Phi \colon T \to S$ be the map that is the identity on $S$ and $\varphi$ on $Q^*$. The definitions give $\Phi(x \circ y) = \Phi(x) \Phi(y)$ for all $x, y \in T$. For $x, y, z \in T$ the product $(x \circ y) \circ z$ lies in $Q^*$ if and only if $x, y, z \in Q^*$ and the product $xyz$ of $Q$ is not $0$, and the same holds for $x \circ (y \circ z)$. In this case both products are $xyz$. Otherwise both lie in $S$, so that each of them is its own image under $\Phi$, and both are $\Phi(x) \Phi(y) \Phi(z)$. This gives the associative law. The other claims are read off from the definition. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the first volume of Clifford and Preston for ideal extensions that are given by a partial homomorphism, compare the statement with it and give the place.

## Depends on

- [An associative binary operation on a set](../../monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md)
- [Multiplication-closed subsets](../../submonoids-and-subsemigroups/subsemigroups/multiplication-closed-subsets.md)
- [Multiplication-preserving maps and group homomorphisms](../../group-homomorphism.md)

## Proof depends on

None.

## Related topics

- [Principal factors of a semigroup](principal-factors-of-a-semigroup.md)

## Sources

- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*, Volume I, Mathematical Surveys 7, American Mathematical Society, 1961 (not read; unverified).
- A. H. Clifford, *Extensions of semigroups*, *Transactions of the American Mathematical Society* 68 (1950), 165–173 (not read; unverified).
