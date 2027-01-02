# Divisible modules over a discrete valuation ring

Let $A$ be a [discrete valuation ring](../../../valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md); a field does not count as a discrete valuation ring. Let $K$ be the field of fractions of $A$. An $A$-module $D$ is *divisible* if for every $d \in D$ and every $a \in A$ with $a \ne 0$ there is an element $u \in D$ with $au = d$.

Let $D$ be a divisible $A$-module. Then there are sets $I$ and $J$, which may be empty or infinite, such that $D$ is isomorphic to

$$\Bigl( \bigoplus_{i \in I} K \Bigr) \oplus \Bigl( \bigoplus_{j \in J} K/A \Bigr).$$

## Expansion

Since every ideal of $A$ is principal, Baer's criterion shows that divisible $A$-modules are injective. The torsion submodule $T$ of $D$ is divisible, so $D = T \oplus V$ with a divisible torsion-free module $V$. In $V$ division by nonzero elements of $A$ is unique, so $V$ is a vector space over $K$ and a direct sum of copies of $K$. Let $\pi$ generate the maximal ideal of $A$, and let $S$ be the submodule of the elements $t \in T$ with $\pi t = 0$. It is a vector space over the field $A/\pi A$; let $J$ be the index set of a basis of it. The elements $x \in K/A$ with $\pi x = 0$ form a vector space of dimension $1$ over $A/\pi A$. Since $T$ is injective, there is a homomorphism from the direct sum of the copies of $K/A$ with the indices in $J$ to $T$ that maps the elements annihilated by $\pi$ isomorphically onto $S$. Every nonzero torsion module over $A$ contains a nonzero element that is annihilated by $\pi$. So this homomorphism is injective. Its image is divisible, so it is a direct summand of $T$, and the complement contains no nonzero element annihilated by $\pi$ and is $0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Kaplansky's book for the structure of divisible modules over a principal ideal ring, compare the statement with it and give the place.

## Depends on

- [Discrete valuation rings](../../../valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)

## Proof depends on

- [Baer's criterion for injective modules](../../../../Algebra/modules/baer-criterion.md)
- [Torsion submodule](../../../../Algebra/modules/torsion-submodule.md)
- [Every vector space has a basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)

## Sources

- Irving Kaplansky, *Infinite Abelian Groups*, University of Michigan Press, 1954 (not read; unverified).
