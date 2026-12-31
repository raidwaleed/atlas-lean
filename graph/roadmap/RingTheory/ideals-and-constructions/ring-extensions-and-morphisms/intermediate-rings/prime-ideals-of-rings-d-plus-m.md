# Prime ideals of rings of the form D + M

Let $T$ be a commutative ring with identity, $k$ a subring of $T$ that is a field, and $M$ a maximal ideal of $T$ such that $T = k + M$. Let $D$ be a subring of $k$, and put

$$R = D + M = \{ d + m : d \in D, \ m \in M \},$$

which is a subring of $T$. All subrings contain the identity of $T$. Since $k \cap M = \{0\}$, each element of $R$ is $d + m$ for exactly one $d \in D$ and one $m \in M$.

1. The map $\mathfrak p \mapsto \mathfrak p + M$ is a bijection from the set of prime ideals of $D$ onto the set of prime ideals of $R$ that contain $M$. For prime ideals $\mathfrak p$ and $\mathfrak p'$ of $D$, one has $\mathfrak p \subseteq \mathfrak p'$ if and only if $\mathfrak p + M \subseteq \mathfrak p' + M$.
2. The map $Q \mapsto Q \cap R$ is a bijection from the set of prime ideals of $T$ that do not contain $M$ onto the set of prime ideals of $R$ that do not contain $M$. For two such prime ideals $Q$ and $Q'$ of $T$, one has $Q \subseteq Q'$ if and only if $Q \cap R \subseteq Q' \cap R$.
3. If $M$ is the only maximal ideal of $T$, then every prime ideal of $R$ contains $M$ or is contained in $M$.

## Expansion

The map $d + m \mapsto d$ is a surjective homomorphism $R \to D$ with kernel $M$, which gives the first item. For the second one, note that $M$ is an ideal of $T$ that is contained in $R$. If $P$ is a prime ideal of $R$ that does not contain $M$, then

$$Q = \{ t \in T : tM \subseteq P \}$$

is a prime ideal of $T$ that does not contain $M$, with $Q \cap R = P$, and it is the only prime ideal of $T$ whose intersection with $R$ is $P$. The formula also shows that a larger $P$ gives a larger $Q$. The third item follows from the second one, since $Q \subseteq M$ for every prime ideal $Q$ of $T$ in that case. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Brewer and Rutter for the prime ideals of $D + M$, compare the statement and its assumptions on $T$ with it and give the place.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)

## Proof depends on

- [The preimage of a prime ideal under a ring homomorphism is prime](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/preimage-of-prime-ideal.md)

## Related topics

- [Lifting adjacent primes across the projection kernel in a pullback along a surjective ring map](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/adjacent-primes-in-ring-pullbacks/lifting-a-crossing-pair.md)

## Sources

- J. W. Brewer and E. A. Rutter, *$D + M$ constructions with general overrings*, *Michigan Mathematical Journal* 23 (1976), 33–42 (not read; unverified).
- R. Gilmer, *Multiplicative Ideal Theory*, Marcel Dekker, 1972 (not read; unverified).
