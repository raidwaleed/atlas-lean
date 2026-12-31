# The primary decomposition of a finite ring

Let $R$ be a finite associative ring, not necessarily commutative and not necessarily with an identity element. For a prime number $p$ let

$$
R_p = \{x \in R : p^k x = 0 \text{ for some integer } k \ge 0\} .
$$

Then each $R_p$ is a two-sided ideal of $R$, and its order is the largest power of $p$ that divides $|R|$. Let $p_1, \dots, p_s$ be the different prime divisors of $|R|$, where $s = 0$ if $R = 0$. The map

$$
R_{p_1} \times \dots \times R_{p_s} \to R, \qquad (x_1, \dots, x_s) \mapsto x_1 + \dots + x_s ,
$$

is an isomorphism of rings, where the operations in the product are componentwise. Moreover, if $I_1, \dots, I_s$ are two-sided ideals of $R$ such that the order of $I_j$ is a power of $p_j$ for each $j$ and $R = I_1 + \dots + I_s$, then $I_j = R_{p_j}$ for each $j$.

## Expansion

The set $R_p$ is the $p$-primary part of the additive group of $R$, and this group is the direct sum of its primary parts. If $p^k x = 0$, then $p^k (rx) = 0$ and $p^k (xr) = 0$ for every $r \in R$, so $R_p$ is an ideal. For different primes $p$ and $q$ the product of an element of $R_p$ and an element of $R_q$ is in $R_p \cap R_q = 0$, so the additive isomorphism is multiplicative. For the last claim, $I_j$ is contained in $R_{p_j}$, and the orders show that the inclusions are equalities. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in McDonald's book for the decomposition of a finite ring into rings of prime power order, compare the statement with it, the case without an identity element included, and give the place.

## Depends on

- [Ring, not necessarily with an identity element](../../../../rings-and-fields/ring.md)

## Proof depends on

None.

## Sources

- B. R. McDonald, *Finite Rings with Identity*, Pure and Applied Mathematics 28, Marcel Dekker, 1974 (not read; unverified).
