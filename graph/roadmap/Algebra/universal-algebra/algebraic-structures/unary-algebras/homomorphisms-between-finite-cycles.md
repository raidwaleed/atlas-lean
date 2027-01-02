# Homomorphisms between finite cycles

For an integer $n \ge 1$ let $C_n$ be the set $\mathbb Z / n \mathbb Z$ with the unary operation $x \mapsto x + 1$. So $C_1$ is a single fixed point. A homomorphism $C_m \to C_n$ is a map $\varphi$ with $\varphi(x + 1) = \varphi(x) + 1$ for all $x \in C_m$.

Let $m, n \ge 1$ be integers. There is a homomorphism $C_m \to C_n$ if and only if $n$ divides $m$. If $n$ divides $m$, then there are exactly $n$ homomorphisms $C_m \to C_n$, one for each element $c$ of $\mathbb Z / n \mathbb Z$: the homomorphism $\varphi_c$ that sends the class of an integer $k$ modulo $m$ to the class of $k$ modulo $n$ plus $c$.

## Expansion

A homomorphism $\varphi$ sends the class of an integer $k \ge 0$ to $\varphi(0) + k$. For $k = m$ this gives $\varphi(0) = \varphi(0) + m$ in $\mathbb Z / n \mathbb Z$, so $n$ divides $m$, and $\varphi$ is determined by $c = \varphi(0)$. Conversely, if $n$ divides $m$, then the class of an integer modulo $n$ depends only on its class modulo $m$, so each $\varphi_c$ is well defined, and it commutes with the operation. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Jakubíková-Studenovská and Pócs for homomorphisms between cycles, compare the statement with it and give the place.

## Depends on

- [Algebras of a finite type](../../../algebraic-identities/undecidable-properties-of-finite-algebras/algebras-of-a-finite-type.md)

## Proof depends on

None.

## Related topics

- [Congruences of a finite cycle](congruences-of-a-finite-cycle.md)

## Sources

- D. Jakubíková-Studenovská and J. Pócs, *Monounary Algebras*, P. J. Šafárik University, Košice, 2009 (not read; unverified).
