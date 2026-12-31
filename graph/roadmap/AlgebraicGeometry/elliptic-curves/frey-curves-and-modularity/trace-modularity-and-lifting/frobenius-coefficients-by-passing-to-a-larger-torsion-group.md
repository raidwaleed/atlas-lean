# Frobenius coefficients by passing to a larger torsion group

Let $E$ be an elliptic curve over $\mathbb F_\ell$ for a prime $\ell$, let $\pi$ raise coordinates to the $\ell$th power and put $t=\ell+1-\#E(\mathbb F_\ell)$. For every integer $n>1$ prime to $\ell$, the action of $\pi$ on $E[n](\overline{\mathbb F}_\ell)$ has characteristic polynomial

$$\det(TI-\pi\mid E[n])=T^2-tT+\ell\quad\text{over }\mathbb Z/n\mathbb Z.$$

This includes levels at which $\pi$ acts by a scalar.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- An elliptic Weierstrass equation over a field has nonzero discriminant and conversely (Mathlib, `WeierstrassCurve.IsElliptic`).
- [Frobenius trace](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [Isogenies and integer multiplication](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [The coordinate Frobenius and its degree](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)
- [Characteristic polynomial on a free module of rank two](../../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/charpoly-of-finrank-eq-two.md)

## Proof depends on

- [Structure of prime-power torsion](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md), including its conclusion for every level prime to the characteristic.
- [The quadratic relation for Frobenius on an elliptic curve](../../elliptic-curves-over-finite-fields/supersingular-elliptic-curves/frobenius-quadratic-relation.md)
- [Cayley–Hamilton identity for $2 \times 2$ matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/commutators-and-small-matrix-identities/mul-self-eq-trace-smul-sub-det-smul-one.md)
- [The dual isogeny](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/dual-isogeny.md)
- [Composition, sum and double-dual rules for dual isogenies](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/properties-of-the-dual-isogeny.md)
- [Separability of integer multiplication](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/separability-of-multiplication-by-m.md)
- [Factorization through a separable isogeny with contained kernel](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/factorization-through-a-separable-isogeny.md)
- [Bézout coefficients give modular inverses](../../../../NumberTheory/congruences/congruences-modular-arithmetic/modular-inverses-from-the-euclidean-algorithm/bezout-coeffs-are-inverses.md)
- [Bézout identity](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md)

## Expansion

Write $|t^2-4\ell|=\ell^j b$ with $\ell\nmid b$. This is nonzero because a prime is not a square. Work at $M=nb$. Subtract the two quadratic relations on $E[M]$ to get $u\pi=[v]$, with $u$ the trace error and $v$ the determinant error. To dualize this equality on torsion, first factor $[u]\pi-[v]$ through $[M]$. This gives $u\widehat\pi=[v]$ on the same group. Use $\widehat\pi=[t]-\pi$ and $(2\pi-[t])^2=[t^2-4\ell]$ to show $M\mid u(t^2-4\ell)$. Cancel $b$ in the integers, not in the coefficient ring. Reduce both coefficients to level $n$ using a basis multiplied by $b$.

## Sources

- The statement and argument are derived here.
