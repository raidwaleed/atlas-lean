# A multiplicity criterion for the inert induction parameter

Let $\ell\ge 1$ be an integer and let $\zeta$ be a primitive $\ell$th root of unity in $\mathbb C$. For a finite multiset $C$ of nonzero complex numbers, let $C^{[\ell]}$ denote the multiset obtained by raising each entry to the power $\ell$, retaining repetitions. Write $cC$ for the multiset obtained by multiplying each entry by a nonzero scalar $c$, and $\sqcup$ for union with multiplicities added.

Let $A,B,T$ be such multisets with $T^{[\ell]}=A$. Then the inert induction formula for the diagonal entries,

$$
B=\bigsqcup_{j=0}^{\ell-1}\zeta^j T,
$$

holds if and only if

$$
\zeta B=B\qquad\text{and}\qquad
B^{[\ell]}=\bigsqcup_{j=0}^{\ell-1} A.
$$

In particular the formula is independent of the choice of $T$, even when several entries of $A$ coincide.

## Depends on

- [The primitive root condition](../../../../GroupTheory/semigroups-and-monoids/powers-torsion-and-roots-of-unity/primitive-roots-of-unity/the-primitive-root-condition.md)
- [Automorphic induction at unramified places in prime degree](automorphic-induction-parameters.md), for the inert formula in the prime-degree case

## Proof depends on

- [Distinct powers below the order](../../../../Algebra/zeros-of-polynomials/taylor-expansion-and-double-roots/repeated-roots-of-new-polynomial-pell-factors/distinct-powers-below-the-order.md), for the distinct scalar multiples of a nonzero entry
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), for the size of a fibre of the power map

## Expansion

Formalize the multiplicity comparison for a single fibre, allowing repeated entries and the empty multiset. The local calculation does not require primality.

## Sources

- The criterion and its proof are derived here.
