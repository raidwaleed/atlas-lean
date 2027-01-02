# Removing a ramified prime from a pair of ideals

Let $K$ be imaginary quadratic of odd discriminant $D$, $C$ its ideal class group and $P=[\mathfrak p]$ for $(p)=\mathfrak p^2$ with $p$ prime. For $A,B\in C$ let $r_A(a)$ count integral ideals of absolute norm $a$ in class $A$, and $R_{\{B\}}(a)$ those in the coset $BC^2$, where $C^2=\{x^2:x\in C\}$.

For positive integers $m,N,n$ with $p\mid n$ and $nN<m|D|$, put $a=m|D|-nN$. The number of pairs of integral ideals satisfying

$$\mathbf N\mathfrak c=a,\quad [\mathfrak c]=A,\qquad \mathbf N\mathfrak c'=n,\quad [\mathfrak c']\in BC^2$$

is $r_A(a)R_{\{BP\}}(n/p)$. Both ideals in each pair are divisible by $\mathfrak p$.

## Depends on

- [Decomposition of rational primes in a quadratic field](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md): the ramified case.
- [Galois group of a ring class field](../../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field-galois-group.md): use the ideal class group for $\mathcal O=\mathcal O_K$.
- [Absolute norm of an ideal](../../../../RingTheory/dedekind-domains/ideal-absolute-norm.md)
- [Theta series of an ideal class](../../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md): the meaning of $r_A(a)$ for $a>0$.
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [The ring of integers of a number field is a Dedekind domain](../../../algebraic-number-theory/number-fields-embeddings/ring-of-integers-dedekind.md)
- [Unique factorisation of ideals in a Dedekind domain](../../../../RingTheory/dedekind-domains/ideal-unique-factorization.md)
- [Bound on the number of ideals of bounded norm, integer threshold](../../../algebraic-number-theory/discriminants-ramification/counting-ideals-of-bounded-norm/card-nonzero-abs-norm-le.md)
- [Cardinality of the Cartesian product of two finite sets](../../../../SetTheory/finite-sets/cartesian-products-of-finite-families/card-product.md)
- Mathlib, `Ideal.exists_isMaximal_dvd_of_dvd_absNorm'`: a prime dividing the norm yields an ideal factor above that prime.

## Expansion

Since $p\mid D$ and $p\mid n$, both positive norms are multiples of $p$. In each case a prime ideal over $p$ divides the ideal, and $\mathfrak p$ is the only one. Write $\mathfrak c'=\mathfrak p\mathfrak b$ uniquely. Its norm is $p\mathbf N\mathfrak b$ and its class is $P[\mathfrak b]$. Since $P^{-1}=P$, division by $\mathfrak p$ takes the second condition bijectively to norm $n/p$ and genus $BP C^2$. The first ideal is counted without dividing it. The two choices are independent and finite.

## Sources

- The argument is derived here.
- Mathlib, [`Ideal.exists_isMaximal_dvd_of_dvd_absNorm'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Norm/AbsNorm.lean#L586-L590).
