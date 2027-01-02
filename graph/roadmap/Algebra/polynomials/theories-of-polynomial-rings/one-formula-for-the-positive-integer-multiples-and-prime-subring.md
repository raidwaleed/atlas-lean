# One formula for the positive integer multiples and prime subring

Let $R$ range over commutative rings with identity and $0\ne 1$ whose only nilpotent is $0$ and whose only idempotents are $0$ and $1$. Write $S=R[X]$ for the polynomial ring in one indeterminate. Use the first-order language $(0,1,+,\cdot)$ with equality and no parameters, in particular no constant for $X$.

**Theorem (Barone–Caro–Naziazeno).** There is a single formula $\Omega(t)$, independent of $R$, such that in every such $S$

$$
\{t\in S:S\models\Omega(t)\}=\{n\cdot 1_S:n\ge 1\},
$$

where $n$ ranges over the positive integers and $n\cdot 1_S$ denotes repeated addition. The prime subring, the smallest subring containing $1_S$, is defined uniformly by

$$
\Omega(t)\ \lor\ t=0\ \lor\ \exists u\;(\Omega(u)\land u+t=0).
$$

By the [additive order of one](../../rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md), the multiples of $1_S$ are indexed by residues modulo the characteristic when it is positive, and by distinct integers in characteristic zero. In positive characteristic the positive multiples already include zero and every additive inverse of a positive multiple. In characteristic zero they exclude zero and all negative multiples.

## Depends on

- [Commutative ring with identity](../../rings-and-fields/commutative-ring-with-identity.md)
- [Idempotent element](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)
- [Polynomials in one variable](../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Subring containing the identity](../../rings-and-fields/subring-with-identity.md)
- [Definability by a formula](../../../Logic/model-theory/first-order-structures-and-their-theories/definability-with-parameters/a-set-presented-by-a-formula-with-named-paramete.md), with the parameter set empty.
- [Characteristic and the additive order of one](../../rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The coefficient rings include integral domains but also rings with zero divisors, such as $\mathbb Q[s,t]/(st)$ (Barone, Caro and Naziazeno, arXiv:1703.08266v7, Sections 4.2 and 6.5) (not read; unverified). In characteristic zero the prime subring gives a copy of the ordinary ring of integers with its operations, not just a translation of sentences.

One formula defines the positive multiples when each nonzero element of the integer image is a unit, and another does so when $R$ is a nonfield of characteristic zero. A ring sentence $\Xi$ selects an applicable definition. The sentence and both formulas are parameter-free. Writing the two formulas as $\Theta$ and $\Upsilon$, the combination is $(\neg\Xi\land\Theta(t))\lor(\Xi\land\Upsilon(t))$.

## Related results

- [Univariate polynomial rings over reduced indecomposable rings have undecidable theories](univariate-polynomial-rings-over-reduced-indecomposable-rings-have-undecidable-theories.md)

## Sources

- Marco Barone, Nicolás Caro and Eudes Naziazeno, *Uniform definability of integers in reduced indecomposable polynomial rings*, The Journal of Symbolic Logic 85 (2020), no. 4, 1376–1402, https://doi.org/10.1017/jsl.2020.50; longer manuscript arXiv:1703.08266v7, *Interpretability and uniform definability of integers, and undecidability of reduced indecomposable polynomial rings*, Section 2 and Theorem 6.11, for the uniform definition of the positive multiples and its case distinction (not read; unverified).
