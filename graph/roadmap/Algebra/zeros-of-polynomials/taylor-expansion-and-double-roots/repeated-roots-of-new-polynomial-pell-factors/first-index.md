# A repeated root at the first Pell index

Fix a nonconstant nonsquare $D\in\mathbb C[t]$ admitting a fundamental solution $(u,v)$ of $u^2-Dv^2=1$, with $v\ne0$ of least possible degree. At $n=1$ the new part is $v$. If $(t-\alpha)^2$ divides $v(t)$, then $u(\alpha)\in\{1,-1\}$ and $(t-\alpha)^3$ divides $u'(t)$.

This is a divisibility assertion, not an exact multiplicity formula for the root of $v$. There is no primitive cosine parameter at this index.

## Proof sketch

Once the first new part is identified with $v$, the two divisibility lemmas take a square factor of $v$ to a fourth-power factor of $u^2-1$ and then to a cubic factor of $uu'$. The fourth-power divisibility also gives $u(\alpha)=\pm1$, so $t-\alpha$ does not divide $u$ and the cube divides $u'$.

## Depends on

- [The polynomial Pell sequence from a fundamental solution](solution-sequence.md)
- [Factors appearing for the first time in a Pell solution](new-part.md)

## Proof depends on

- [The polynomial Pell sequence from a fundamental solution](solution-sequence.md)
- [Fourth-power divisibility at a repeated root of the first Pell term](first-pell-fourth-power-divisibility.md)
- [Cubic divisibility of the Pell derivative product](pell-derivative-product-divisibility.md)
- [The factor theorem for a linear polynomial](../../../polynomials/univariate-polynomial-arithmetic/factor-theorem.md)
- [Bézout’s identity for a greatest common divisor](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md) and `IsCoprime.dvd_of_dvd_mul_left`

## Sources

- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://arxiv.org/pdf/2101.12180v1), Proc. Amer. Math. Soc. 150 (2022), 3771–3785; arXiv:2101.12180v1, §2.2, first case in the proof of Theorem 2.3, pp. 8–9.
