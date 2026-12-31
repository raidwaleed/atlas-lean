# Exact image and invariant factors of a residue-class value table

Fix a prime $p$, integers $n,m\ge1$ and an integer $0\le j < p$. Put $R=\mathbb Z/p^n\mathbb Z$. The first $m$ values on the progression $j+p\mathbb Z$ define the evaluation map

$$
E_m:\mathbb Z[X]\longrightarrow R^m,\qquad
E_m(f)=\bigl(f(j+pt)\bmod p^n\bigr)_{0\le t < m}.
$$

For a table $y=(y_0,\ldots,y_{m-1})\in R^m$, take forward differences in $R$: $(\Delta y)_t=y_{t+1}-y_t$ for adjacent entries, and $\Delta^0 y=y$. Write $e_i=i+v_p(i!)$, where $v_p$ counts factors of $p$ in a positive integer and $0!=1$.

A table occurs as $E_m(f)$ for an integer-coefficient polynomial if and only if

$$
(\Delta^i y)_0\in p^{\min(n,e_i)}R\qquad (0\le i < m).
$$

Thus $y_0$ is unrestricted. If $e_i\ge n$, the corresponding difference must vanish. The map $y\mapsto((\Delta^i y)_0)_{0\le i < m}$ identifies the additive image with the direct sum of the indicated ideals. In particular,

$$
\operatorname{im} E_m\cong\bigoplus_{i=0}^{m-1}\mathbb Z/p^{\max(n-e_i,0)}\mathbb Z.
$$

An exponent of zero gives a trivial factor. Reading the nontrivial factors in reverse index order gives their orders in divisibility order. This is not an assertion of a ring decomposition.

## Depends on

- [Polynomials in one variable](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Integers modulo a natural number](../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/integers-modulo-a-natural-number.md)
- [The $p$-adic valuation on integers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)

## Proof depends on

- [Uniqueness of quotient and remainder for a monic divisor](../../univariate-polynomial-arithmetic/monic-division-uniqueness.md), for the monic product over the sample points.
- [Binomial coefficients by recursion](../../../zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/binomial-coefficient-recursion.md), for differences of binomial columns.
- [The falling factorial of full length](full-falling-factorial.md)
- [A residue is a unit exactly when its representative is coprime to the modulus](../../polynomial-maps-between-affine-spaces/null-polynomials-modulo-an-integer/unit-residue-criterion.md), for the part of $p^i i!$ prime to $p$.

## Sources

The table criterion and additive decomposition are derived here. For the spaced products used in the proof:

- G. Peruginelli, [*Primary decomposition of the ideal of polynomials whose fixed divisor is divisible by a prime power*](https://arxiv.org/pdf/1304.7450v3), *Journal of Algebra* 398 (2014), 227–242, arXiv:1304.7450v3, Definition 3.1, p. 13 (not read; unverified).
