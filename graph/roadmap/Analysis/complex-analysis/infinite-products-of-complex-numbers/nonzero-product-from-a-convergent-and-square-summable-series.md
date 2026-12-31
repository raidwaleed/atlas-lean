# Convergence of a product of nonzero complex factors $1+a_n$ to a nonzero limit when $\sum a_n$ and $\sum|a_n|^2$ converge

Let $(a_n)_{n\ge1}$ be a sequence of complex numbers with $a_n\ne-1$ for every $n$. Suppose that the partial sums $\sum_{n=1}^{N}a_n$ have a limit in $\mathbb C$ as $N\to\infty$, and that $\sum_{n\ge1}|a_n|^2<\infty$. Then the products $\prod_{n=1}^{N}(1+a_n)$ tend to a nonzero complex number as $N\to\infty$.

The series $\sum_{n\ge1}|a_n|$ is not assumed to converge.

## Expansion

*An estimate.* Let $a\in\mathbb C$ with $|a|\le1$. The exponential series gives

$$
(1+a)e^{-a}=1+\sum_{k=1}^{\infty}(-1)^{k-1}\left(\frac1{(k-1)!}-\frac1{k!}\right)a^k.
$$

The term with $k=1$ is $0$, and for $k\ge2$ we have $|a|^k\le|a|^2$. The sum of $\frac1{(k-1)!}-\frac1{k!}$ over $k\ge2$ telescopes to $1$. Hence $|(1+a)e^{-a}-1|\le|a|^2$.

*A product that converges absolutely.* Put $b_n=(1+a_n)e^{-a_n}-1$. Since $\sum|a_n|^2$ converges, $|a_n|\le1$ for all but finitely many $n$, and for these $n$ we have $|b_n|\le|a_n|^2$. So $B=\sum_{n\ge1}|b_n|$ is finite. The products $\prod_{n=1}^{N}(1+|b_n|)$ are nondecreasing in $N$ and at most $e^{B}$, so they have a finite limit. This is absolute convergence of the infinite product of the factors $1+b_n$, so the products $\prod_{n=1}^{N}(1+b_n)$ have a limit $Q$ in $\mathbb C$. An absolutely convergent product can have the limit $0$ only if one of its factors is $0$. Here $1+b_n=(1+a_n)e^{-a_n}\ne0$ for every $n$, so $Q\ne0$.

*Conclusion.* Let $S$ be the limit of $\sum_{n=1}^{N}a_n$. By the addition law and the continuity of the exponential,

$$
\prod_{n=1}^{N}(1+a_n)=\exp\Bigl(\sum_{n=1}^{N}a_n\Bigr)\prod_{n=1}^{N}(1+b_n)\longrightarrow e^{S}Q\ne0.
$$

This proof is not part of the statement.

- Source-check: look in Knopp's book for the products of factors $1+a_n$ with $\sum a_n$ and $\sum|a_n|^2$ convergent, compare the statement with it and give the place.

## Depends on

- [Modulus of a complex number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

- [Complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential.md): its power series.
- [Addition law for the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Reciprocal of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/reciprocal-of-the-complex-exponential.md): so the exponential has no zero.
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): so the exponential is continuous.
- [Linear lower bound for the exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): it gives $\prod_{n=1}^{N}(1+|b_n|)\le e^{B}$.
- [Convergence criterion for monotone real sequences](../../sequences-and-series/limits-of-real-sequences/monotone-convergence.md)
- [Terms of a convergent series tend to zero](../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum-tendsto-zero.md): for the series of the $|a_n|^2$.
- [Comparison test for summable families](../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/comparison-test-for-summable-families.md): $\sum|b_n|$ is finite, by comparison with $\sum|a_n|^2$ for all but finitely many $n$.
- [The logarithmic series of an absolutely convergent product](logarithmic-representation-in-the-right-half-plane.md): the partial products of an absolutely convergent product converge.
- [An absolutely convergent complex product can vanish only at a zero factor](a-zero-limit-requires-a-zero-factor.md)

## Sources

- K. Knopp, *Theory and Application of Infinite Series*, 2nd English ed., Blackie & Son, 1951 (not read; unverified).
