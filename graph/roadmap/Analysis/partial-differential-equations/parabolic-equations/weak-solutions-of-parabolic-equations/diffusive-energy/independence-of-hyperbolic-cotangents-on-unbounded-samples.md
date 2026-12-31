# Independence of hyperbolic cotangents on unbounded samples

Let $L$ be a finite set of positive real numbers and let $b_\lambda\in\mathbb R$
for each $\lambda\in L$. Suppose that for every $M>0$ there is a real $z>M$ such that

$$
\sum_{\lambda\in L} b_\lambda\coth(\lambda z)=0.
$$

Then $b_\lambda=0$ for every $\lambda\in L$. No restriction on ratios of lengths is needed.

## Depends on

- [Complex hyperbolic cotangent as a quotient](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cotangent-as-a-quotient.md), at positive real arguments.
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Complex hyperbolic sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md), [reciprocal of the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/reciprocal-of-the-complex-exponential.md) and the [linear lower bound for the exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md), for $e^x>1$ and $\sinh x>0$ when $x>0$.
- [Exponential formula for the complex hyperbolic cotangent](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cotangent-in-exponential-form.md)
- [Addition law for the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md), to separate the factor $e^{2(\lambda-\mu)z}$ for $\lambda>\mu$.
- [Sets of largest terms exist](../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/exists-card-eq-forall-le.md), applied to the negatives of the lengths with nonzero coefficients, selecting one term.
- [Termwise comparison of finite sums](../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md), applied to both signs of each term to bound the absolute value of the sum.
- A fixed real number whose absolute value is at most $C/z$ for arbitrarily large positive $z$, with $C$ fixed and nonnegative, is zero.

## Expansion

Separate the estimate for the sum of the coefficients from the estimate for the coefficient at the smallest length in the support.

## Sources

The argument is derived here.
