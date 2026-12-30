# Andréief identity for determinants of moments

Let $(X,\mu)$ be a σ-finite measure space, $n\ge1$, and let $f_1,\dots,f_n,g_1,\dots,g_n:X\to\mathbb R$ be measurable with every product $f_ig_j$ integrable. On $X^n$ with the product measure $\mu^n$ put

$$
F(s)=\det\big[f_i(s_j)\big]_{i,j=1}^n\,\det\big[g_i(s_j)\big]_{i,j=1}^n .
$$

Then $F$ is $\mu^n$-integrable and

$$
\det\Big[\int_Xf_ig_j\,d\mu\Big]_{i,j=1}^n=\frac1{n!}\int_{X^n}F\,d\mu^n .
$$

## Depends on

- [Measure of a box in a finite product](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/measure-pi-pi.md): the finite product measure $\mu^n$.

## Proof depends on

- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): expansion of both determinants over permutations.
- [Bochner integral](../nonnegative-lebesgue-integral/lebesgue-integral/integral.md): integrability as a finite integral of the absolute value.
- [Tonelli for products](products-of-measures-with-densities/lintegral-fintype-prod-eq-prod.md): integrals of products $\prod_jh_j(s_j)$ of nonnegative functions.
- [Integral of a nonnegative integrable function](../nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): real integrals of nonnegative integrable functions as extended integrals.
- [Additivity of the integral of integrable functions](../nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): linearity of the integral over the finite expansion.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here. This is the classical Andréief identity; the derivation here is independent.
