# Least squared error of an affine approximation to a quadratic on an interval

Let $a\in\mathbb R$ and $h>0$, and let $p(x)=p_2x^2+p_1x+p_0$ with real coefficients. For every affine function $g(x)=\alpha x+\beta$ with $\alpha,\beta\in\mathbb R$,

$$
\int_a^{a+h}\bigl(p(x)-g(x)\bigr)^2\,dx\;\ge\;\frac{p_2^2\,h^5}{180},
$$

where the integral is the Lebesgue integral over the interval. Equality holds for exactly one affine $g$, so $p_2^2h^5/180$ is the minimum over all affine $g$. When $p_2=0$ the minimum is $0$, attained by $g=p$.

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Expansion

The statement is derived here. A good expansion compares it with the proof of Theorem 9 in the source below, with an exact locator.

## Sources

The statement and its proof are derived here; the proof is in the commit message.

- I. Safran and O. Shamir, *Depth-width tradeoffs in approximating natural functions with neural networks*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 2979–2987, proof of Theorem 9 (not read; unverified).
