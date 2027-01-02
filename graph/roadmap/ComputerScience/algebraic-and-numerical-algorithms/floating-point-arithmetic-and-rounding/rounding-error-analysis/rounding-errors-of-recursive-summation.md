# The sum of the rounding errors of recursive summation

Let $p\ge1$, $\varepsilon=2^{-p}$ and $n\ge1$ with $(n-1)\varepsilon<1$, and let $\gamma_k=k\varepsilon/(1-k\varepsilon)$. Let $\mathrm{fl}$ be rounding to nearest, ties to even, with $p$-bit significands, either with unbounded exponents or with gradual underflow, and let $h_1,\dots,h_n$ be numbers of the format. Put $p_1=h_1$ and, for $2\le i\le n$,

$$
p_i=\mathrm{fl}(p_{i-1}+h_i),\qquad q_i=(p_{i-1}+h_i)-p_i .
$$

Then $\sum_{i=1}^nh_i=p_n+\sum_{i=2}^nq_i$ and

$$
\sum_{i=2}^n|q_i|\le\gamma_{n-1}\sum_{i=1}^n|h_i| .
$$

## Depends on

- [Round to nearest, ties to even](../floating-point-rounding/fl.md)
- [Round to nearest, ties to even, with gradual underflow](../floating-point-rounding/fl-in.md)
- [The constant $\gamma_n$ of rounding error analysis](gamma.md)

## Proof depends on

- [Gradual underflow does not change the rounding of multiples of the least spacing](../floating-point-rounding/rounding-integer-multiples-of-the-least-spacing.md), for the relative error of each addition
- [Growth of $\gamma$ by one rounding](gamma-step.md)

## Related results

- [Forward error of recursive summation with gradual underflow](recursive-summation-with-gradual-underflow.md): the estimate asked for there follows, as the error $|p_n-\sum_ih_i|$ is at most $\sum_i|q_i|$

## Expansion

Look for the statement in a textbook on rounding error analysis and cite it with an exact locator.

## Sources

- T. Ogita, S. M. Rump and S. Oishi, *Accurate Sum and Dot Product*, *SIAM Journal on Scientific Computing* **26** (2005), no. 6, 1955–1988, <https://doi.org/10.1137/030601818>, Section 4 (not read; unverified): background, for the errors that TwoSum returns along a sum.
- The statement in this form and its proof are derived here.
