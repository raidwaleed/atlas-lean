# Dirichlet's test for improper integrals

Let $a$ be a real number, let $a < \beta\le\infty$, and let $f,g:[a,\beta)\to\mathbb R$ be functions such that

- $f$ is Lebesgue integrable on $[a,b]$ for every $b\in[a,\beta)$, and there is a real number $M$ with $\left|\int_a^b f(x)\,dx\right|\le M$ for every $b\in[a,\beta)$;
- $g$ is monotone (nondecreasing or nonincreasing) on $[a,\beta)$, and $g(x)\to0$ as $x$ tends to $\beta$ from below.

Then $fg$ is Lebesgue integrable on $[a,b]$ for every $b\in[a,\beta)$, and the integrals

$$
\int_a^b f(x)g(x)\,dx
$$

converge to a real number as $b$ tends to $\beta$ from below.

## Expansion

If $g$ is nondecreasing, replace $g$ by $-g$. So let $g$ be nonincreasing; then $g\ge0$, since $g$ tends to $0$ at $\beta$. On an interval $[a,b]$ with $b < \beta$ the function $g$ is measurable with values in $[0,g(a)]$, hence $fg$ is integrable there. Put $F(x)=\int_a^x f(y)\,dy$ for $x\in[a,\beta)$, so that $|F|\le M$.

Let $a\le s\le t < \beta$. For $x\in[s,t]$ the number $g(x)$ is the length of the set of all $r\in[0,g(s))$ with $r < g(x)$. The function $(x,r)\mapsto f(x)$ is integrable on $[s,t]\times[0,g(s))$, and the set of all $(x,r)$ with $r < g(x)$ is measurable, so Fubini's theorem gives

$$
\int_s^t f(x)g(x)\,dx=\int_0^{g(s)}\left(\int_{E_r}f(x)\,dx\right)dr,
\qquad E_r=\{x\in[s,t]:g(x)>r\}.
$$

If $0\le r < g(s)$, then $s\in E_r$, and $E_r$ is an interval with left end point $s$, since $g$ is nonincreasing. With $c=\sup E_r\in[s,t]$ the inner integral is $F(c)-F(s)$, and its absolute value is at most $2M$. Hence

$$
\left|\int_s^t f(x)g(x)\,dx\right|\le 2M\,g(s).
$$

Now let $(b_n)$ be a nondecreasing sequence in $[a,\beta)$ with limit $\beta$, and put $I_n=\int_a^{b_n}f(x)g(x)\,dx$. For $m\ge n$ the bound gives $|I_m-I_n|\le2M\,g(b_n)$, which tends to $0$ as $n\to\infty$. So $(I_n)$ is a Cauchy sequence and has a real limit $I$. For $b_n\le b < \beta$ the same bound gives

$$
\left|\int_a^b f(x)g(x)\,dx-I\right|\le 2M\,g(b_n)+|I_n-I|,
$$

and the right-hand side tends to $0$ as $n\to\infty$. So the integrals converge to $I$ as $b$ tends to $\beta$ from below. This is a proof, and it is not part of the statement.

- Source-check: look in Zorich's book for the Abel–Dirichlet test for the convergence of an improper integral, compare the statement with it and give the place.

## Depends on

- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md), which for real functions is the Lebesgue integral

## Proof depends on

- [Measurability of nondecreasing functions](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/monotone-measurable.md), applied to $-g$
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Cauchy criterion for convergence on the real line](../../../../sequences-and-series/limits-of-real-sequences/cauchy-convergence.md)

## Sources

- V. A. Zorich, *Mathematical Analysis I*, Springer, 2004 (not read; unverified).
