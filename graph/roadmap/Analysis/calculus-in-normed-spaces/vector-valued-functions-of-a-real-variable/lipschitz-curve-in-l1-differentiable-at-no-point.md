# A Lipschitz curve in $L^1([0,1])$ that is differentiable at no point

Let $L^1([0,1])$ be the [space](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) of the Lebesgue integrable functions $u : [0,1] \to \mathbb{R}$, up to equality almost everywhere, with the norm $\|u\|_1 = \int_0^1 |u(x)|\,dx$. For $t \in [0,1]$ let $\gamma(t) \in L^1([0,1])$ be the class of the function that is $1$ on $[0,t]$ and $0$ on $(t,1]$. Then

$$
\|\gamma(s) - \gamma(t)\|_1 = |s - t| \qquad \text{for all } s, t \in [0,1],
$$

and there is no $t \in [0,1]$ for which the difference quotients

$$
\frac{\gamma(s) - \gamma(t)}{s - t} \qquad (s \in [0,1],\ s \ne t)
$$

converge in the norm of $L^1([0,1])$ as $s \to t$.

## Expansion

For $s < t$ the function $\gamma(t) - \gamma(s)$ is the indicator function of $(s,t]$, whose integral is $t - s$. This gives the equation for the norm.

Let $t \in [0,1]$ and write $q_h = (\gamma(t+h) - \gamma(t))/h$ for the real numbers $h \ne 0$ with $t + h \in [0,1]$.

Suppose first that $t < 1$, and let $0 < h \le 1 - t$. Then $q_h$ is $1/h$ on $(t, t+h]$ and $0$ elsewhere, and $q_{h/2}$ is $2/h$ on $(t, t + h/2]$ and $0$ elsewhere. So $|q_h - q_{h/2}|$ is $1/h$ on $(t, t+h]$ and $0$ elsewhere, and $\|q_h - q_{h/2}\|_1 = 1$.

Suppose now that $t = 1$, and let $0 < h \le 1$. Then $q_{-h}$ is $1/h$ on $(1-h, 1]$ and $0$ elsewhere, and in the same way $\|q_{-h} - q_{-h/2}\|_1 = 1$.

If the difference quotients had a limit at $t$, then $\|q_h - q_{h/2}\|_1$ in the first case, and $\|q_{-h} - q_{-h/2}\|_1$ in the second case, would tend to $0$ as $h$ decreases to $0$. So there is no limit. This is the proof, and it is not part of the statement.

- Source-check: look in Diestel and Uhl's book for an example of a Lipschitz function with values in $L^1([0,1])$ that is differentiable at no point, compare the statement with it and give the place.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the case $p = 1$ for real functions and Lebesgue measure on $[0,1]$.
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

None.

## Related topics

- [An absolutely continuous curve on $[a,b]$ in a reflexive Banach space is differentiable almost everywhere and is its value at $a$ plus the integral of its derivative](absolutely-continuous-curve-in-a-reflexive-banach-space.md)

## Sources

- J. Diestel and J. J. Uhl, *Vector Measures*, Mathematical Surveys 15, American Mathematical Society, 1977 (not read; unverified).
