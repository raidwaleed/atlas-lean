# The real Lotka root and the replacement threshold

Let $\varphi\ge 0$ be measurable on $[0,\infty)$, not almost everywhere zero, with [all exponential moments finite](net-maternity-exponential-moments.md). Write $R_0=\int_0^\infty\varphi(a)\,da$ for the net reproduction ratio. There is exactly one real $r$ satisfying

$$
\int_0^\infty e^{-ra}\varphi(a)\,da=1.
$$

The sign of this growth rate is determined by replacement:

$$
r>0\iff R_0>1,\qquad r=0\iff R_0=1,\qquad r<0\iff R_0<1.
$$

## Proof sketch

Let $f(s)=\int_0^\infty e^{-sa}\varphi(a)\,da$ be the [Lotka transform](../../matrix-population-models/char-fun.md). By its [shape](lotka-transform-on-the-real-line.md), $f$ is continuous and strictly decreasing on $\mathbb R$, tends to $+\infty$ at $-\infty$ and to $0$ at $+\infty$. So the [intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md) gives a real $r$ with $f(r)=1$, and $r$ is unique because $f$ is strictly decreasing.

The [value at zero](../../matrix-population-models/char-fun-zero.md) is $f(0)=R_0$. As $f$ is strictly decreasing and $f(r)=1$, we have $r>0$ exactly when $f(0)>1$, $r=0$ exactly when $f(0)=1$, and $r<0$ exactly when $f(0)<1$.

## Sources

- ATLAS, `library/Domains/Biology/Ecology/LotkaCharacteristicRoot.lean`, `charFun` and `sign_of_charFun_eq_one`, for the transform and the convention for $R_0$. The result without a last reproductive age is derived here.
