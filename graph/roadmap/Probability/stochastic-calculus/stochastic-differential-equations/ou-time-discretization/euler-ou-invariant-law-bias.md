# Invariant law and bias of Euler for OU

Let $\theta>0$, $\sigma>0$ and $h>0$, and put $a=1-\theta h$. For a Borel probability measure $\mu$ on $\mathbb R$ let $L_h\mu$ be the [one-step law](euler-ou-one-step-law.md) of the Euler scheme for $dX_t=-\theta X_t\,dt+\sigma\,dW_t$ with step $h$: the law of $aY+\sigma Z$, where $Y$ has law $\mu$ and $Z$ is independent of $Y$ with the normal law $\mathcal N(0,h)$. The measure $\mu$ is *invariant* for the scheme when $L_h\mu=\mu$.

The condition $0<\theta h<2$ holds if and only if $|a|<1$. Suppose that $\theta h<2$. Then $\theta(2-\theta h)>0$, and the scheme has exactly one invariant probability measure, namely

$$
\mu_h=\mathcal N(0,v_h),\qquad v_h=\frac{\sigma^2}{\theta\,(2-\theta h)} .
$$

Its mean is $0$ and its variance is $v_h$. Compared with $v_\infty=\sigma^2/(2\theta)$, the relative variance bias is

$$
\frac{v_h-v_\infty}{v_\infty}=\frac{\theta h}{2-\theta h}>0 .
$$

See [First-order expansion of the Euler invariant variance for OU](euler-ou-invariant-variance-expansion.md) for the ratio $v_h/v_\infty$ as $h\downarrow0$, and [Variance of Euler for OU outside the stable range](euler-ou-variance-outside-the-stable-range.md) for the scheme from a deterministic start when $\theta h\ge2$.

## Remarks

- The number $v_\infty$ is the variance of the [stationary law of the Ornstein–Uhlenbeck process](../../ornstein-uhlenbeck-process/has-law-eval-2.md) with rate $\theta$ and noise amplitude $\sigma$, which is $\mathcal N(0,v_\infty)$. So for $\theta h<2$ the scheme has the exact invariant mean $0$ and too large an invariant variance.
- Let $\theta h<2$ and let $(Y_n)$ be the scheme from a deterministic start $x_0$. Convergence of the law of $Y_n$ to $\mu_h$ follows from the [finite-step mean and variance](euler-ou-transient-mean-and-variance.md), because $a^nx_0\to 0$ and $\sum_{k<n}a^{2k}\to 1/(1-a^2)$.
- The theorem concerns this linear scalar scheme only. It does not assert geometric ergodicity of Euler schemes for general SDEs. In particular, no convergence rate in total variation or any other metric is claimed here.

These remarks are not part of the formal statement.

*Outside the stable range.* From a deterministic start, if $a\le -1$ then $a^{2k}\ge 1$ for every $k\ge 0$, which gives the lower bound $\operatorname{Var}(Y_n)=\sigma^2h\sum_{k=0}^{n-1}a^{2k}\ge n\sigma^2h$. This bound diverges because $\sigma^2h>0$.

The characteristic-function argument for uniqueness also covers $a=0$, where $\theta h=1$ and $\varphi(u)=e^{-\sigma^2hu^2/2}$ follows immediately. It covers $-1<a<0$ as well.

## Proof sketch

Let $\theta h<2$, so that $|a|<1$.

*Existence.* Let $Y\sim\mathcal N(0,v)$ be independent of $Z$. Then $aY+\sigma Z\sim\mathcal N(0,a^2v+\sigma^2h)$. The fixed-point equation $v=a^2v+\sigma^2h$ has the unique solution $v=\sigma^2h/(1-a^2)$ because $1-a^2>0$. Since $1-a^2=\theta h(2-\theta h)$, this solution is $v_h$.

*Uniqueness.* Let $\mu$ be any invariant probability measure and let $\varphi$ be its characteristic function. Invariance and independence give

$$
\varphi(u)=\varphi(au)\,e^{-\sigma^2hu^2/2},\qquad u\in\mathbb{R}.
$$

Iterating this identity $n$ times gives

$$
\varphi(u)=\varphi(a^nu)\exp\!\Bigl(-\tfrac{\sigma^2hu^2}{2}\sum_{k=0}^{n-1}a^{2k}\Bigr).
$$

Since $|a|<1$, we have $a^nu\to 0$. Because $\varphi$ is continuous with $\varphi(0)=1$, letting $n\to\infty$ yields $\varphi(u)=e^{-v_hu^2/2}$. Hence $\mu=\mu_h$.

*Bias.* Divide $v_h$ by $v_\infty$ to get $v_h/v_\infty=2/(2-\theta h)$. Subtracting $1$ gives $\theta h/(2-\theta h)$.

*Transient moments.* With independent standard normals $\xi_j$ representing the standardized increments, unrolling the recursion from $Y_0=x_0$ gives

$$
Y_n=a^nx_0+\sigma\sqrt{h}\sum_{j=1}^{n}a^{\,n-j}\xi_j ,
$$

so $Y_n\sim\mathcal{N}\bigl(a^nx_0,\ \sigma^2h\sum_{k=0}^{n-1}a^{2k}\bigr)$. These are the finite-step mean and variance formulas.

## Sources

- T. J. Sargent and J. Stachurski, [“AR(1) Processes,” §§39.3–39.3.1, equations (39.4)–(39.5) and “Stationary distributions”](https://intro.quantecon.org/ar1_processes.html#stationarity-and-asymptotic-stability). For $|a|<1$ the stationary law is Gaussian with variance $c^2/(1-a^2)$; §39.3.1 explicitly states that no other distribution on the real line is invariant. Here $a=1-\theta h$ and $c^2=\sigma^2h$.
- S. Särkkä and A. Solin, [*Applied Stochastic Differential Equations*, example 6.8, printed p. 91, equations (6.73)–(6.75)](https://users.aalto.fi/~asolin/sde-book/sde-book.pdf#page=99), Cambridge University Press, 2019. The continuous stationary variance is $q/(2\lambda)$, here $\sigma^2/(2\theta)$. Substitution in the two sourced variance formulas gives the relative bias on this page.

## Related topics

- [One-step law of the Euler scheme for centred OU](euler-ou-one-step-law.md)
- [Euler update for OU with an independent Brownian increment](euler-ou-update-with-an-independent-increment.md)
