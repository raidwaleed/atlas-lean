# First-order expansion of the Euler invariant variance for OU

Let $\theta>0$ and $\sigma>0$. For $0<h<2/\theta$ put

$$
v_h=\frac{\sigma^2}{\theta\,(2-\theta h)},\qquad v_\infty=\frac{\sigma^2}{2\theta} .
$$

Then

$$
\frac{v_h}{v_\infty}=1+\frac{\theta h}{2}+O(h^2)\qquad(h\downarrow0).
$$

See [Invariant law and bias of Euler for OU](euler-ou-invariant-law-bias.md) for the law with variance $v_h$, and [Stationary law of the Ornstein–Uhlenbeck process](../../ornstein-uhlenbeck-process/has-law-eval-2.md) for the law with variance $v_\infty$.

## Proof sketch

For $0<h<2/\theta$ the quotient is $v_h/v_\infty=2/(2-\theta h)$, and

$$
\frac{2}{2-\theta h}-1-\frac{\theta h}{2}=\frac{\theta^2h^2}{2(2-\theta h)} ,
$$

which lies between $0$ and $\theta^2h^2$ when $\theta h<1$.

## Sources

- T. J. Sargent and J. Stachurski, [“AR(1) Processes,” §§39.3–39.3.1, equations (39.4)–(39.5) and “Stationary distributions”](https://intro.quantecon.org/ar1_processes.html#stationarity-and-asymptotic-stability). For $|a|<1$ the stationary variance is $c^2/(1-a^2)$; with $a=1-\theta h$ and $c^2=\sigma^2h$ this is $v_h$.
- S. Särkkä and A. Solin, [*Applied Stochastic Differential Equations*, example 6.8, printed p. 91, equations (6.73)–(6.75)](https://users.aalto.fi/~asolin/sde-book/sde-book.pdf#page=99), Cambridge University Press, 2019. The continuous stationary variance is $q/(2\lambda)$, here $\sigma^2/(2\theta)$.
