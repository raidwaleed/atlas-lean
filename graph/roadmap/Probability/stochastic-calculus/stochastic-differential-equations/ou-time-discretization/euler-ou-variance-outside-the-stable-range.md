# Variance of Euler for OU outside the stable range

Let $\theta>0$, $\sigma>0$ and $h\ge0$ with $\theta h\ge2$, and put $a=1-\theta h$. Let $(\Delta W_k)_{k\ge0}$ be independent random variables, each with the normal law $\mathcal N(0,h)$, let $y\in\mathbb R$, and let $(Y_n)_{n\ge0}$ be the Euler scheme for $dX_t=-\theta X_t\,dt+\sigma\,dW_t$ with step $h$ from the deterministic start $y$:

$$
Y_0=y,\qquad Y_{k+1}=Y_k-\theta h\,Y_k+\sigma\,\Delta W_k\qquad(k\ge0).
$$

Then $a\le-1$, for every $n\ge0$

$$
\operatorname{Var}(Y_n)=\sigma^2h\sum_{j=0}^{n-1}a^{2j}\ \ge\ n\,\sigma^2h ,
$$

where the empty sum is $0$, and $\operatorname{Var}(Y_n)\to\infty$ as $n\to\infty$.

See [Invariant law and bias of Euler for OU](euler-ou-invariant-law-bias.md) for steps $h>0$ with $\theta h<2$.

## Remarks

- The condition $\theta h\ge2$ is equivalent to $a\le-1$. With $\theta>0$ it forces $h>0$.
- The statement concerns deterministic starts only. It makes no claim about whether an invariant probability measure exists for $\theta h\ge2$.

These remarks are not part of the formal statement.

## Proof sketch

Unrolling the recursion from $Y_0=y$ gives

$$
Y_n=a^ny+\sigma\sum_{k=0}^{n-1}a^{\,n-1-k}\,\Delta W_k ,
$$

and independence of the increments gives the formula for the variance. If $a\le-1$ then $a^{2j}\ge1$ for every $j\ge0$, which gives the lower bound $n\sigma^2h$. This bound diverges because $\sigma^2h>0$.

## Sources

- T. J. Sargent and J. Stachurski, “AR(1) Processes,” [equations (39.2)–(39.3)](https://intro.quantecon.org/ar1_processes.html#moving-average-representation), which also hold without $|a|<1$. With $a=1-\theta h$ and $c^2=\sigma^2h$, the finite-sum variance has $n$ terms each at least $c^2$ when $\theta h\ge2$.

## Related topics

- [Finite-step Euler mean and variance for OU](euler-ou-transient-mean-and-variance.md): the Gaussian law of $Y_n$ for all $\theta,\sigma,h>0$.
