# Euler update for OU with an independent Brownian increment

Let $\theta,\sigma\in\mathbb R$ and $h\ge0$, and let $Y$ and $Z$ be independent real random variables on one probability space, where $Y$ has law $\mu$ and $Z$ has the normal law $\mathcal N(0,h)$, the unit point mass at $0$ when $h=0$. Then the random variable

$$
(1-\theta h)\,Y+\sigma Z
$$

has the [one-step law](euler-ou-one-step-law.md) $L_h\mu$ of the Euler scheme for $dX_t=-\theta X_t\,dt+\sigma\,dW_t$ with step $h$: the convolution of the image of $\mu$ under $y\mapsto(1-\theta h)y$ with $\mathcal N(0,\sigma^2h)$.

## Remarks

Let $W$ be a standard Brownian motion and $k\ge0$ an integer. The increment $W_{(k+1)h}-W_{kh}$ has the law $\mathcal N(0,h)$, so the statement applies to one step of the scheme from any $Y$ that is independent of this increment. This remark is not part of the formal statement.

## Sources

- S. Särkkä and A. Solin, *Applied Stochastic Differential Equations*, [§3.4, equation (3.48), p. 39](https://users.aalto.fi/~asolin/sde-book/sde-book.pdf#page=47), Cambridge University Press, 2019, for the Euler–Maruyama step, specialised to drift $-\theta x$ and constant diffusion $\sigma$.

## Related topics

- [Invariant law and bias of Euler for OU](euler-ou-invariant-law-bias.md)
