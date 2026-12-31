# One-step law of the Euler scheme for centred OU

Let $\theta,\sigma\in\mathbb R$, let $h\ge0$, put $a=1-\theta h$, and let $\mu$ be a Borel measure on $\mathbb R$. The one-step law from $\mu$ of the Euler scheme with step $h$ for the centred Ornstein–Uhlenbeck equation $dX_t=-\theta X_t\,dt+\sigma\,dW_t$ is the convolution

$$
L_h\mu=(m_a)_*\mu*\mathcal N(0,\sigma^2h),
$$

where $(m_a)_*\mu$ is the image of $\mu$ under $m_a(y)=ay$, and $\mathcal N(0,\sigma^2h)$ is the normal law with mean $0$ and variance $\sigma^2h$, which is the unit point mass at $0$ when $\sigma^2h=0$. That is, for every Borel set $A\subseteq\mathbb R$,

$$
L_h\mu(A)=\int_{\mathbb R}\mathcal N(0,\sigma^2h)\bigl(\{x\in\mathbb R:ay+x\in A\}\bigr)\,\mu(dy).
$$

See [Euler update for OU with an independent Brownian increment](euler-ou-update-with-an-independent-increment.md) for random variables with this law, and [Invariant law and bias of Euler for OU](euler-ou-invariant-law-bias.md) for the probability measures with $L_h\mu=\mu$ when $\theta,\sigma,h>0$ and $\theta h<2$.

## Sources

- S. Särkkä and A. Solin, *Applied Stochastic Differential Equations*, [§3.4, equation (3.48), p. 39](https://users.aalto.fi/~asolin/sde-book/sde-book.pdf#page=47), Cambridge University Press, 2019, for the Euler–Maruyama step, specialised to drift $-\theta x$ and constant diffusion $\sigma$.

## Related topics

- [Euler-Maruyama scheme for the OU process](euler-maruyama-scheme-for-ou.md): the whole scheme from a deterministic start, for $\theta,h>0$ and any real long-run mean.
