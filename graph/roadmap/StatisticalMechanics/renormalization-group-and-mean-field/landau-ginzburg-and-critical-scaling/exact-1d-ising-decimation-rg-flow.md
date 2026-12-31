# Exact decimation renormalization group of the 1D Ising chain

For an integer $N\ge1$ and a real coupling $K$ let

$$
Z_N(K)=\sum_{\sigma\in\{-1,+1\}^N}\exp\Big(K\sum_{j=1}^N\sigma_j\sigma_{j+1}\Big),\qquad \sigma_{N+1}=\sigma_1,
$$

be the [partition function of the periodic Ising chain](../../exact-solutions/chain-z.md) on $N$ sites at coupling $K$, zero field and inverse temperature $1$. For $N=1$ the single bond joins the spin to itself, and for $N=2$ two bonds join the two spins. Put $R(K)=\tfrac12\log\cosh(2K)$.

**Theorem (Nelson–Fisher, 1975).**

1. (Free energy.) For every real $K$ the limit $f(K)=-\lim_{M\to\infty}M^{-1}\log Z_M(K)$ exists. It is the [free energy per spin](../../exact-solutions/free-energy.md) of the chain at zero field and inverse temperature $1$.

2. (Exact decimation with $b=2$.) Let $K>0$ and $K'=R(K)$. Then $K'>0$, and $K'$ is the only real number with $\tanh K'=\tanh^2K$. For all $\tau,\tau'\in\{-1,+1\}$,

    $$
    2\cosh\big(K(\tau+\tau')\big)=\big(4\cosh(2K)\big)^{1/2}\exp(K'\tau\tau').
    $$

    For every $N\ge1$,

    $$
    Z_{2N}(K)=\big(4\cosh(2K)\big)^{N/2}Z_N(K'),
    $$

    and the free energy satisfies

    $$
    f(K)=-\tfrac12\log\big(2\sqrt{\cosh(2K)}\big)+\tfrac12f(K').
    $$

3. (Fixed points and flow.) The only fixed point of $R$ on $[0,\infty)$ is $0$, and $R(K)\to\infty$ as $K\to\infty$. For every $K>0$, $0<R(K)<K$. For every $K\ge0$ the iterates $R^{(n)}(K)$ tend to $0$ as $n\to\infty$.

See [Transfer-matrix solution of the Ising chain](../../exact-solutions/transfer-matrix-solution-of-the-ising-chain.md) for the closed form of the free energy, its analyticity and the absence of a phase transition.

## Remarks

Write $K=\beta J$ with a fixed $J>0$ and inverse temperature $\beta$. With the value $R(+\infty)=+\infty$, the limit of $R$ at infinity, the map $R$ has exactly two fixed points on $[0,+\infty]$: $K^*=0$, which corresponds to infinite temperature, and $K^*=+\infty$, which corresponds to temperature zero. The iterates from every finite coupling $K\ge0$, however large, tend to $0$; in this sense $0$ is stable and $+\infty$ is unstable. This is not part of the formal statement.

## Proof sketch

In a chain of $2N$ sites each odd-indexed spin $\sigma_{2j-1}$ sits between the even-indexed spins $\tau_{j-1}=\sigma_{2j-2}$ and $\tau_j=\sigma_{2j}$, with $\tau_0=\tau_N$. The sum over the $N$ odd-indexed spins can be taken independently, and each gives a factor $2\cosh(K(\tau_{j-1}+\tau_j))$. The identity for this factor gives the relation between $Z_{2N}(K)$ and $Z_N(K')$, and the relation for $f$ follows by taking logarithms, dividing by $-2N$ and letting $N\to\infty$.

## Sources

- D. R. Nelson and M. E. Fisher, "Soluble renormalization groups and scaling fields for low-dimensional Ising systems", *Annals of Physics* 91 (1975), 226–274, §2, [doi:10.1016/0003-4916(75)90284-5](https://doi.org/10.1016/0003-4916(75)90284-5).
- J. Cardy, *Scaling and Renormalization in Statistical Physics*, Cambridge University Press, 1996, Chapter 3, §3.1, [doi:10.1017/CBO9781316036440](https://doi.org/10.1017/CBO9781316036440).
