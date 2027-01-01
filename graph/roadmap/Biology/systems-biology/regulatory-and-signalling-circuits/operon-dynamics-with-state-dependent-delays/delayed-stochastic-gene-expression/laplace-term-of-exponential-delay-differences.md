# Laplace term of exponential delay differences

In gene expression models with delays, the delays enter the equilibrium variances of RNA and protein numbers through Laplace-type quantities of the difference of two independent delays. This page evaluates such a quantity when the delays are exponentially distributed.

**Setting.** Each RNA transcript becomes available after a random transcription delay with distribution $\mu$, and each protein after a random translation delay with distribution $\nu$. Let $\sigma_2>0$ and let $\mu$ be the exponential distribution with mean $\sigma_2$. Let $G_2,G_2'\sim\mu$ be independent, and let $\tau>0$.

**Lemma.** For an exponential transcription delay with mean $\sigma_2$, $\mathbf E[e^{-|G_2-G_2'|/\tau}]=\tau/(\sigma_2+\tau)$.

## Remarks

The source's claims beyond the statement above. The key lemma behind the moment formulas allows a general shift. For $T,T'$ i.i.d. exponential with mean $\sigma>0$, independent of a pair $(G,G')$ of real random variables, and for every real $t$,

$$\mathbf E\big[e^{-|t+T+G-T'-G'|/\tau}\big]=\frac{\tau}{\tau+\sigma}\cdot\frac{\tau\mathbf E[e^{-|G'-G-t|/\tau}]-\sigma\mathbf E[e^{-|G'-G-t|/\sigma}]}{\tau-\sigma}$$

(for $\tau=\sigma$, the continuous extension) (Lemma A.1) (not read; unverified).

## Sources

- Martin Jansen and Peter Pfaffelhuber, "Stochastic gene expression with delay", *Journal of Theoretical Biology* 364 (2015), 355–363, <https://doi.org/10.1016/j.jtbi.2014.09.031>. Preprint version: arXiv:1305.6635v2 (2014), Section 2 (model), Lemma 4.2, <https://doi.org/10.48550/arXiv.1305.6635>.
