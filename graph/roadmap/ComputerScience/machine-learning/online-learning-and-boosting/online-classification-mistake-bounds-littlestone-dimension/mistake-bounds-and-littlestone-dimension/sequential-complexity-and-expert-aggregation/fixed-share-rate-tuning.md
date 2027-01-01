# Tuning the Fixed-Share penalty to the number of switches

Let $T$ and $k$ be integers with $0<k<T-1$, let $N\ge0$ be an integer and let $\eta>0$. For $N$ experts, $T$ rounds and $k$ switches, consider the [Fixed-Share penalty](fixed-share-penalty.md)

$$
C(\alpha)=\frac{1}{\eta}\left((k+1)\ln N+k\ln\frac{1}{\alpha}
  +(T-1-k)\ln\frac{1}{1-\alpha}\right),\qquad 0<\alpha<1,
$$

where $\ln0=0$ if $N=0$. It is minimized at $p=k/(T-1)$, which lies in $(0,1)$: for every $0<\alpha<1$,

$$
C(p)\le C(\alpha).
$$

See [Value of the Fixed-Share penalty at the tuned share rate](fixed-share-penalty-at-the-tuned-rate.md) for $C(p)$ in terms of the binary entropy, and [Upper bound for the Fixed-Share penalty at the tuned share rate](fixed-share-penalty-upper-bound.md) for a bound without the entropy.

## Proof sketch

Let $H(p)=-p\ln p-(1-p)\ln(1-p)$. [Gibbs' inequality](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md) for the laws $(p,1-p)$ and $(\alpha,1-\alpha)$ gives, in nats, $H(p)\le p\ln(1/\alpha)+(1-p)\ln(1/(1-\alpha))$, with equality for $\alpha=p$. Multiply by $T-1$, add $(k+1)\ln N$ and divide by $\eta$.

## Sources

- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, Appendix C, Corollary 11, (39)–(40) and the intervening minimization statement (PDF p. 20, interior choice of the share rate).
