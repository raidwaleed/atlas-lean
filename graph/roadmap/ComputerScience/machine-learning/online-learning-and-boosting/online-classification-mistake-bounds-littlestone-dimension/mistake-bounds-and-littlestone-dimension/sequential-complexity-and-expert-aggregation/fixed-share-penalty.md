# The Fixed-Share penalty of an expert sequence with a given number of switches

Let $N,T,k\ge0$ be integers, and let $\eta$ and $\alpha$ be real numbers. For $N$ experts, $T$ rounds, $k$ switches, the learning rate $\eta$ and the share rate $\alpha$, the *Fixed-Share penalty* is

$$
C(\alpha)=\frac{1}{\eta}\left((k+1)\ln N+k\ln\frac{1}{\alpha}
  +(T-1-k)\ln\frac{1}{1-\alpha}\right),
$$

with the [natural logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) $\ln$. If $N=0$, $\eta=0$ or $\alpha$ lies outside $(0,1)$, the formula is read with these conventions: a quotient by $0$ is $0$, $\ln0=0$, and $\ln x=\ln|x|$ for $x<0$.

See [Tuning the Fixed-Share penalty to the number of switches](fixed-share-rate-tuning.md) for the share rate that minimizes it among $0<\alpha<1$, when $0<k<T-1$ and $\eta>0$.

## Sources

- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, Appendix C, Corollary 11, (39)–(40) and the intervening minimization statement (PDF p. 20, interior choice of the share rate).
