# Upper bound for the Fixed-Share penalty at the tuned share rate

Let $T$ and $k$ be integers with $0<k<T-1$, let $N\ge0$ be an integer and let $\eta>0$. Put $p=k/(T-1)$, which lies in $(0,1)$. For $N$ experts, $T$ rounds and $k$ switches, the [Fixed-Share penalty](fixed-share-penalty.md) at the share rate $p$ satisfies

$$
C(p)\le \frac{(k+1)\ln N+k\ln((T-1)/k)+k}{\eta},
$$

where $\ln0=0$ if $N=0$.

See [Tuning the Fixed-Share penalty to the number of switches](fixed-share-rate-tuning.md) for the choice of $p$, and [Value of the Fixed-Share penalty at the tuned share rate](fixed-share-penalty-at-the-tuned-rate.md) for $C(p)$ itself.

## Proof sketch

Put $m=T-1-k>0$. Then $1/(1-p)=1+k/m$, so the term $m\ln(1/(1-p))$ of the penalty is at most $m\cdot k/m=k$, and $k\ln(1/p)=k\ln((T-1)/k)$.

## Sources

- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, Appendix C, Corollary 11, (39)–(40) and the intervening minimization statement (PDF p. 20, interior choice of the share rate).
