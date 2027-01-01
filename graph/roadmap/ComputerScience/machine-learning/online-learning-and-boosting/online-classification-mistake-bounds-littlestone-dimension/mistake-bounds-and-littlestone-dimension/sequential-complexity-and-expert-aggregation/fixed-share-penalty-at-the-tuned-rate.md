# Value of the Fixed-Share penalty at the tuned share rate

Let $T$ and $k$ be integers with $0<k<T-1$, let $N\ge0$ be an integer and $\eta$ a real number. Put $p=k/(T-1)$, which lies in $(0,1)$. Let $H(p)=-p\ln p-(1-p)\ln(1-p)$ be the [binary entropy](../../../../../../InformationTheory/entropy-and-mutual-information/binary-entropy/entropy-of-two-complementary-probabilities.md) in nats. For $N$ experts, $T$ rounds and $k$ switches, the [Fixed-Share penalty](fixed-share-penalty.md) at the share rate $p$ is

$$
C(p)=\frac{(k+1)\ln N+(T-1)H(p)}{\eta},
$$

where $\ln0=0$ if $N=0$, and both sides are $0$ if $\eta=0$, as a quotient by $0$ is $0$.

See [Tuning the Fixed-Share penalty to the number of switches](fixed-share-rate-tuning.md) for the choice of $p$.

## Proof sketch

Since $(T-1)p=k$ and $(T-1)(1-p)=T-1-k$, the two terms $k\ln(1/p)$ and $(T-1-k)\ln(1/(1-p))$ add up to $(T-1)H(p)$.

## Sources

- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, Appendix C, Corollary 11, (39)–(40) and the intervening minimization statement (PDF p. 20, interior choice of the share rate).
