# Lower bound for the prior mass of an expert sequence under Fixed-Share

Let $N,T \ge 1$ be integers, $0\le\alpha\le1$, and $a=(a_1,\ldots,a_T)$ a sequence in $\{1,\ldots,N\}^T$. Write $s$ for the number of indices $t\in\{2,\ldots,T\}$ with $a_t\ne a_{t-1}$. Under the [Fixed-Share Markov prior](fixed-share-markov-prior.md) with share rate $\alpha$, the mass of this sequence satisfies

$$
\pi_\alpha(a) \ge \frac{1}{N}\left(\frac{\alpha}{N}\right)^s (1-\alpha)^{T-1-s},
$$

where a power with exponent $0$ is $1$.

See [Prior mass of an expert sequence under Fixed-Share](fixed-share-sequence-probability.md) for the exact mass.

## Remarks

The source's claims beyond the statement above. In the random procedure described under Remarks of [The Fixed-Share Markov prior on expert sequences](fixed-share-markov-prior.md), each round after the first keeps the previous expert or redraws one uniformly. The lower bound is the probability of drawing $a_1$ first, redrawing exactly at the $s$ changes and selecting the prescribed experts there.

## Proof sketch

In the formula for the mass, the base $1-\alpha+\alpha/N$ of the last power is at least $1-\alpha\ge0$, and the other factors are nonnegative.

## Sources

- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, §5.1 (Markov prior, PDF p. 10) and Appendix C, Corollary 11 and proof of Corollaries 11–12 (PDF pp. 20–21, the two transition factors in the first display of the proof).
- W. M. Koolen and S. de Rooij, [*Universal Codes from Switching Strategies*](https://arxiv.org/abs/1311.6536v1), published in IEEE Transactions on Information Theory 59(11), 2013 (as the arXiv listing records, listing read 2026-12-23); read in arXiv:1311.6536v1, §IV-A, Figure 5, proof of Theorem 4 and the paragraph following it, p. 7 (mass of the specified history and lower bound on the sequence mass).
