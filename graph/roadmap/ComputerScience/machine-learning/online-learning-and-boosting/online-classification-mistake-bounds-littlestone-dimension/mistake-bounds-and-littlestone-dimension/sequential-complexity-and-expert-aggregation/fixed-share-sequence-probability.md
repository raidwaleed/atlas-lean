# Prior mass of an expert sequence under Fixed-Share

Let $N,T \ge 1$ be integers, $\alpha$ a real number, and $a=(a_1,\ldots,a_T)$ a sequence in $\{1,\ldots,N\}^T$. Write $s$ for the number of indices $t\in\{2,\ldots,T\}$ with $a_t\ne a_{t-1}$. Under the [Fixed-Share Markov prior](fixed-share-markov-prior.md) with share rate $\alpha$, the mass of this sequence is

$$
\pi_\alpha(a) = \frac{1}{N}\left(\frac{\alpha}{N}\right)^s
  \left(1-\alpha+\frac{\alpha}{N}\right)^{T-1-s},
$$

where a power with exponent $0$ is $1$.

See [Lower bound for the prior mass of an expert sequence under Fixed-Share](fixed-share-sequence-probability-lower-bound.md) for a bound with $1-\alpha$ in the last factor, for $0\le\alpha\le1$.

## Remarks

The source's claims beyond the statement above. For $0\le\alpha\le1$ the mass is the probability of the sequence $a$ in the random procedure described under Remarks of [The Fixed-Share Markov prior on expert sequences](fixed-share-markov-prior.md), where each round after the first keeps the previous expert or redraws one uniformly. It includes every compatible history of redraws, including any in which a redraw returns the current expert.

## Proof sketch

Each of the $s$ changes is a transition of weight $\alpha/N$, and each of the other $T-1-s$ steps is one of weight $1-\alpha+\alpha/N$.

## Sources

- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, §5.1 (Markov prior, PDF p. 10) and Appendix C, Corollary 11 and proof of Corollaries 11–12 (PDF pp. 20–21, the two transition factors in the first display of the proof).
- W. M. Koolen and S. de Rooij, [*Universal Codes from Switching Strategies*](https://arxiv.org/abs/1311.6536v1), published in IEEE Transactions on Information Theory 59(11), 2013 (as the arXiv listing records, listing read 2026-12-23); read in arXiv:1311.6536v1, §IV-A, Figure 5, proof of Theorem 4 and the paragraph following it, p. 7 (mass of the specified history and lower bound on the sequence mass).
