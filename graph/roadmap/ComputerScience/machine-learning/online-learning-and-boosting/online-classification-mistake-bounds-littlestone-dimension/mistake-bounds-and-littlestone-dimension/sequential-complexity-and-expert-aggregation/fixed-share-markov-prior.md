# The Fixed-Share Markov prior on expert sequences

Let $N,T \ge 1$ be integers and $\alpha$ a real number, the share rate. Let $E=\{1,\ldots,N\}$ be the set of experts, and let

$$
P_\alpha(i,j) = (1-\alpha)\mathbf{1}_{\{i=j\}} + \frac{\alpha}{N}
$$

be the [Fixed-Share transition weights](fixed-share-transition-weights.md). The *Fixed-Share prior* gives the sequence $a=(a_1,\ldots,a_T)\in E^T$ the mass

$$
\pi_\alpha(a) = \frac{1}{N}\prod_{t=2}^T P_\alpha(a_{t-1},a_t),
$$

where the product is $1$ when $T=1$.

See [Prior mass of an expert sequence under Fixed-Share](fixed-share-sequence-probability.md) for this mass in terms of the number of changes of expert.

## Remarks

The source's claims beyond the statement above. For $0\le\alpha\le1$, $\pi_\alpha(a)$ is the probability of the sequence $a$ when the first expert is drawn uniformly from $E$ and, at each subsequent round, the previous expert is kept with probability $1-\alpha$ and otherwise an expert is drawn uniformly from all of $E$, including the previous one.

## Sources

- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, §5.1 (Markov prior, PDF p. 10) and Appendix C (uniform initial weights and Corollary 11, PDF p. 20).
- W. M. Koolen and S. de Rooij, [*Universal Codes from Switching Strategies*](https://arxiv.org/abs/1311.6536v1), published in IEEE Transactions on Information Theory 59(11), 2013 (as the arXiv listing records, listing read 2026-12-23); read in arXiv:1311.6536v1, §IV-A, pp. 6–7, Figure 5 and the paragraph after the proof of Theorem 4 (redraws allow the same expert; the share rate ranges over $[0,1]$).
