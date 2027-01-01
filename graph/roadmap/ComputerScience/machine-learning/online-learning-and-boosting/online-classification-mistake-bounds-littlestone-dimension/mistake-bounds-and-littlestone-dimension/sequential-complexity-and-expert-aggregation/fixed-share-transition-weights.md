# Fixed-Share transition weights

Let $N\ge1$ be an integer and $\alpha$ a real number, the share rate. For $N$ experts $E=\{1,\ldots,N\}$ the *Fixed-Share transition weight* from the expert $i$ to the expert $j$ is

$$
P_\alpha(i,j) = (1-\alpha)\mathbf{1}_{\{i=j\}} + \frac{\alpha}{N}.
$$

See [The Fixed-Share Markov prior on expert sequences](fixed-share-markov-prior.md) for the products of these weights along a sequence of experts.

## Remarks

The source's claims beyond the statement above. Let $0\le\alpha\le1$. Then $P_\alpha(i,j)$ is the probability of the next expert $j$ after the previous expert $i$, when $i$ is kept with probability $1-\alpha$ and otherwise the next expert is drawn uniformly from all of $E$, including $i$. With rows indexed by $i$ and columns by $j$, $P_\alpha$ is a [stochastic matrix](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md), the transition matrix of the prior.

## Sources

- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, §5.1 (Markov prior, PDF p. 10) and Appendix C (uniform initial weights and Corollary 11, PDF p. 20).
- W. M. Koolen and S. de Rooij, [*Universal Codes from Switching Strategies*](https://arxiv.org/abs/1311.6536v1), published in IEEE Transactions on Information Theory 59(11), 2013 (as the arXiv listing records, listing read 2026-12-23); read in arXiv:1311.6536v1, §IV-A, pp. 6–7, Figure 5 and the paragraph after the proof of Theorem 4 (redraws allow the same expert; the share rate ranges over $[0,1]$).
