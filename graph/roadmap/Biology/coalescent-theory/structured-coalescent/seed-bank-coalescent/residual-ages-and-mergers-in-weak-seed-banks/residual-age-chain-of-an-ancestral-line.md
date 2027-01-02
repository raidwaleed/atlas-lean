# Residual-age chain of an ancestral line

Let $m \ge 1$ and let $B$ be a random variable on $\{1, \dots, m\}$ with $b_j = \mathbb P(B = j)$. The
residual-age chain of $B$ is the Markov chain on $\{0, \dots, m - 1\}$ whose transition matrix $R$ has the entries

$$R(0, s) = b_{s+1} \quad (0 \le s \le m - 1), \qquad R(r, r - 1) = 1 \quad (1 \le r \le m - 1),$$

and $0$ elsewhere: from a state $r \ge 1$ the chain goes to $r - 1$, and from $0$ it draws $B$ and goes to $B - 1$.

In the [space-time urn for the weak seed bank](../weak-seed-bank-urn.md), where the parent of an individual lives $B$
generations earlier, the state of the chain is the residual age of one ancestral line: the number of steps for which
its ball stays in its slot before it is relocated to the next parent. In renewal theory this is the renewal chain of
the law of $B$: its state is the number of steps until the next renewal, $0$ at a renewal, when the times between
renewals are independent copies of $B$.

## Depends on

- [Stochastic matrix](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)

## Proof depends on

None.

## Sources

- I. Kaj, S. M. Krone and M. Lascoux, "Coalescent theory for seed bank models", Journal of Applied Probability 38 (2001), 285–300, <https://doi.org/10.1239/jap/996986745>; author preprint dated 22 September 2000, Section 2, the relocation step of the urn model and equation (4) for a single line (state $r$ here is cell $r + 1$ of the window there).
- R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019); author's version 5 of 11 January 2019, Example 5.5.8, p. 304 (the renewal chain).
