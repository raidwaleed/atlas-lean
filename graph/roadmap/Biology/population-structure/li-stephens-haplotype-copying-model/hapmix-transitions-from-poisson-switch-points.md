# HAPMIX transition probabilities from Poisson switch points

Let $T, \rho_1, \rho_2 \ge 0$ and $\mu_1, p_1, p_2 \in [0, 1]$, let $n_1, n_2 \ge 1$ be the sizes of the two panels, and let $q_i(j)$, $\pi$ and $P_r$ be as in the definition of the [HAPMIX transition probability](hapmix-transition-probability.md). Along the genome, with positions $x \ge 0$ in Morgans, let $N^0$, $N^1$ and $N^2$ be independent [Poisson processes](../../../Probability/point-processes/poisson-processes/is-poisson-process.md) of rates $T$, $\rho_1$ and $\rho_2$. Attach to each point of $N^0$ a mark with law $\pi$, that is, an ancestry $i$ with probability $\mu_i$, then a panel $j$ with probability $q_i(j)$, then a haplotype $k$ of panel $j$ uniformly, and to each point of $N^i$ a mark $(j, k)$ with probability $q_i(j)/n_j$. Let $Z_0$ be a random state. The three processes, all marks and $Z_0$ are mutually independent. Let $Z_x = (i, j, k)$ be the piecewise constant, right-continuous process of states that starts at $Z_0$ and changes only as follows.

- *Ancestry switch points.* At each point of $N^0$ the whole state becomes the mark of this point.
- *Copy-switch points.* At each point of $N^i$ at which the current ancestry is $i$, the pair $(j, k)$ becomes the mark of this point, and the ancestry stays. A point of $N^i$ at which the current ancestry is not $i$ has no effect, and its mark is ignored.

Then, for $0 \le x \le y$ and all states $z$ and $z'$ with $P(Z_x = z) > 0$,

$$P(Z_y = z' \mid Z_x = z) = P_{y - x}(z, z').$$

## Depends on

- [HAPMIX transition probability](hapmix-transition-probability.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

None.

## Remarks

An ancestry switch point need not change the ancestry. The parameter $p_i$ is the miscopying probability.

## Sources

- A. L. Price, A. Tandon, N. Patterson, K. C. Barnes, N. Rafaels, I. Ruczinski, T. H. Beaty, R. Mathias, D. Reich, S. Myers, "Sensitive detection of chromosomal segments of distinct ancestry in admixed populations", PLoS Genetics 5 (2009) e1000519, Methods (Eqs (0.1)–(0.3)), <https://doi.org/10.1371/journal.pgen.1000519>.
- The formula for the transition probabilities is derived here; the source is credited for the model.
