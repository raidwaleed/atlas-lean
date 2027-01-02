# HAPMIX transition probability

Let two haplotype panels have sizes $n_1, n_2 \ge 1$, and let a state be a triple $(i, j, k)$ of an ancestry $i \in \{1, 2\}$, a panel $j \in \{1, 2\}$ and a haplotype $k \in \{1, \dots, n_j\}$ of panel $j$. Let $T, \rho_1, \rho_2 \ge 0$ and $\mu_1, p_1, p_2 \in [0, 1]$, put $\mu_2 = 1 - \mu_1$, and let

$$q_i(j) = \begin{cases} 1 - p_i & j = i,\\ p_i & j \ne i, \end{cases} \qquad \pi(i, j, k) = \frac{\mu_i\, q_i(j)}{n_j}.$$

The HAPMIX transition probability from the state $(i, j, k)$ to the state $(l, m, k')$ over the genetic distance $r \ge 0$ is

$$P_r\bigl((i, j, k), (l, m, k')\bigr) = e^{-Tr}\,[l = i]\Bigl(e^{-\rho_i r}\,[(m, k') = (j, k)] + \bigl(1 - e^{-\rho_i r}\bigr)\frac{q_i(m)}{n_m}\Bigr) + \bigl(1 - e^{-Tr}\bigr)\,\pi(l, m, k'),$$

where $[\cdot]$ is $1$ if the condition holds and $0$ otherwise.

See [HAPMIX local-ancestry hidden Markov model](hapmix-local-ancestry-hidden-markov-model.md) for the model that uses it, and [HAPMIX transition probabilities from Poisson switch points](hapmix-transitions-from-poisson-switch-points.md) for its generative description.

## Sources

- A. L. Price, A. Tandon, N. Patterson, K. C. Barnes, N. Rafaels, I. Ruczinski, T. H. Beaty, R. Mathias, D. Reich, S. Myers, "Sensitive detection of chromosomal segments of distinct ancestry in admixed populations", PLoS Genetics 5 (2009) e1000519, Methods (Eqs (0.1)–(0.3)), <https://doi.org/10.1371/journal.pgen.1000519>.
