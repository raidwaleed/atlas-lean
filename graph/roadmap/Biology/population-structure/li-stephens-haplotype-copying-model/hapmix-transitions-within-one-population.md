# HAPMIX transitions within one population

Let $P_r$ be the [HAPMIX transition probability](hapmix-transition-probability.md) over the genetic distance $r \ge 0$ for panels of sizes $n_1, n_2 \ge 1$, and suppose that $T = 0$ and $p_1 = 0$. Then, for all haplotypes $k$ and $k'$ of the first panel,

$$P_r\bigl((1, 1, k), (1, 1, k')\bigr) = \tau_\rho(k, k') = (1 - \rho)\,[k = k'] + \frac{\rho}{n_1}, \qquad \rho = 1 - e^{-\rho_1 r},$$

which is the [Li–Stephens copying transition probability](trans.md) for a panel of $n_1$ haplotypes with switch probability $\rho$.

## Remarks

These remarks are not part of the formal statement. Let $T = 0$ and let all distances $r_s$ be equal. With $p_1 = p_2 = 0$ and a single panel the [HAPMIX model](hapmix-local-ancestry-hidden-markov-model.md) reduces to the [Li–Stephens copying model](hmm.md) with recombination parameter $\rho_i$, that is, with switch probability $1 - e^{-\rho_i r}$ for the common distance $r$, and mutation parameter $\theta_i$. A single panel means that the ancestry of this panel has the proportion $\mu_i = 1$; this reading and the conditions on $T$ and on the distances are added here.

## Sources

- A. L. Price, A. Tandon, N. Patterson, K. C. Barnes, N. Rafaels, I. Ruczinski, T. H. Beaty, R. Mathias, D. Reich, S. Myers, "Sensitive detection of chromosomal segments of distinct ancestry in admixed populations", PLoS Genetics 5 (2009) e1000519, Methods (Eqs (0.1)–(0.3)), <https://doi.org/10.1371/journal.pgen.1000519>.
