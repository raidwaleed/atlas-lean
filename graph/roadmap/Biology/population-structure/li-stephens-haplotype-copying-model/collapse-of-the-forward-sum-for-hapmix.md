# Collapse of the forward sum for the HAPMIX transitions

Let $P_r$, $\pi$ and $q_i(j)$ be as in the definition of the [HAPMIX transition probability](hapmix-transition-probability.md), for panels of sizes $n_1, n_2 \ge 1$. Let $v$ be a real-valued function on the states $(i, j, k)$, and put

$$S_{ij} = \sum_{k = 1}^{n_j} v(i, j, k) \qquad (i, j \in \{1, 2\}).$$

Then, for every state $(l, m, k')$ and every $r \ge 0$,

$$\sum_{z} v(z)\,P_r\bigl(z, (l, m, k')\bigr) = e^{-(T + \rho_l) r}\,v(l, m, k') + e^{-Tr}\bigl(1 - e^{-\rho_l r}\bigr)\bigl(S_{l1} + S_{l2}\bigr)\frac{q_l(m)}{n_m} + \bigl(1 - e^{-Tr}\bigr)\bigl(S_{11} + S_{12} + S_{21} + S_{22}\bigr)\,\pi(l, m, k').$$

## Depends on

- [HAPMIX transition probability](hapmix-transition-probability.md)

## Proof depends on

None.

## Remarks

These remarks are not part of the formal statement. For $S \ge 2$ sites, storing one shared sum per pair $(i,j)$ (four in total) reduces a forward–backward pass of the [HAPMIX model](hapmix-local-ancestry-hidden-markov-model.md) from order $4S(n_1+n_2)^2$ to order $2S(n_1+n_2)$. Used for one of the two haploid states after the other, it reduces the pass of the [diploid model](diploid-hapmix-hidden-markov-model.md) from order $16S(n_1+n_2)^4$ to order $4S(n_1+n_2)^2$. The condition $S \ge 2$ and the use for one haploid state after the other are added here.

See [Collapse of the sum over predecessor haplotypes](sum-mul-trans.md) for the corresponding formula for the Li–Stephens model.

## Sources

- A. L. Price, A. Tandon, N. Patterson, K. C. Barnes, N. Rafaels, I. Ruczinski, T. H. Beaty, R. Mathias, D. Reich, S. Myers, "Sensitive detection of chromosomal segments of distinct ancestry in admixed populations", PLoS Genetics 5 (2009) e1000519, Methods (Eqs (0.1)–(0.3) and "Diploid genotype data from the admixed population"), <https://doi.org/10.1371/journal.pgen.1000519>.
- The formula for the sum is derived here; the source is credited for the model.
