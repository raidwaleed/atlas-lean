# Means and covariances of the promoter state and the counts in segmented elongation

In the [telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md) with $L \ge 1$ segments, let $s_u, k, d_m > 0$ and $s_b, r, d \ge 0$. Write $n_{L+1} = n$ for the number of mature RNAs, and let $m_i$ and $c_{ij}$, $0 \le i, j \le L + 1$, be the numbers defined on the page [Lyapunov equation of a telegraph promoter with segmented elongation](lyapunov-equation-of-a-telegraph-promoter-with-segmented-elongation.md).

Let $n_0$ be a random variable with values in $\{0, 1\}$ and let $n_1, \dots, n_{L+1}$ be random variables with values in $\{0, 1, 2, \dots\}$, all on one probability space and with finite second moments. For a function $g$ of the state $x = (n_0, \dots, n_{L+1})$ let

$$\mathcal A g(x) = \sum_e a_e(x)\big(g(x + S_e) - g(x)\big)$$

be the generator of the model, where $e$ runs over the reactions with $a_e(x) > 0$, $a_e(x)$ is the rate of $e$ in the state $x$ and $S_e$ is the change of the state in $e$. Suppose that $\mathbb E[\mathcal A g(x)] = 0$ for each coordinate $g(x) = n_i$ and for each product $g(x) = (n_i - \mathbb E n_i)(n_j - \mathbb E n_j)$, $0 \le i, j \le L + 1$. Then

$$\mathbb E n_i = m_i, \qquad \mathrm{Cov}(n_i, n_j) = c_{ij} \qquad (0 \le i, j \le L + 1).$$

See [Stationary law of the telegraph model with segmented elongation](stationary-law-of-the-telegraph-model-with-segmented-elongation.md).

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2.2, Propositions 1 and 2, Equations (2)–(7) (not read; unverified), <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674).
