# Lyapunov equation of a telegraph promoter with segmented elongation

In the [telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md) with $L \ge 1$ segments, let $s_u, k, d_m > 0$ and $s_b, r, d \ge 0$. Write $n_{L+1} = n$ for the number of mature RNAs, and order the coordinates as $n_0, n_1, \dots, n_L, n_{L+1}$. Put $\eta = s_u/(s_u + s_b)$ and $\mu = k/(k + d)$.

**Notation.** Let $\lambda_0 = s_u + s_b$, $\lambda_i = k + d$ for $1 \le i \le L$, and $\lambda_{L+1} = d_m$. Let

$$m_0 = \eta, \qquad m_i = \eta\,\frac rk\,\mu^i \quad (1 \le i \le L), \qquad m_{L+1} = \eta\,\frac r{d_m}\,\mu^L.$$

Let $w_{ij}$, $0 \le i, j \le L + 1$, be the numbers with $w_{00} = 1$ and, for $i, j \ge 1$,

$$w_{i0} = \frac{\lambda_i\,w_{i-1,0}}{\lambda_i + \lambda_0}, \qquad w_{0j} = \frac{\lambda_j\,w_{0,j-1}}{\lambda_0 + \lambda_j}, \qquad w_{ij} = \frac{\lambda_i\,w_{i-1,j} + \lambda_j\,w_{i,j-1}}{\lambda_i + \lambda_j}.$$

Finally let

$$c_{ij} = \begin{cases} m_i + m_i^2\,\dfrac{s_b}{s_u}\,w_{ii} & \text{if } i = j \ge 1, \\[2ex] m_i m_j\,\dfrac{s_b}{s_u}\,w_{ij} & \text{otherwise.} \end{cases}$$

**Statement.** Let $J$ be the Jacobian of the mean dynamics, the real matrix of size $L + 2$ with rows and columns $0, \dots, L + 1$, diagonal entries $J_{ii} = -\lambda_i$, subdiagonal entries $J_{10} = r$ and $J_{i+1,i} = k$ for $1 \le i \le L$, and all other entries $0$. Let $S$ be the stoichiometric matrix, whose columns are the changes of the state in the reactions of the model, let $f$ be the vector of the reaction rates evaluated at the numbers $m_0, \dots, m_{L+1}$, and put

$$D = S\,\mathrm{Diag}(f)\,S^\top.$$

The Lyapunov equation

$$J C + C J^\top + D = 0$$

has exactly one solution $C$ among the real matrices of size $L + 2$, and its entries are $C_{ij} = c_{ij}$ for $0 \le i, j \le L + 1$.

See [Second moments of a telegraph promoter with segmented elongation](second-moments-of-a-telegraph-promoter-with-segmented-elongation.md), [Means and covariances of the promoter state and the counts in segmented elongation](means-and-covariances-in-segmented-elongation.md), [Promoter weights in segmented elongation](promoter-weights-in-segmented-elongation.md) and [Variance of the mature RNA count in segmented elongation](variance-of-the-mature-rna-count-in-segmented-elongation.md).

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2, Proposition 2, Equations (4)–(7), and Appendix B (not read; unverified), <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674).
