# Beta-uniform mixture log-likelihood-ratio node score

**Aggregating several p-values.** If a gene has $n$ p-values $X_1, \dots, X_n$ from independent tests (for example differential expression and survival association) that are i.i.d. uniform on $(0,1)$ under the null, then its $i$-th order statistic satisfies

$$X_{(i)} \sim \mathrm{Beta}(i,\ n - i + 1), \qquad \Pr\big(X_{(i)} \le x\big) = \sum_{l = i}^{n} \binom{n}{l} x^{l}(1 - x)^{n - l} \quad (0 \le x \le 1),$$

so this cumulative distribution function evaluated at the observed $X_{(i)}$ is a single "p-value of p-values" per gene. With missing values, $n$ is replaced by the number observed. This substitution requires at least $i$ observations and the observed values to remain i.i.d. uniform under the null conditional on observation.

**Signal–noise decomposition.** The aggregated p-values $x_1, \dots, x_m$ of all $m$ network nodes are modelled by the beta-uniform mixture

$$f(x \mid \lambda, a) = \lambda + (1 - \lambda)\, a\, x^{a - 1}, \qquad 0 < x \le 1,\ 0 \le \lambda \le 1,\ 0 < a < 1,$$

a uniform noise component with weight $\lambda$ and a $\mathrm{Beta}(a, 1)$ signal component; $(\hat\lambda, \hat a)$ maximize $\sum_{l} \log f(x_l \mid \lambda, a)$.

**Score.** The log-likelihood ratio of signal to noise at $x$ is $\log(a x^{a-1}/1)$; shifting it to vanish at a significance threshold $\tau \in (0, 1]$ gives the additive node score

$$S(x) = \log\frac{a x^{a - 1}}{a \tau^{a - 1}} = (a - 1)\big(\log x - \log \tau\big),$$

which is positive exactly when $x < \tau$ (because $a < 1$) and negative for $x > \tau$. As detailed in Pounds and Morris (2003), the mixture model allows the estimation of the false discovery rate (FDR); the source uses a threshold $P$-value $\tau(\mathrm{FDR})$ based on the FDR estimated under the fitted mixture.

A subnetwork's score is the sum of its node scores.

**Properties.**

- As $a \to 1$ the signal density tends to the uniform, and $S(x) \to 0$ for each fixed $x$. At the boundary $a = 1$, the signal density is uniform and $S$ is identically zero. A fit with $\lambda = 1$ alone does not determine $a$. (In the source, fitting purely random p-values gave $\lambda = 1$, $a = 1$ and all-zero scores.)
- As $\tau \to 0$, $S(x) \to -\infty$ for each fixed $x$; as $\tau \to 1$ the score of every fixed $x < 1$ becomes positive.
- For uniform sampling of $r$ nodes without replacement from a fixed network, the expected total score is $r$ times the mean node score. So it decreases linearly in $r$ if the threshold makes the mean node score negative.

## Remarks

The source's claims beyond the statement above. The source compares the choice of a negative expected score with local sequence alignment. It argues that this choice favours small regions, instead of collecting nodes regardless of the signal (Section 3.1.2, the paragraph on the null model after Eq. (3), and the Discussion, the paragraph after the description of the additive score and the integer linear program).

## Expansion

The order-statistic law follows because $X_{(i)} \le x$ iff at least $i$ of the $n$ uniform values are at most $x$. The mixture likelihood is maximized numerically (L-BFGS-B in the source, giving $\hat\lambda \approx 0.54$ and $\hat a \approx 0.28$ for the lymphoma data). The source prints neither the FDR estimate nor a closed form for $\tau(\mathrm{FDR})$; it defers both to Pounds and Morris (2003). The score is the log-likelihood ratio minus the constant $\log a + (a - 1)\log\tau$, so adjusted and unadjusted scores differ by an additive offset, and the single parameter FDR controls module size.

## Sources

- M. T. Dittrich, G. W. Klau, A. Rosenwald, T. Dandekar, T. Müller, "Identifying functional modules in protein–protein interaction networks: an integrated exact approach", Bioinformatics (2008), Section 3.1 (3.1.1 order statistics of p-values, Eqs. (1)–(2); 3.1.2 signal–noise decomposition and adjusted log-likelihood-ratio score, Eq. (3)), <https://doi.org/10.1093/bioinformatics/btn161> (PMC2718639).
